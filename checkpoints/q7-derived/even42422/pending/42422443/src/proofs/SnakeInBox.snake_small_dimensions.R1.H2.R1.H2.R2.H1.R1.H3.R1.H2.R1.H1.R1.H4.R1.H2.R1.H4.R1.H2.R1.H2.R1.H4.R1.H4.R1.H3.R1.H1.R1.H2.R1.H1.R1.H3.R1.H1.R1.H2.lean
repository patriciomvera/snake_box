import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881518900173848766) (lf 1153051257314738202) (lf 57349)) (node (lf 53328528777241) (lf 107212853608476) (lf 53328528777241) (lf 53328528777241)) (node (lf 138001394393259) (lf 9371954879332323426328) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280481) (lf 129757942800488) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 110511187370117) (lf 3375385) (lf 936845490925207594) (lf 110511187370117)) (node (lf 15503515811) (lf 1144030866671910996) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 9371954881531346681884) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500754985) (lf 1071971069651173384) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957885309060) (lf 3162439) (lf 1153051260267528262) (lf 7822230220957885309060)) (node (lf 15906250917) (lf 125354929586206) (lf 15906250917) (lf 15906250917)) (node (lf 128107132035209) (lf 7822320302841473335342) (lf 128107132035209) (lf 128107132035209)) (node (lf 70926084202601) (lf 1153040261258936408) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8043618172539877081226) (lf 13087473688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93091568025198314593337364) (lf 139651399532616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 135800693030948) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 1062937482922033172) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1204363) (lf 70926889525345) (lf 8191147090228696973344) (lf 1204363)) (node (lf 123705863938201) (lf 1035935127954047016) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 9150296715071022415900) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214162190496) (lf 7305550239107557474312) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 148437156880390) (lf 3277089) (lf 127554758180906) (lf 148437156880390)) (node (lf 89464347826477860678565896) (lf 1135032463510175844) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197728417) (lf 8264898036627138740254) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835916005) (lf 129752305336340) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143619768329) (lf 3375457) (lf 130856380121176) (lf 18143619768329)) (node (lf 61026184060971) (lf 138549740404776) (lf 61026184060971) (lf 61026184060971)) (node (lf 1835217) (lf 9371981922920320254016) (lf 1835217) (lf 1835217)) (node (lf 2007267) (lf 81373390077966) (lf 2007267) (lf 2007267))) (node (node (lf 103914386137229) (lf 14228676692) (lf 103914386137229) (lf 103914386137229)) (node (lf 466967) (lf 136354743648356) (lf 466967) (lf 466967)) (node (lf 119311441666201) (lf 12013649934) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056315) (lf 13959856148) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 141303956119745) (lf 8781623044573571514400) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1116999922052169780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472861) (lf 6862999529118679597084) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008067021611234) (lf 7969714090555602108424) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 1062968271127117872) (lf 7748434236364146507923)) (node (lf 128105521160329) (lf 105563317338136) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 114360216289316) (lf 15906726115) (lf 15906726115))) (node (node (lf 119307817394325) (lf 3260783) (lf 9445777922907221852254) (lf 119307817394325)) (node (lf 131403384971407) (lf 117659824472116) (lf 131403384971407) (lf 131403384971407)) (node (lf 118761551708308) (lf 9150593983432754987092) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121131109) (lf 7305649321597894688782) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915351) (lf 702645114081869848) (lf 52228882915351) (lf 52228882915351)) (node (lf 2023575) (lf 8264843990133075312664) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 135805525065764) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558077) (lf 6493974574551758274586) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13959987236) (lf 13355835527)) (node (lf 125906229469349) (lf 1116999922857476160) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 8486403079600620503068) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 7969786148149640167432) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626131) (lf 3391803) (lf 130854501072956) (lf 99516339626131)) (node (lf 12550758563) (lf 117658213859356) (lf 12550758563) (lf 12550758563)) (node (lf 4899528713) (lf 8486466136592473571368) (lf 4899528713) (lf 4899528713)) (node (lf 62129856897071) (lf 999907978323411014) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1369155863667154984) (lf 139650460008506) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9076798002144061571270) (lf 1035953266137808996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 13959806990) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 878297595318222876) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 7822284261949826400280) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 1112516665805701208) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023726687) (lf 1062958374045925402) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286727) (lf 70927023841393) (lf 8191093047033168429088) (lf 286727)) (node (lf 10625756950164884652056) (lf 1135014318951071772) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9224227824150620029098) (lf 1035911484695953432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179345) (lf 639588122027474952) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 900803497552822404) (lf 3522841) (lf 1062952877561446442) (lf 900803497552822404)) (node (lf 8486285992611741450374) (lf 1117010364661170262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241696) (lf 9371972895929856196636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 122054918258696) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838725143) (lf 3293511) (lf 14899871838) (lf 5838725143)) (node (lf 12684927117) (lf 139648580960286) (lf 12684927117) (lf 12684927117)) (node (lf 1044949476249747592) (lf 7822284277342989189172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657395039200723048) (lf 15973056622) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 33537051025429) (lf 13087522846) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702591025317) (lf 136353669906516) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769369) (lf 108863664783430) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283609) (lf 90169885884436) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1597587) (lf 70926621089857) (lf 7969885240535582031904) (lf 1597587)) (node (lf 1008894837821505688) (lf 1135014319756378152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900736126696718364) (lf 7084306414808068325404) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504007331) (lf 8559928836122088685576) (lf 15504007331) (lf 15504007331))) (node (node (lf 86871016292486) (lf 3260709) (lf 1062971569259397162) (lf 86871016292486)) (node (lf 97318121824393) (lf 1135033563021803622) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197630113) (lf 9150539910550412492830) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915945) (lf 10335911962) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 48929945329673) (lf 3375461) (lf 1071986468182671448) (lf 48929945329673)) (node (lf 97318524510375) (lf 105564793733166) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698586323) (lf 7896161336625625464904) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 6493947546356924235790) (lf 2023651) (lf 2023651))) (node (node (lf 846764701413228684) (lf 15301959780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 138553901154406) (lf 1564857) (lf 1564857)) (node (lf 123709622493337) (lf 129754385776660) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114833147) (lf 118757188632596) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1105927) (lf 1157564759124213952) (lf 130852622024736) (lf 1105927)) (node (lf 10773348927599102173218) (lf 954865384912748602) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16980091037) (lf 7084387479601361141788) (lf 16980091037) (lf 16980091037)) (node (lf 1099008066820260004) (lf 9445453616455050592264) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 29139004497941) (lf 3375413) (lf 130853695766576) (lf 29139004497941)) (node (lf 8560118005452542083208) (lf 10201464856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229558448218118) (lf 7822320299542938452008) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16846282987) (lf 999892585160622122) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349897) (lf 3375473) (lf 101715631349897) (lf 101715631349897)) (node (lf 8781505959783715651750) (lf 12080513076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915848340) (lf 1117009263874408532) (lf 134154915848340) (lf 134154915848340)) (node (lf 8389566549) (lf 6936741461720796839950) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 954870333587488792) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 7822176175558769311768) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 12617932860) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224768237) (lf 90170288537626) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122313) (lf 3326217) (lf 1153035864823037988) (lf 1122313)) (node (lf 15369281669) (lf 1035937878545055816) (lf 15369281669) (lf 15369281669)) (node (lf 12819325103) (lf 8412670146501176623132) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 7969840191345168711688) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516339658901) (lf 3309885) (lf 1044949476047650886) (lf 99516339658901)) (node (lf 11879669925) (lf 10469900316) (lf 11879669925) (lf 11879669925)) (node (lf 7047159881) (lf 8486529186987256873000) (lf 7047159881) (lf 7047159881)) (node (lf 1648379043718676526) (lf 1153030365654286406) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1270046982769172498) (lf 3375485) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12953460905) (lf 123158187999296) (lf 12953460905) (lf 12953460905)) (node (lf 9076798001593970114710) (lf 1144040757645934694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 118756785979406) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 864776899690758172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 8265096191712208519192) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 15570722920) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711701987074490430) (lf 118757591285786) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138821) (lf 70927023808609) (lf 7969759139746015428640) (lf 1138821)) (node (lf 10625756967207516209176) (lf 107212987826206) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548349) (lf 9372080980121890029592) (lf 1548349) (lf 1548349)) (node (lf 123710025113761) (lf 999876092217769992) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 900812294652502148) (lf 3277083) (lf 1044949474168602666) (lf 900812294652502148)) (node (lf 26940786647049) (lf 1026943873429831776) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421857) (lf 1134992876326748188) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642313) (lf 140746616209416) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429659287) (lf 3408215) (lf 17181573248) (lf 14429659287)) (node (lf 846773498378748044) (lf 105564391079976) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1925315) (lf 8412670162993851039802) (lf 1925315) (lf 1925315)) (node (lf 1657395039200673840) (lf 1071978766501003358) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 88521223397517) (lf 12080734260) (lf 88521223397517) (lf 88521223397517)) (node (lf 134702322458773) (lf 136353804124246) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 122057804316766) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 936845489448812564) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483101701) (lf 141304359002337) (lf 9445624766435030515744) (lf 2483101701)) (node (lf 1008911880453062808) (lf 107214061568046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12685107357) (lf 8412471988117571960860) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 8559955857719852957704) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3457321) (lf 936857585955946544) (lf 1204243)) (node (lf 97318121808009) (lf 139651063988336) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595480224) (lf 810740299420041256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474212521) (lf 1153006176398475290) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520954929301) (lf 3408231) (lf 140752387571806) (lf 88520954929301)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 8486529204579442917448) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 6051252710184853962766) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 1138800) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564851) (lf 138555109113976) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 16577200160) (lf 123709622395033) (lf 123709622395033)) (node (lf 17114816747) (lf 122055723565076) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 9445777888822361391136) (lf 4764803079)) (node (lf 99517145063587) (lf 1135014320964337722) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 837755300114546716) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365639) (lf 90169080578056) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 8781695110963702595632) (lf 83417800140907063963435012)) (node (lf 1342104577880973346) (lf 86871887822876) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 127008023044231) (lf 900812291967615016) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234498218) (lf 114361021595696) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8560054940210190172174) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 1116999920173121560) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 8486258962213521129496) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1112519963132674118) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 936845489851465754) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205143286557491204) (lf 3260687) (lf 122056797306916) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 936857583271591944) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 3440961) (lf 1062968272603512902) (lf 99516339626117)) (node (lf 12684976293) (lf 92369580261406) (lf 12684976293) (lf 12684976293)) (node (lf 119311039013063) (lf 9150620980841263448104) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411994799) (lf 15839395980) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482931) (lf 136352327729216) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 1144052852273938544) (lf 48934106603545) (lf 48934106603545)) (node (lf 2040055) (lf 15838855182) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 954870333855924252) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 9150539907251877609496) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973726) (lf 1933431) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358887615) (lf 127553684439066) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 70927023611969) (lf 7305703374689027883040) (lf 1138823)) (node (lf 106113677910169) (lf 954870334661230632) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 7822131141761518780444) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345441441) (lf 6051171642093026263048) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1400971) (lf 3522845) (lf 8191327239711350259754) (lf 1400971)) (node (lf 89464347826477860678582308) (lf 1135030264486920288) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744801) (lf 9372080982320913285148) (lf 141300197744801) (lf 141300197744801)) (node (lf 108807751488355205487820872) (lf 9530605582) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14429708439) (lf 3211615) (lf 140753327751296) (lf 14429708439)) (node (lf 1062952877562298508) (lf 125355600674856) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 128657491771530) (lf 8265096213702441074752) (lf 128657491771530) (lf 128657491771530)) (node (lf 1007715) (lf 1153049057351958632) (lf 1007715) (lf 1007715))) (node (node (lf 103914386186381) (lf 12886040640) (lf 103914386186381) (lf 103914386186381)) (node (lf 9002839869819446395028) (lf 136354475212896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 15839158412) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445854497302812360888) (lf 1062946279015186452) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 303109) (lf 141304358772929) (lf 118757993938976) (lf 303109)) (node (lf 15235063971) (lf 954870335466537012) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 9297915703657241051164) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 8191047997842755108872) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3260715) (lf 999913478297468976) (lf 10134659219)) (node (lf 128104447385737) (lf 85772107743256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 8486340035802906968104) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 999887087602483232) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307817394327) (lf 3309929) (lf 15973843054) (lf 119307817394327)) (node (lf 96218744414351) (lf 102266661453876) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486623764) (lf 9150620998433449492552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 9445453619753585475598) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 16912572540) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564823) (lf 6641530511643681980440) (lf 1564823) (lf 1564823)) (node (lf 9150593986187843240088) (lf 135805525032992) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 96768029491236) (lf 11208302727)) (node (lf 125906229436579) (lf 1008913531800387648) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 7822284264148849655836) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 1062942979674947592) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980840616371656237060) (lf 3424567) (lf 8560262131081817030716) (lf 83418980840616371656237060)) (node (lf 1342104577880973346) (lf 102265050841116) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1035945575395639430) (lf 8412670153098246389800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 129754184384560) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446953) (lf 126456320278586) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881991) (lf 9371981935014948159574) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114357) (lf 7305757407988951777294) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 878288799225069596) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639513) (lf 810731503327019032) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145255452702) (lf 130855843815534) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 1153060609606910140) (lf 103364428267546) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9740205152083657170948) (lf 3195157) (lf 140748495257636) (lf 9740205152083657170948)) (node (lf 11745435815) (lf 116561319690324) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 8412724189696705167388) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 8781541966586139164680) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 130855172161606) (lf 7822122132367603810436)) (node (lf 15906349227) (lf 109961766567966) (lf 15906349227) (lf 15906349227)) (node (lf 119310502125705) (lf 1144006672785473576) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407344877742) (lf 999917873928061016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6862900449933387776138) (lf 3441023) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 129754385678344) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 84672327663636) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 1008913529384468508) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 963853890657894424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1112516666208354398) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 8560289133987883630618) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 936838893184253984) (lf 155653)) (node (lf 53330676293661) (lf 1116978478823964700) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 8486529178191163850776) (lf 105015911211163) (lf 105015911211163)) (node (lf 12987084341976450662432) (lf 1112519965414375528) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 110512261111941) (lf 3408153) (lf 96768432144426) (lf 110512261111941)) (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 70922862469153) (lf 1026906484464451612) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273269289) (lf 118756383326216) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1237015) (lf 3211591) (lf 14497218648) (lf 1237015)) (node (lf 12685025421) (lf 10604118046) (lf 12685025421) (lf 12685025421)) (node (lf 128107668906121) (lf 954858786031042606) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913457) (lf 14899314782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 10470121500) (lf 1286173) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 117661971955796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865737) (lf 98417700339754) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 8781370836397368541204) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335435) (lf 70926889525313) (lf 8560081971703559094304) (lf 1335435)) (node (lf 123708011454621) (lf 107213658914856) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810909) (lf 9297870667660967264284) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 7969633025762309292040) (lf 6913040483) (lf 6913040483))) (node (node (lf 148437157003279) (lf 3178789) (lf 15839084586) (lf 148437157003279)) (node (lf 97318121824421) (lf 1144039662764933220) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288670369) (lf 756691606333358110) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608659657) (lf 792718206208180250) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 48929945346057) (lf 3440993) (lf 140751984918616) (lf 48929945346057)) (node (lf 61026184060943) (lf 139649252048936) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097864) (lf 1116998268758130752) (lf 15034097864) (lf 15034097864)) (node (lf 2007251) (lf 8559955861018387841038) (lf 2007251) (lf 2007251))) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516135) (lf 138553766936676) (lf 516135) (lf 516135)) (node (lf 136903762043033) (lf 129754385727502) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523849851) (lf 1044949472692207636) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074117765) (lf 1157564759124410592) (lf 122056528871456) (lf 11074117765)) (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 7084360458003596869660) (lf 12685058205) (lf 12685058205)) (node (lf 9003074085041039229092) (lf 87970057289736) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1220629) (lf 3211569) (lf 122057602613296) (lf 1220629)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 56630687899719) (lf 8412580081105698816040) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 11007000612) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094446217) (lf 3285391) (lf 1071986469256413288) (lf 101715094446217)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070630109332) (lf 1026937270790029396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131093) (lf 7969732108252646506510) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 878287699444989976) (lf 52228882915343) (lf 52228882915343)) (node (lf 9076653869361316282518) (lf 8264852997332330070040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 12013928496) (lf 14967070875) (lf 14967070875)) (node (lf 1711438235534573684) (lf 7969714100451206758426) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 13355901063) (lf 3227913) (lf 999913477492162596) (lf 13355901063)) (node (lf 125905424130181) (lf 1135014321366990912) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 900805694897848348) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670547) (lf 3440955) (lf 140750105870396) (lf 117108525670547)) (node (lf 129204361715875) (lf 123155772080156) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745223) (lf 9150548923247225389096) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 1044943974597197894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270031589472165906) (lf 3539321) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11879702697) (lf 109964048269376) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 9150621013826612281444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1044949472289554446) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 810733704162213916) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 8265006119719660945432) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 129756869058648) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726655) (lf 13959905306) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 286739) (lf 70927023841377) (lf 1062939682750627872) (lf 286739)) (node (lf 87046201075363972919820312) (lf 878294296917508126) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9224227824150620029082) (lf 1116976278525575192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490649) (lf 891789701160681480) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 900812293645844612) (lf 3162395) (lf 936857585553293354) (lf 900812293645844612)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288176160) (lf 1035913683719208988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500738633) (lf 127552476479496) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893331) (lf 3342663) (lf 15570960488) (lf 10268893331)) (node (lf 15906349221) (lf 95668786282536) (lf 15906349221) (lf 15906349221)) (node (lf 1044953874296258696) (lf 7822284280641524072506) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13577380161132323209264) (lf 17181016192) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 33537319477269) (lf 11275427880) (lf 33537319477269) (lf 33537319477269)) (node (lf 134702591025301) (lf 138552693194836) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426767385) (lf 13960110220) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956283577) (lf 1062939681945321492) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597603) (lf 70926620958785) (lf 108862389141536) (lf 1597603)) (node (lf 8265006124671624773784) (lf 1144021519011135528) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187765) (lf 7379454319987958022172) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772442787) (lf 6051198663690790535176) (lf 15772442787) (lf 15772442787))) (node (node (lf 95667109314694) (lf 3309861) (lf 8781695107665167712298) (lf 95667109314694)) (node (lf 128104984289447) (lf 1144040762276560998) (lf 128104984289447) (lf 128104984289447)) (node (lf 7121298999747529801888) (lf 8412679154799943008286) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608430249) (lf 999883789067599898) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48930482233353) (lf 3391845) (lf 127558247841886) (lf 48930482233353)) (node (lf 97318524510351) (lf 109962840309806) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 6936669404126758780942) (lf 2023635) (lf 2023635))) (node (node (lf 846763051944411276) (lf 15302418532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515687) (lf 16643981424) (lf 1515687) (lf 1515687)) (node (lf 136903762026697) (lf 135805524934676) (lf 136903762026697) (lf 136903762026697)) (node (lf 16980599019) (lf 8191327227616722354196) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 1157564758855778496) (lf 140748226822176) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 954870335869190202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9298023808194401697948) (lf 7822257242551085383708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611172) (lf 6936714436824497684488) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 46731190542357) (lf 3391797) (lf 140749300564016) (lf 46731190542357)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 1044928581434409002) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307817394313) (lf 3441009) (lf 119307817394313) (lf 119307817394313)) (node (lf 8781442908838841073806) (lf 136351522422836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1135023662652325972) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 7305676343195658960910) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 1008913529116033048) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639449) (lf 7895963151853741735960) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 114362498310214) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 7969759136447480545306) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 22541666164743) (lf 3162383) (lf 118758262374436) (lf 22541666164743)) (node (lf 125906229436549) (lf 109964249923656) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 954848890426392604) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 103363220307976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 3350935) (lf 1071971073811923014) (lf 117108525703317)) (node (lf 12685025451) (lf 136349911810076) (lf 12685025451) (lf 12685025451)) (node (lf 5973286921) (lf 1026913081534218280) (lf 5973286921) (lf 5973286921)) (node (lf 1648386740367253550) (lf 1704076) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (node (lf 105564995961000) (lf 125357211287616) (lf 105564995961000) (lf 105564995961000)) (node (lf 1777753) (lf 9372063008604333998182) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 8191327224318187470862) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 900805696709787676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 8412670144302153367576) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 16577790056) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985967) (lf 8191327230915257237530) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 93469226123296) (lf 1204357)) (node (lf 88521357631641) (lf 1116979578335592478) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 6641539521041959993372) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490593) (lf 1071933686255829000) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1155211) (lf 3293467) (lf 1071971071932874794) (lf 1155211)) (node (lf 57727649128485) (lf 123158389456992) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744829) (lf 1144000075715706908) (lf 141300197744829) (lf 141300197744829)) (node (lf 66528037642281) (lf 1062971566977695752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546515) (lf 3490135) (lf 1044957173300133982) (lf 10671546515)) (node (lf 1062952877965000868) (lf 109962437656616) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1925339) (lf 8486457139288823463994) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 1153043559793819742) (lf 1007733) (lf 1007733))) (node (node (lf 103914654638235) (lf 13087703092) (lf 103914654638235) (lf 103914654638235)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 135804585345118) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956185305) (lf 7969786154746709934100) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 73733) (lf 141304359002305) (lf 13959954464) (lf 73733)) (node (lf 2885984291) (lf 1116999921649516590) (lf 2885984291) (lf 2885984291)) (node (lf 16980091067) (lf 8486258964412544385052) (lf 16980091067) (lf 16980091067)) (node (lf 13134604255219359170596) (lf 8781316786604770230280) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1812111379) (lf 3162411) (lf 7969885249331675054128) (lf 1812111379)) (node (lf 128104984289445) (lf 1135043458626453624) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933327044768) (lf 7084387486198430908456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835670185) (lf 792721504743063584) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84122774184073) (lf 3424615) (lf 15839592552) (lf 84122774184073)) (node (lf 105015240155279) (lf 125356003328046) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 1026930673720262728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 6272613639069771235342) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 1597552) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466535) (lf 139654620758136) (lf 1466535) (lf 1466535)) (node (lf 136904298930329) (lf 1112511164489383968) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114816731) (lf 127553281785876) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 1153051257717391392) (lf 4764852231)) (node (lf 125905424130211) (lf 1144021520219095098) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592287) (lf 9150422815860589019164) (lf 4362592287) (lf 4362592287)) (node (lf 61029808136231) (lf 1062939681140015112) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 108864268189756) (lf 83418980732527781374738436)) (node (lf 163830319898658) (lf 92369446043676) (lf 163830319898658) (lf 163830319898658)) (node (lf 1035945575462789314) (lf 9150485872852442087464) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639781) (lf 11812306992) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7969714099905612644488) (lf 3391859) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737416622121) (lf 116560715481146) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511405016791359471638) (lf 9371954913417183887446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980582645) (lf 936845489046159374) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 1135014318682636312) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120705081) (lf 756688307798474776) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1704115) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 96767358402586) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205152082650513412) (lf 3293455) (lf 127554355527716) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 963886881576763476) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 8265105201110486532124) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 7969885227341442498568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 3522881) (lf 122059079008326) (lf 117108525670533)) (node (lf 11476967565) (lf 95668115193886) (lf 11476967565) (lf 11476967565)) (node (lf 128107132035271) (lf 9371981909726180720680) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485231) (lf 130855843496046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532083) (lf 138551351017536) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 98415687041032) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089207) (lf 130851414065166) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 963856091493089308) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064422427) (lf 9298113859841822457880) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621479582) (lf 2023660) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358756543) (lf 15838953498) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1204359) (lf 70926889590897) (lf 936845490254118944) (lf 1204359)) (node (lf 123705863954585) (lf 963877533915988008) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 7895918118056491204636) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345375905) (lf 6272532570977943535624) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 85771370446980) (lf 3359007) (lf 8560262121186212380714) (lf 85771370446980)) (node (lf 89464347790445215167578120) (lf 1035953271707844708) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115557171377) (lf 7084306415907579953182) (lf 106115557171377) (lf 106115557171377)) (node (lf 108807456308923179341512744) (lf 1044913188271620110) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14429642887) (lf 3244383) (lf 122060286967896) (lf 14429642887)) (node (lf 1062952877964951692) (lf 126455112319016) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15034097864) (lf 954868681635692608) (lf 15034097864) (lf 15034097864)) (node (lf 111830139851395718072385586) (lf 130857722544238) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223348365) (lf 13087801408) (lf 88521223348365) (lf 88521223348365)) (node (lf 9002857884217955877012) (lf 138553498501216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 16577822860) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812229816) (lf 103364025614356) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 9463472261) (lf 141304224751841) (lf 8191327234213792120864) (lf 9463472261)) (node (lf 11476983971) (lf 1026927929504596020) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472885) (lf 7822203199355556839452) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 1062934183581794312) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10403094675) (lf 3309867) (lf 1044949474571255856) (lf 10403094675)) (node (lf 101716705222793) (lf 92369177608216) (lf 101716705222793) (lf 101716705222793)) (node (lf 1859779) (lf 837761897184313384) (lf 1859779) (lf 1859779)) (node (lf 1117020816129196200) (lf 1044923083876270112) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 119307280507017) (lf 3342697) (lf 17181802624) (lf 119307280507017)) (node (lf 131403384971431) (lf 105565196386356) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530389) (lf 1117002666804641864) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056518695862450) (lf 6272631653468280750094) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165847) (lf 16913031292) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023615) (lf 6862891440528599253016) (lf 2023615) (lf 2023615)) (node (lf 9150593986187843141784) (lf 972867687452180516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9372081034554964132026) (lf 1062971567783002132) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1062946280088928292) (lf 13355786375)) (node (lf 12148088997) (lf 1026927930309902400) (lf 12148088997) (lf 12148088997)) (node (lf 8523341883) (lf 8265006121918684200988) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 8781415865796572561416) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 86321931657363) (lf 3506487) (lf 122058407919676) (lf 86321931657363)) (node (lf 11745452195) (lf 105563585773596) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 954855487496159272) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 12617613372) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1369129474381430824) (lf 12483166266) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122610110881943) (lf 1117010363386036310) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 103363622961166) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 756690508633669660) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 7084387477402337886232) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932668993566) (lf 135805659644014) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 1139548161054703804) (lf 936857584479551514) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 92919001325703) (lf 3227925) (lf 1062971568856743972) (lf 92919001325703)) (node (lf 11342766215) (lf 1117009265149542484) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 1008892085954936860) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243913) (lf 972891877848842248) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822230220957885309074) (lf 3260741) (lf 140750776959046) (lf 7822230220957885309074)) (node (lf 15906201741) (lf 116558836432926) (lf 15906201741) (lf 15906201741)) (node (lf 128106595147913) (lf 7822257252446690033710) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663150) (lf 1044953870201847896) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 8043492070650799079562) (lf 3473791) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661720085) (lf 13422690376) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 98415821291534) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024345) (lf 6493974571253223391252) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 53328528793625) (lf 1026927927893983260) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 9150548914451132366872) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010329689) (lf 129757271711838) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881521099734106334) (lf 1062971568185655322) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 286725) (lf 2105473) (lf 7969732118148251156512) (lf 286725)) (node (lf 53330676293657) (lf 1116999920441557020) (lf 53330676293657) (lf 53330676293657)) (node (lf 138001260044443) (lf 1026904285441196056) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 1153049059969204328) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 110512261243017) (lf 3424537) (lf 103365502009386) (lf 110512261243017)) (node (lf 15503581351) (lf 1035945575126450262) (lf 15503581351) (lf 15503581351)) (node (lf 96716463925156082222497824) (lf 9150611967044938924060) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642341) (lf 8560262102494514708488) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2080579607) (lf 3227975) (lf 1044953874765250648) (lf 2080579607)) (node (lf 15906349233) (lf 136350046027806) (lf 15906349233) (lf 15906349233)) (node (lf 1044953874766045382) (lf 1035923579323858990) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 70926084202545) (lf 15570403432) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18143888236565) (lf 13087506460) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 135801095684138) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445145505848) (lf 9445453623052120358932) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1597579) (lf 70926889394241) (lf 7969840204539308245024) (lf 1597579)) (node (lf 123708011454617) (lf 1116985075893731368) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658630518499585720348) (lf 9371657643955939688476) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15504023779) (lf 78074452492296) (lf 15504023779) (lf 15504023779))) (node (node (lf 1215997190170861574) (lf 3195173) (lf 130853293113386) (lf 1215997190170861574)) (node (lf 92919941079177) (lf 126456924340326) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 7379562407478526738462) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659625) (lf 891797398010511386) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 18143619751945) (lf 3490145) (lf 1062971572346404952) (lf 18143619751945)) (node (lf 61026049810447) (lf 98967723868206) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 1144019866925006912) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 6051225688587089690638) (lf 2007219) (lf 2007219))) (node (node (lf 720662262378037388) (lf 15033524320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 93696104730989123072213014) (lf 15435956326) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709622493385) (lf 806232304161914900) (lf 123709622493385) (lf 123709622493385)) (node (lf 8389615675) (lf 1071971070456479764) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 1157564759124410560) (lf 127554087092256) (lf 11074183301)) (node (lf 55528894308389) (lf 1144021519816441908) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091061) (lf 8264952078723155656732) (lf 16980091061) (lf 16980091061)) (node (lf 1062977070778040484) (lf 8191075019440519381000) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 15944596496403) (lf 3244337) (lf 127555160834096) (lf 15944596496403)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229559387750471) (lf 864783494948585512) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15906726059) (lf 129753379078180) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280490633) (lf 3309935) (lf 1153051262549229672) (lf 119307280490633)) (node (lf 131404458745999) (lf 125356405981236) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109332) (lf 9150611997831264501844) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131061) (lf 90169483231246) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882882575) (lf 878300893584719896) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515577) (lf 7084306412609045069848) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 16577331248) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619388) (lf 87971265249306) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13356032135) (lf 3260681) (lf 129756332064804) (lf 13356032135)) (node (lf 12148056197) (lf 1144021520621748288) (lf 12148056197) (lf 12148056197)) (node (lf 12953575583) (lf 9298059818845317169180) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 1062946278209880072) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283283) (lf 3522875) (lf 972891882009591878) (lf 117110136283283)) (node (lf 129205167055019) (lf 125354795368476) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 1008898683024703528) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291503) (lf 129755660779590) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1270046982769180699) (lf 3187075) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 9076770979996205891734) (lf 1117018059967430756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 129756331884558) (lf 16443416757) (lf 16443416757))) (node (node (lf 7010483411371519295630) (lf 878300893853155356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 864774698855563288) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 135805525491800) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747966) (lf 1071971070859132954) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1161947396767268868) (lf 70927023841345) (lf 9445471644047699640352) (lf 1161947396767268868)) (node (lf 10625756967207516225564) (lf 878300893987373086) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9224218816401005428890) (lf 1143997876692451352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179297) (lf 972854494453497864) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7379454317793297612932) (lf 3195163) (lf 13960036394) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268019740704) (lf 9150620974244193681436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 15838806024) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671562903) (lf 3391829) (lf 1933520) (lf 10671562903)) (node (lf 15906152589) (lf 98967321215016) (lf 15906152589) (lf 15906152589)) (node (lf 1044953874766045320) (lf 8412580091001303466042) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1657386792662138928) (lf 1044957168736731230) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10478020867438799962132) (lf 13087604776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584173128) (lf 1466508) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641238745) (lf 8781388850795878055956) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7158066364012550996100) (lf 70926084087873) (lf 8191246169420499304480) (lf 7158066364012550996100)) (node (lf 1008911880453079196) (lf 954870335063883822) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953559227) (lf 7822176177757792567324) (lf 12953559227) (lf 12953559227)) (node (lf 8634112179769926238370) (lf 6493920521460625080328) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95668115988618) (lf 3408169) (lf 9445777894319919530026) (lf 95668115988618)) (node (lf 128104447402121) (lf 136352529055856) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 8412724190796216795166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899593) (lf 1044919785341386778) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84628054252200188107210772) (lf 3457381) (lf 15839510622) (lf 84628054252200188107210772)) (node (lf 131403519221931) (lf 116559910174766) (lf 131403519221931) (lf 131403519221931)) (node (lf 14698602707) (lf 8486466154184659615816) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7969687072256372719630) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413179532) (lf 15436177510) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1515671) (lf 16912449648) (lf 1515671) (lf 1515671)) (node (lf 119311307448473) (lf 1153019920830693396) (lf 119311307448473) (lf 119311307448473)) (node (lf 16980599003) (lf 1062968269248069652) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1543577607) (lf 1157563659344150720) (lf 1062971568588308512) (lf 1543577607)) (node (lf 10773348927599102173188) (lf 107214866874426) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 936838891573641224) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3424565) (lf 1062971569662050352) (lf 46732801155093)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118210990497927) (lf 8412616109902717845544) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772442795) (lf 1153014972491497514) (lf 15772442795) (lf 15772442795))) (node (node (lf 119309428072601) (lf 3457393) (lf 119309428072601) (lf 119309428072601)) (node (lf 8781505959783715651726) (lf 138550545711156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 1144030862041284692) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 936842190511226894) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282395) (lf 1035935126880305176) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 8264898033328603856920) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 13289021510) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 93468823470106) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 1062968270321811492) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 1117002668079775816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 9150539909450900865052) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 8560136001704948105224) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190661) (lf 3375425) (lf 118760544075846) (lf 99516071190661)) (node (lf 11879669901) (lf 138548935098396) (lf 11879669901) (lf 11879669901)) (node (lf 7047028745) (lf 9150611973642008690728) (lf 7047028745) (lf 7047028745)) (node (lf 13503584177088541540398) (lf 122059750473822) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 126456722931776) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 1135043453861691504) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 122055320911886) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 900827138327379996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 8486457120597125791768) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 1933363) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 1062968269650722842) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1335429) (lf 70927023743073) (lf 8560054950105794822176) (lf 1335429)) (node (lf 106113677910173) (lf 1116999920575774750) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026781) (lf 6862900449926877265948) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345441489) (lf 5682236760618164142088) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171595) (lf 3326235) (lf 1153035865225691178) (lf 1171595)) (node (lf 57727112224777) (lf 1117015862219309152) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691323553) (lf 9298275991627431346204) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129453998121) (lf 1062977064535916552) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429642899) (lf 3277145) (lf 1071978771064406110) (lf 14429642899)) (node (lf 1062946280492531852) (lf 116559507521576) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1794187) (lf 9150539925943575281722) (lf 1794187) (lf 1794187)) (node (lf 958563) (lf 129757942481000) (lf 958563) (lf 958563))) (node (node (lf 86322065875085) (lf 12483387450) (lf 86322065875085) (lf 86322065875085)) (node (lf 9002857885867424759972) (lf 139652339056726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 127555362455656) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185273) (lf 96766955749396) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483200005) (lf 141304358969569) (lf 129756332032032) (lf 2483200005)) (node (lf 11208532131) (lf 878304193998700596) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 756690506821730332) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132963) (lf 7969687068957837836296) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1812127763) (lf 3195179) (lf 108863462883376) (lf 1812127763)) (node (lf 101716168319113) (lf 1144050657881211000) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602263833815416992) (lf 7822257249148155150376) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1117020816129425608) (lf 972865489838211104) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 119307280507029) (lf 3178857) (lf 130857453863016) (lf 119307280507029)) (node (lf 131404458762415) (lf 11677859886) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7969714093854136991758) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121435) (lf 16644137080) (lf 34636831121435) (lf 34636831121435)) (node (lf 1466519) (lf 139654889193596) (lf 1466519) (lf 1466519)) (node (lf 136903761928345) (lf 1044933530578911264) (lf 136903761928345) (lf 136903761928345)) (node (lf 17114816699) (lf 15838904340) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 93469494558756) (lf 9597689991)) (node (lf 12148056227) (lf 954870336271843392) (lf 12148056227) (lf 12148056227)) (node (lf 8523358271) (lf 9297996768450533867548) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 7969759126551875895304) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371656237074) (lf 3359031) (lf 13960183868) (lf 83418980840616371656237074)) (node (lf 163831125229611) (lf 95667980976156) (lf 163831125229611) (lf 163831125229611)) (node (lf 963880284776317062) (lf 7896161319033439420456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726117) (lf 999895883695505456) (lf 15906726117) (lf 15906726117))) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110882003) (lf 1035945569556414550) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114405) (lf 96766553096206) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326799) (lf 1144021517937393688) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825541145) (lf 7084360455804573614104) (lf 3825541145) (lf 3825541145)) (node (lf 1576329145255452758) (lf 2023632) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1153060609606975724) (lf 8191147086930162090010) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 79791760605869319544422404) (lf 3326223) (lf 15839035428) (lf 79791760605869319544422404)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 9371810785588751483038) (lf 9150548916650155622428) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273498697) (lf 108860778528776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136348821) (lf 3547567) (lf 127556637229126) (lf 117110136348821)) (node (lf 15906201765) (lf 98966650126366) (lf 15906201765) (lf 15906201765)) (node (lf 114912455614601) (lf 1116985074618597416) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 140751448146048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466531) (lf 139650862661696) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 12013600776) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 140747018862606) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 963877533110681628) (lf 35736342749213) (lf 35736342749213)) (node (lf 94902964506261946789871642) (lf 9371900836136794882072) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1144037465621446814) (lf 17181335680) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140204578824415) (lf 130852219371546) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1335431) (lf 70926889590881) (lf 7969786161343779700768) (lf 1335431)) (node (lf 123708011454623) (lf 1008898684836642856) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 8264852999531353325596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976446263456) (lf 6493893499862860808200) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1171471) (lf 3178785) (lf 1062968270724464682) (lf 1171471)) (node (lf 89464347826474012186542088) (lf 125357412712548) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115557105825) (lf 7379454321087469649950) (lf 106115557105825) (lf 106115557105825)) (node (lf 108807751488355205487591464) (lf 972858892768444436) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 127557845188696) (lf 7895918115861830975622)) (node (lf 1433647) (lf 11275206696) (lf 1433647) (lf 1433647)) (node (lf 15034097864) (lf 9298113881832055013440) (lf 15034097864) (lf 15034097864)) (node (lf 2023669) (lf 140753327194240) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638229) (lf 13423370312) (lf 103914654638229) (lf 103914654638229)) (node (lf 516153) (lf 139653010145376) (lf 516153) (lf 516153)) (node (lf 123709622509721) (lf 130853897338990) (lf 123709622509721) (lf 123709622509721)) (node (lf 9187586568371679461560) (lf 108861583835156) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10000343173) (lf 141304224751809) (lf 8560262115688654241824) (lf 10000343173)) (node (lf 15235080355) (lf 1035935128759353396) (lf 15235080355) (lf 15235080355)) (node (lf 12953559197) (lf 8264925057125391384604) (lf 12953559197) (lf 12953559197)) (node (lf 130307766132901) (lf 8781343808202534502408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161191059) (lf 3326251) (lf 1071971072335527984) (lf 14161191059)) (node (lf 128105521225897) (lf 98966247473176) (lf 128105521225897) (lf 128105521225897)) (node (lf 6778691657) (lf 7379562412976084877352) (lf 6778691657) (lf 6778691657)) (node (lf 1117020815994978472) (lf 129753110642720) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520954912905) (lf 3211631) (lf 140753461313646) (lf 88520954912905)) (node (lf 105015105904783) (lf 109963242962996) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704738771093) (lf 8265105231896812109908) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 6493992582353198022670) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121423) (lf 17046790270) (lf 34636831121423) (lf 34636831121423)) (node (lf 1368215) (lf 7084252369413516525592) (lf 1368215) (lf 1368215)) (node (lf 9150593986187708924056) (lf 12013830180) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2072701) (lf 1062977065341222932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 103365099356196) (lf 10134610055)) (node (lf 11342749829) (lf 1035935129564659776) (lf 11342749829) (lf 11342749829)) (node (lf 8523341871) (lf 9298023790048298139676) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 7305703361494888349704) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190675) (lf 3522871) (lf 127555966140476) (lf 99516071190675)) (node (lf 12550791339) (lf 109961632350236) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 9150539916047970631720) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 1044938477039059004) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 1369155862660497448) (lf 136351925076026) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 119311441649815) (lf 1144031961552912470) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 8560136005003482988558) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076303) (lf 878294296783290396) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622761) (lf 7822257240352062128152) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 14496981080) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609204256956) (lf 108861986488346) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 110511187370119) (lf 3277077) (lf 1071986464693010468) (lf 110511187370119)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 9150593952646429409308) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454243881) (lf 13959757832) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 1062971571138445382) (lf 7822230218758660702340)) (node (lf 12685025445) (lf 117658348077086) (lf 12685025445) (lf 12685025445)) (node (lf 128107668971721) (lf 7379562416274619760686) (lf 128107668971721) (lf 128107668971721)) (node (lf 139654017630382) (lf 129756868739160) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 8043618172539944263818) (lf 3506559) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93089501971846011145191444) (lf 136352864600136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 98417029251104) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950943320) (lf 87970862596116) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 53330676293663) (lf 1035935127148740636) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 9371909843336049639448) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 135805525540958) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106302) (lf 1062977065743876122) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155655) (lf 70927023841401) (lf 90170691190816) (lf 155655)) (node (lf 10625612834976808796184) (lf 1134992877333479452) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7010609527555859234970) (lf 9371972893730832941080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585337444088872992) (lf 1153057309863182440) (lf 1585337444088872992) (lf 1585337444088872992))) (node (node (lf 756688309476966532) (lf 3490073) (lf 8560136020396645777450) (lf 756688309476966532)) (node (lf 15503515783) (lf 117660831318102) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 9298185919634883772444) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454227529) (lf 1062968268442763272) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838675991) (lf 3260743) (lf 129756869296216) (lf 5838675991)) (node (lf 15906250893) (lf 138549069316126) (lf 15906250893) (lf 15906250893)) (node (lf 972891882211819656) (lf 1144009971320356910) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 70926084153393) (lf 1933452) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 33537319477275) (lf 10604339230) (lf 33537319477275) (lf 33537319477275)) (node (lf 101716973625493) (lf 14227996756) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 135801498337328) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956283625) (lf 7969732111551181389844) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335443) (lf 70926621089889) (lf 103364830920736) (lf 1335443)) (node (lf 864779649745649816) (lf 1116999921246863400) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126696767516) (lf 6862945485923151052828) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15772475619) (lf 8190993954647226564616) (lf 15772475619) (lf 15772475619))) (node (node (lf 96217938911367) (lf 3227941) (lf 8560289142783976652842) (lf 96217938911367)) (node (lf 128104447402149) (lf 1117019164512288870) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695649) (lf 8265006123018195828766) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915977) (lf 972862191303327770) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 48930482233365) (lf 3514795) (lf 1062977069904625752) (lf 48930482233365)) (node (lf 91277957943850287122137102) (lf 102266258800686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 9298276011418640646208) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 6272586617472006963214) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228692) (lf 15033983072) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1515699) (lf 136354877866086) (lf 1515699) (lf 1515699)) (node (lf 136904298930389) (lf 12013699092) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523833403) (lf 1153035863749296148) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 738671712145571973) (lf 9482770506747171569856) (lf 15839002656) (lf 738671712145571973)) (node (lf 10773132748219717271556) (lf 878307492936286266) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 139100905971869) (lf 9297969746852769595420) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099005867797004452) (lf 1062937482116726792) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 29138736029715) (lf 3309873) (lf 15839133744) (lf 29138736029715)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762355195910) (lf 9150449844055423057960) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040943843) (lf 11409653802) (lf 16040943843) (lf 16040943843))) (node (node (lf 119309428007061) (lf 3342703) (lf 9445804950002544263272) (lf 119309428007061)) (node (lf 7010555477762724118670) (lf 126455917625396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154714497172) (lf 9371972926716181774420) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 8191093037137563779086) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550765582) (lf 878307490654584856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362543157) (lf 7379454317788934766616) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 1112519961656279088) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619388) (lf 9445453626350655242266) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 1071971071530221604) (lf 7305658333200028598407)) (node (lf 15369412773) (lf 1026930679290298440) (lf 15369412773) (lf 15369412773)) (node (lf 17114341567) (lf 8265096193911231774748) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 8781442887394336833544) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 86321931657349) (lf 3178813) (lf 13960265798) (lf 86321931657349)) (node (lf 8633913991695749628042) (lf 126454307012636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 9150593959243499175976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740367253606) (lf 1071965572361470022) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1270046982634954770) (lf 3219847) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106114751783081) (lf 117660629778496) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061472918) (lf 1117019159479058534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040562678857908) (lf 1071971070053826574) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191075032088930599054) (lf 837755301926486044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 7896161310237346398232) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 16577708126) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 1153035864151949338) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 70927023808625) (lf 936842191719186464) (lf 1106053)) (node (lf 10625756967207516225560) (lf 86870747643934) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9224227823600260169882) (lf 9372062965723380514840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 9396355080) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900812294652502150) (lf 3244315) (lf 999913477894815786) (lf 900812294652502150)) (node (lf 26940786663433) (lf 1144031966183538774) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228420168508112928) (lf 1116978477548830748) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 57731139051561) (lf 130851011411976) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893319) (lf 3359063) (lf 15973613678) (lf 10268893319)) (node (lf 15906349197) (lf 102265856147496) (lf 15906349197) (lf 15906349197)) (node (lf 1794243) (lf 9150449853951027707962) (lf 1794243) (lf 1794243)) (node (lf 13577380161132323209264) (lf 129757271392350) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 88521223397525) (lf 13087653934) (lf 88521223397525) (lf 88521223397525)) (node (lf 134702859460757) (lf 123159664394326) (lf 134702859460757) (lf 134702859460757)) (node (lf 103971162662587912732344344) (lf 2023564) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 93468420816916) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 141304359002361) (lf 1062958374448578592) (lf 1409359877)) (node (lf 1008911880453079192) (lf 963877534318641198) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12685107381) (lf 8264898035527627112476) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3424553) (lf 103365904662576) (lf 783713206178758790)) (node (lf 101716705222821) (lf 138551552344176) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545760) (lf 7379508369780556333096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899561) (lf 129752707989530) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84628054252196339615170568) (lf 3359079) (lf 130856782774366) (lf 84628054252196339615170568)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 963880278936961096) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 84671925010446) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (node (lf 2023609) (lf 17046683760) (lf 2023609) (lf 2023609)) (node (lf 136904298930377) (lf 114361223086112) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980598971) (lf 8781623037976501747732) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 1062977066146529312) (lf 2617319431)) (node (lf 11342749859) (lf 1116999922454822970) (lf 11342749859) (lf 11342749859)) (node (lf 4362592315) (lf 8412553052910864777244) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 7969732104954111623176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801187861) (lf 3473717) (lf 1062977067220271152) (lf 46732801187861)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 8486403086197690269736) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846250155) (lf 891809492638416944) (lf 16846250155) (lf 16846250155))) (node (node (lf 119309428007049) (lf 3482023) (lf 119309428007049) (lf 119309428007049)) (node (lf 8781505959783715618958) (lf 139650057355316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 9372081013107238862932) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 93468018163726) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326811) (lf 107212585173016) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 8412471985918548705304) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 129755661099078) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 8560054946807259938842) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740061028098481635332) (lf 3244303) (lf 8781623046772594769956) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 8781496930589865377800) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3408193) (lf 8560262136579375169606) (lf 117110136316053)) (node (lf 15906250923) (lf 139648446742556) (lf 15906250923) (lf 15906250923)) (node (lf 57730333745161) (lf 1035920280788975656) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648386740300070958) (lf 127557308612712) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 12885819456) (lf 483379) (lf 483379)) (node (lf 66526426882133) (lf 1144050653250650224) (lf 66526426882133) (lf 66526426882133)) (node (lf 974935) (lf 127552879132686) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 954848892238331932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9150449853405299277976) (lf 954846691403137048) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621479638) (lf 1933491) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358887647) (lf 122056126218266) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597573) (lf 70927023743041) (lf 9445498665645463912480) (lf 1597573)) (node (lf 123705863954589) (lf 954855489308098600) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 7084261378811794538524) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709622460577) (lf 5903597689503081414664) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3490077) (lf 118758665027626) (lf 1269899)) (node (lf 57727649128457) (lf 1117015865977405536) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 9372062967922403770396) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500509225) (lf 792711609138413582) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546503) (lf 3162463) (lf 129757943038056) (lf 10671546503)) (node (lf 1062952877965000844) (lf 117659019165736) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1925259) (lf 900825486107148352) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 1071984264059142248) (lf 958547) (lf 958547))) (node (node (lf 103914386186389) (lf 13087752250) (lf 103914386186389) (lf 103914386186389)) (node (lf 9002857885867424759956) (lf 15033303136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 135805256433768) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445854497302812360920) (lf 8560081965106489327636) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 172037) (lf 141304358969537) (lf 1153035864554602528) (lf 172037)) (node (lf 11476967587) (lf 878307492533633076) (lf 11476967587) (lf 11476967587)) (node (lf 12953559221) (lf 9150341751067296202780) (lf 12953559221) (lf 12953559221)) (node (lf 128108474425509) (lf 84671522357256) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5570256915) (lf 3244331) (lf 13960085552) (lf 5570256915)) (node (lf 128105521160357) (lf 1144052856904466556) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 8412553059507934543912) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 10738565152) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88520954929289) (lf 3211625) (lf 140753058660456) (lf 88520954929289)) (node (lf 131403519221903) (lf 138550143057966) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973385237) (lf 1035937872975020104) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 87970459942926) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 16644595832) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564839) (lf 5829873772398985314328) (lf 1564839) (lf 1564839)) (node (lf 9150593986187843240136) (lf 129754385874976) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16846250171) (lf 130851816718356) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 936845490522554404) (lf 10134560903)) (node (lf 15369281699) (lf 963877535526600768) (lf 15369281699) (lf 15369281699)) (node (lf 4228341807) (lf 9371783744745506291740) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777123) (lf 93467615510536) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83418980840616371454885892) (lf 3408183) (lf 118759872987196) (lf 83418980840616371454885892)) (node (lf 163831125205026) (lf 98966515908636) (lf 163831125205026) (lf 163831125205026)) (node (lf 1035937878814244998) (lf 8265096200508301541416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484331) (lf 1044931879969292336) (lf 16980484331) (lf 16980484331))) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62126769446959) (lf 125356808634426) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 9150621006130030886998) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114389) (lf 8560081961807954444302) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 711654512359882780) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639529) (lf 7822230218754297856024) (lf 8120639529) (lf 8120639529)) (node (lf 1576312652513853470) (lf 15839396019) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 1153060609606975676) (lf 7969840201240773361690) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9740205152083657170950) (lf 3178773) (lf 130852890460196) (lf 9740205152083657170950)) (node (lf 11342766243) (lf 1035944475614822484) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8560181037701221892104) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 15839313990) (lf 6641530511650192507012)) (node (lf 12684976269) (lf 105563719991326) (lf 12684976269) (lf 12684976269)) (node (lf 128107668906183) (lf 1134999473396514856) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654017663206) (lf 14496661592) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 116561655005256) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 16577003528) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023639) (lf 8781695092272004923406) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793629) (lf 1008892087766876188) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178124558541550665770) (lf 8265105198911463276568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 17181892736) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140204578824383) (lf 140747824168986) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597575) (lf 70926889590849) (lf 96767761055776) (lf 1597575)) (node (lf 106113677893785) (lf 1026927928699289640) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 8412426952121298173980) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564909216) (lf 6936615357632695353352) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 148436083138566) (lf 3211553) (lf 122057199960106) (lf 148436083138566)) (node (lf 89464347826477860678582280) (lf 1117018065000661092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197728433) (lf 7822176178857304195102) (lf 141300197728433) (lf 141300197728433)) (node (lf 108807751488355205353373736) (lf 9933258772) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1253401) (lf 3318163) (lf 15839461464) (lf 1253401)) (node (lf 26941189349391) (lf 136350717116456) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712328) (lf 9371900858127027437632) (lf 1712328) (lf 1712328)) (node (lf 2056437) (lf 1153052355886841966) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638221) (lf 14228217940) (lf 103914654638221) (lf 103914654638221)) (node (lf 466983) (lf 15301738596) (lf 466983) (lf 466983)) (node (lf 136903762043081) (lf 140749501988992) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302006923448) (lf 972891878654148628) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11074084997) (lf 141304224555201) (lf 1062968270053376032) (lf 11074084997)) (node (lf 15235113123) (lf 107214464221236) (lf 15235113123) (lf 15235113123)) (node (lf 16980123837) (lf 9297942725255005323292) (lf 16980123837) (lf 16980123837)) (node (lf 134706081079461) (lf 936836692550352904) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161240211) (lf 3440943) (lf 118759067680816) (lf 14161240211)) (node (lf 128104984289417) (lf 102264782405656) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459221260487163908) (lf 7822284270745919422504) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040960235) (lf 1153009474933358624) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715631349909) (lf 3244399) (lf 1062977070307278942) (lf 101715631349909)) (node (lf 131404458746027) (lf 116560312827956) (lf 131404458746027) (lf 131404458746027)) (node (lf 134154915848402) (lf 9150548947436481200212) (lf 134154915848402) (lf 134154915848402)) (node (lf 8389599349) (lf 6936714440123032567822) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165839) (lf 17047249022) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 7822122132363240767512) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 129754385907748) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607229) (lf 1153051256912085012) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 108862657576996) (lf 11208351879)) (node (lf 15369314469) (lf 107215269527616) (lf 15369314469) (lf 15369314469)) (node (lf 8523341855) (lf 8412616103305648078876) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 936845488643506184) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235091) (lf 3359035) (lf 15839232060) (lf 117108257235091)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 7047028807) (lf 8265105207707556298792) (lf 7047028807) (lf 7047028807)) (node (lf 69826572574823) (lf 13288702022) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (node (lf 1369155863667154990) (lf 138550948364346) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 118211661586583) (lf 9371981940512506298464) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 108861181181966) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 783712106397941788) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 837753101091291160) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 1112511168247480408) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 8560181047596826542106) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325701) (lf 3293461) (lf 1153051257985826852) (lf 92919001325701)) (node (lf 11745419427) (lf 1135023667417153620) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 9298167905236374257692) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755017) (lf 1044949471886901256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 1062977068696666182) (lf 7822230220957683957892)) (node (lf 11879620749) (lf 123155906297886) (lf 11879620749) (lf 11879620749)) (node (lf 119311039013001) (lf 864786793483468846) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712696983726) (lf 1071975467966120024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618171440365453450) (lf 3539327) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93091568025198314593337380) (lf 138551887888456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 98417297686564) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 8560009907512451268628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 35736342732825) (lf 85771236016156) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399583387) (lf 9150593950447406153752) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010329633) (lf 1112519964743286878) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099733975230) (lf 9445777885523826507802) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p34985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f630d8520a4f704f404452798c1e148293bc943114149d64598965118149ce39287daa4df024c9375271812a49be02a80a8a4db1b2c173526b8eee1dcc2f7526987661cdc333489192862242933c237063549963e587cf0e75498e24c84a7078549861bb83750059231e48f88c6a4bf44442fd9108a4bb1b1428c525b811602241f48154a4b307440e983c2a4af09cc8a4525587d20562929c5130be1475e08a85628fff1dcc23691d6880f1dcc3ff439586e610bc1cb8395080e011412a80bb005949463d1876b10121b8c3f2524f86e203a41ef8396a4930dcc924524d813e01c4435c86b2497259442f41ef812e02541d683a903dd47ee8fd89b4a49311ac203524788ce12b2922c7710b5e46c2921c95510c51e7e3b8879ea4830d1c14286f6a477004400c83e507c6021a8fec5150be648ec2f74973a3fa25ca8c1c7712305489e04b8099012a489a91fc8ef070148f61f69182a477025c04a84650232079291cc4f30a352fee28a8bfb08ce17ba1fcc36f02be0fe291bc36f07f148d61d683a903c948ce24388f391e623d44b887c4a463024c769522f92ea25ca916c1c302c548ae1dc84b2a453088c25848f992ce23e28d8c6b32361489e2378347244b0ef40f25223920a25544375221813e001c0b151f9a3f2261a90fc8f311ea25c2466c95d11994876066838091bf25d446f521b84f20d1c1d482c4a407260c901898690af149442b521984fa19a290bc75d0a8d18d631a873aa42b07ac1c051d58ee20fac8ea52138ee21abc3cc521189fa146a907c77123a9483627f851ca41711942595209828203da903c7310fad481623886f8921f1da43a1916b0f0647f448751f783123aa2469c46d23ed216e42d88d287030db41c0520383ea2662486c96d121927a64f4882913fd216642c812ea4030dc421d83db0ebe0e5a8ffc0970126008400880f901fa111c0d451fd92ea255a8f7c3d70ed247ba8fdc9b9103e2662458c94f116147e604b80950bce079a8fbc099012e0dcc3da840ea3eb23c44adc95d12b547ce3ad87d690b321644b0439b86e20e6a8f8c099012e478e1b991e2a3df0a7c3c191ed9162253c4af51eb86e20f6c1cb41eb919625620f3c1e7077207aa8f4c75f0fad479e42d88f2a3cb1894320488592ba22128f1c461080d4786061812ca3bf1dc43aa91d907561e624a8c7710eb20f843cc485d90ba254438d51dda39222028edc5210a11215e42b890d0a71220e4658882a3b3189433448ef91de232e4b688caa3af1ed43ff48d590ba23541d248af92ba22ba497c975125d47563a98798929b253c4a651d38e660f0a5fdc515012e02540128023003200442f88bfb04320792242c8ed090947463d487d5060a1f5a443c4fd0a3d216642c8886a39f0dcc3b987b50e7547361b8839487330dc41cc51cb8f4a0fde1b783f6a39325d4487434d8f521ff21a5c34b076e0d328e3c10b02ad471611a82889adf23ec43ec94310f91f761b984090e4e0f0a1c9c37107251f663ee871f0fb133761b987af0819331e3bb81110a4e158a321c75b0fb61cbc3214cc186e6101a512c7711add28763ae87da942f2874512857f142d32fe3b88cdc8c971dd414086290ccd19166638cc10ade32fa2a1c71f0e62150a25ac6450e42192a0adc5371e41054e0ad83ad02a512c625a83a9096135be1f587570f3935b61d483b70591348e6918d6d101a35ba8e1c83908ce1ffa8e0c3e9059546fe0ac8157237b066c8dc51bb81d646e604980410135075e0ac81d7078546de1f2821902b112962528497078546d62ac84d4927323f434d885590aa24e246cc3b7095922fe1f3879e864f0c9c1d288bf12ba236226bc4b709ad46ce3b891b187d61e7a673cce7077220022a4c3e307d208ba2a0c5410e4615228d7c71f0e6214fa673c7730ac61cc43fd42cd84fa19aa163c2c707560b325ffc3eb0f392fee086810b0be214540164be997d22fc45fd856d17fd338e1f6879e99bb0fb43ce4bf797ee338c673856d19b92fde5fb8cdf0ade335a5fbc5730afe33525f4cbfd17ee15bc5f44bfd8ae615fc5f34bf5981e2ff42b78bf4a35b025405551ab8c2217d28d4c2850c4a199a8d3c7550f2d469608c85ed08e6158c39887fea347025405480ab0116022408c846f23430fa48b3518789ce461a8cfc965116546761ed84aea33706cc8ccc053013d465e018829500e522ee42a88baa32b1afc28c48ab923e22aa8c9c5bf0e7546468b682d2916b259c45a518f80a6463619180a0a2db45b445a518b8b8614628c4c039052213848c3c05100e5461619082d2a3071d4c3cd518180720a4c318824aa2ff0afc045495392da254a480c965120145f61d288c912ea23528bdc2b1011545e602980a0a2ef0ae4045516988e61ea48b4517592ca21aa8b9c137078545c64b2888aa2df22348b6c96710d9229e4aa88a6924b249c492516b8a4a15428b4c7730bce20c43ff40e781b6039c01651678eea09f41e1426388da1ed4205425384a6098c016516587ca087c0aa516388a607f424651618ee61bd48afc2850cd945768ae8d670d1233c28aec6710cee33d28adc6710cea34ea8acc27d0ccd455e2d09150a2ab15842b481110b79454e33886230c6545460888562a29f0af415583c2a29b018c26c514b878e104c24351498c46195212ec24f04ba00b23bec7690ef9) (ReplayFast.packedGroup 6 0x214a063c233048e031c428538584664604451919f05a54e0e43d888ea7031d641f0879a9a5b193c696537f87c60b129bec1c301454dee07b876501f1102e3d7840aa6f30754938537787ba47329bac64f09894dce36186c10e754dc607b80f90eca47329b7c76307354db6264831d0c9a1be29b5c54d098d4c2e119930aa6d30d0417345578aae14ca202c5c7080a05fa92bc6bf24ad4d9e98a886b00dd4d9605e853282031324911917881f7040400980faa6c7171439d5361a2b60cdc05581d303a249648a784a306d54d7e49889150c654d760e5930ea6b7070c04f5359917621fa9abc00909914d563e6873aa6a714b42f48562a6a31e4c30c884ca69f2134425934d8f52200a9a5c46d0f6a200a31ac63b0c694d263128666a68f0c7c8bc5345905e1f5a9a1c06126830cac8d6533f815201741e1533d8a4e158a8b9c14922e54cee23492bca673175c99bc91d120d4cd63ae87d6a667240442f53318a560302997c05b01114b7e30c92dea65b1ee4205532b87864ca6089811700594c9e8ba809ea323464405253258ec2151a991c23305a54c8639a8648a63f196c269531d80b600b298dc85f1202131a98cc00f01514c5e02b8086a62b012c8c653138a261bda31bc2390c6d4c46254822ea61f063c97e530d8e624ae2985c32505a54c2611a802ca60f02cc0b353058c9e1322981c4c926031ba44a28908a5ff00fc1588086a5fb02ec0bd52c9827a4b22943c3372359499e8a7836aa4af196c37c52118096027a8d1c131027e0f0a8b5c65d0d6d18de31b86570c59456e19b80aca2ab0184057514ba4ce49b28a4c1c3245a001c04f4ce78cb6135a5fec2a905760f0a4bac0610151075e08681d692db01548d1496b8eee4552487c56f121d259e30a921092cb026492e49558eda495a4a7c77319cd250e2c48bfc925b1db48a446558eda19521fdc36f07f50fd61b783f48aa31dbc2a8492b8ede45aa3c0c7690f011e163b487848eff1da43bf47838ed21e0a2a9c76f0aa51f9e3b587e68fd31dac3f447e58ed61f92493c67322b50df61b6837c86ff0db41bf438386da0e0a47ac44f229523ae1b9928691cb23d4472489991ea2262444c8f5111122f647588bc912b23ac44a487591d621d2006c967001922964b388a49227249c4894897924e225a48fc94f1259245e4b6896a922b25b449548e192da238244dc975113523a648f88e8920b250c48a485192aa214246dc9551209235e4b28916874b236c1d2484f91ae0e92006c84f0019214e429800c90a32144006528d8322026a91ec7712479483630b920ca3631dc48d8525188ba494290cc7752431475e29791d6869b1dcc1a6521387d6484a8efc6a123bd47663ba91d8a3871dcc8e151a58ee64692671c77119c5469e3b891a6917f1dc445f4bff8ee22ffa8d4c77523510b363ba82cc82fb025c0be4179812e05e20bfc09702fd060604b818089b312dc26c44d3896e134a057c095015d453625b914c8ff71dcc3fd440f86e6103a206c3730819200e3b988028ffb1dcc3fe440986e61022173c09905cd05ee04b817a8a6712e4299479d8ee21e723ccc7710f311e5e3b8879690031dcc40040c186ee03023cdc7710f350e5e1b883968cd31dd4334515f8eea457a336c7750cd919963ba8664a2b31dd48ac46678eea199a335c7750cd5135625b84d48c5b12ec316424186ea0902056c095015902a604a80a88137024c04d51578eee455a8a8c77722a115863bb85608ad31ddc2b445638eee158a2b3c7770acd49a604c928c8e5b1cb49344cc78b2e331a97dc6eb0bb225064a0891d92862472170c097004e0b840bf52f991f2218232cc6590e754bde19783c2928b247c4a252f38fc21baa02bc05725e54bd624a833506d54bce02c83c2a4db026493646998c9e1a62968c02f025201c2434c8eb10d1024615f808f811e003c048495380a24b4238dc3a50e36254c46b52f1856e0f0a055c09500be0d0c05552ef8eb61f6a976c5290b914bae0ec83c2a5d3227410652e78a060222972c2c107854b8e45d8892a5c30c741ad48dd874a23d446e52df8f2616f2446c96711194abe108807711434abc45052dda066061c7f152db87c612aa946c6cd251946862de86bd23421ad296cc6bd0d76189433652d7a5420c5a967c0950b86077496752d5852e01da969c25f058d4b4609584e500e1098e1b98262a59f05ec00d80a8a59b1ecc203433d867a0f0a965c055259300f404352c78fe20d1437d52bb88ca4aec0f652c587ca4a9c0a8440b86e611ac20552c3825601c2960ceb7030e3aa295fcb7516d220445b845658eee149c2ca8564a57b0dcc20552bb875a12aa95cc7770ac9257693b82069267257449952b78f2a211295ac6cb0df54ace0208195017603fa958d17111cd4abe4a18864a55b043492d52ab825601da954c86110f3259c43c486390c201d203cc95510c601de03c800100ed4a9e1dc84aaa54b0d84431895511894a3e025928ea36f04348db52a381ae21ee4aa887aa54308dc136529f840e222e445896511394a7602a91aca537015401d808aa533146494bc6c90d8e1cea94ac47b04194a4e136838707854a4605980d0a51f0a5c039528d847e0b9a945c7f90be54a263f786faa50f1ebc204528589761cea941c6cb0a31492e1f984269167492c459528187ca12aa93fc38701f9)) (q (ReplayFast.packedGroup 6 0x242aa73c4e500a2153499c84c6a9cb182428e543f89fe00eca1f946ca82b45c48cf816505a206bca0a54e389e21472a70c051099108be054822f00ba017c93154df8b26158a92dc08909aa044492d40bf817e14caa6ec60f0a35536e0ea8974a86f0f2ca1b492b821224aa9cec3cd0f01018e031939ca9b31f8437354d7a51619b2038c05109c201c2027c04f11a9535614c94d3a3da1e0a950c31725420c6a826c6010bf64132684c4672995316614c942b07052f5662c8bd5019603246844bd597aa2ef2a68c4b70a312f860928bb986f62ee25eacbd5019e2f82a67c06109a953360848538a9970f9425754c982224ae2a63c3b907520562a62c05126d5530e2d88152922b24544ac4429848a10a2a60caeb15be15bc57054bf83d60e0aa5ecaeb0afe2b8aa5dc02704d94eb69d68086a7df00f49f78086a97314dc0938ac4a96f2ae456b80cd15bd31665de8c43019a3162a5ac009048d48460e19210a9672b7456f84bd15c952c63ae87d4a95f16cc91e54ad8bce52ae2398800a95315ac2b18942a94f08d42878515007e01640164d399a72334c33c8ccea64f012c993807289ef196c37c834700c2136426b84f70ac5439627090e4a94b43c42708e86a20b39fc2759104a93703bca4d54a3802a026a599c10f021600b219fcb2b166612f4596433b86760cfc1e15149a2e245d48a454a185260dec1264e3185260a44718549f822a00b2a4ec66109b1526e3b28398a933044c0165497a45e2482052c0530149520627684df1ce12dee5898d3916f534eea408d3aa7b71d149ed549592b6252aa49c6811915524646f89689a731a4c33e8d38a91f19ec348869519e152363c985030b75522e28994898eea1dcc37b4e5d80a6012c72e5487809601caa42c06309ad45e602280f6a2df143c28a83b500ce49826a8cd5109c6139c73d4d51a1ca13bc7384d4184d212d269fc35f281245e269ed37d17d345bc916494397d2250c69e85750ae2350269ecd3f0b0235424a1c585128615ec69e54838d4647629fec04501f603e41b893fca9035204a4186950d0e33b2a41d48119ea1a3c6b254818d221a5c3458ceaa8ff015c0464d3ba8fe5204699868d1a75520634486931a6951fe6688cd30d0a3332a3ec1dd24e151ee01d8088a8f311ec1ad528381324a0aa3bc117021a02220a7c08901164ab413c814ea85305fca14817aa8eb004c04d547387d20b22a38c54d28df014c263546d89ea1472a35c13f094608c2a34c1cb0151519e0e59270a8cb050c1c280f6a8c71d043be546189c239eaa2fc2850ccd517603686970b1647baa2dc7a90bc6470aa2cc5c302f9515e016926104fe0f0a2cbc5270b2e4ae2a2ac7ab0f5a1462a29c3ed0b460562a28c45d0fc9513e1a2944d83a602b2a25c32105a9512627d805b19cd511e23092bca88b088c21c84aea88701848d654418f461f92a1fc05b09aa1674044543d888e493aa1dc57f0f0150e60828585286f03340965435a86a334c6678673199950d6a1a868d0d0234c2a1acd390cee34d2244d1f5091150ce3d48406a8631fbc37e469b8d362154484542f88e6200aa16c6bf0db550ae45888cea7a74f4c97e542988d623aaa13c1d5045d22b68a989151159509602e84a4a8471dfc8fa8486a71b00bc9c654218b86507e0ca92fc8273053409c83c2a64f4c9c42f41cf831e073c97e541d8ee21ada2bec4c70afa15d4069541b83aa02a2a0cc5130db5505e39a86d0a82b0c74056541384660032a08c12901a5503e119824aa81b4d9494b540b83aa17caa04d1751181501e0df80a2a53312dc94c54058b8607b2a01c6cb231550060c191b8a7634ec428c48b38d7e1bea03bc8b300ed4ffe025803324994f963b193e4a6d31b2c9b453fd81720f0a9fdd3c106c6043496553f9916e229c12553f788121edc28c52e7828a4b9a9fac7af25794fce42f918892a713944a953f183c202a29f7c01b01f94fb62e086cf0a314fae46e8962a7d3140c04753e790ea4e5a9f2c26723994f1609593c4a7c749bc237929ca7c3078c93753df8646028a4b6c05b09ae25b426a53dd80b612dc27c91b4a7b70f343bf53d9864a45e29ebc86d111a058a9cac0b3006e4e5443b917102c54f56059927ea7a711ac0bf53d183ba49ba9e7c905120d4f361929190a79725144395399805e012c9c6885f22ea4e62956d2ad011115f62be856d098d4f260d99210a78f4e8405153c580964e9a697c54d1a5d4f0602a92f717fa4f029e1c3c32783050c96553bf8232159a972c2ad25c9053e0a7813b07854bde05492f723594ef61ef8396a77711a420453b986860d141e152ff80aa4bfa19ec33906794ede0f081e307854bde23792f6a76b00fc02a917aa76714bc95c531b817605fa4a9c95300a2153498d53b182fe1edc204425984b200b2975c3a903d149fe0db81629223051c93f490d80ba017c1e147b583b64baa29cc5250aa214e4486891088db11b43da8408a75f050c02b53ad803a09b29d5d16d01454b0e27592c2a75312dc8ca53a7837e17f49d2d397274708249d0d27710e14e7e42f9175272d4e5629b9394a73b01941e1539b82a62ae29ccc1b3013d4e5e0df809ea72b049c06945558aaa14ca9c9c6bf2317025c8c5423f847e18b29c8c12b271f012c038538d824a01c29c5c27906914e2618f80a0a70f00ec04d48539176) (q (ReplayFast.packedGroup 6 0x58861db81e8854b0ad415283c2ac3f0d048d6561d832e05fab0dc54d2c15586608683c2a903044ca405617836e5782b0ac18b2529584e1a09442ac2311a41a4484782324cf22f6c5ed108d57860c39294a2ab078c1a29154a8c30d0494e50e583ba57840c04e71a1ca5184738559d824a4f54449888f1156490cace560f890617fc10652f1854e4bc2108c18b042158360c383f328964b8caf4560b836e175ab04c0bb032e45e2aeac5c32ba956ce4ba95b32885581e23284aaa90311ac0b981e8a1d3520487484e11cfd58160ca9582ac0711fc106426b80aa0184285425984d60962b00d15f09e6199aaffc1ad2baa06a29f8c05d27e157f68309323211957ee25b8509133957e602f92f6abef0ccc05655f58eea1ddc03084d8abe7149c29f41d38666074c05755f19b4e14dc6ee55ef827a4b2a0f0c05d03c2156c05c81350239561eac3944306660cbc4ba84b700aa025401e9575259649840a193c12b9e1dd426c5587a8860ccc4ba958d00aa0afc15d95870106135c26a872d0232459aac3c2bb057e510c199832f12ea12dcac68055012a49844b695cf09b21dd43259586a9bf149ca6f55ed835e176aaf5c051260957a60db8164abcf0ddc1b9817eabcb02a40ec92f6abc707740544d598fc215346ac55e1803602a2aefc2b5010d577630a851aabb702ec0cb8045071a03fa9b1c5c726c557660ea80acabaf017c8d655d581760602ae9c7632399574638f872f0c8d4cfe92c933eab9f1ddc08c83c2ab9b1f44a19541d8eea50726b4c64f0e021f846b4558780aa02545fe8083293155d609992caaabf04340aa534180aa4d022afc1150abd4c3e0c7930ea94300d4a50542386b2508a9d5c325275550e61e59438a58700cc9615395830a4e528bfc50122fd07ae1e681eaa91f206caaf50e589d64392a30c4dd28c134e6a478d38a8cb00f4a32516f876645baa22c3db288950ee3a1943aaab71194ac355598ada55d2496c671125953d601e94f4aa830f34aad54ef88b65502a29c74529dd47ae08894528aab16fc2aa49558cee255221cc43923d552be21d95588d9b20eca57423f8d9a08faa4dc3df293550f63af943c8b2f04442cb46378d8e18da8ebc77723ad484e3aa9212ab972ecc5ba881f17694c1626f9304ab93016c27a917aab8f13cc28f55c5821a07b2ae1c6110a41570627a851eaa0f118c1a7455f822215742af9506ab7f101c37d51b5896e46d2902d2050ded4fb604c93ecab7b18943529158ab7721dc8b88166ab73001c44f887901a556de2fe854d0bad49ee01e927aa2f700fc8bd52e7807a015497355b5a4e24a74ad9c46f069156c60a58504ab5f049c10455ad8c2e148a69ec3231a79496e01d805b09ea50fc92d55ab914e22daad4c6311631569e06e802cab4b012c9cb528589724a129cfc04b273e4b0aad1c4f10a3d568629b8ac4a7ab06149ea559fa9d2217aacec06f2b37002412555998df21bf423986c92b2f179c20341cf8b86073a996c17726595656148804b0062564e039959190be45d49c4558f84360222ac6c055250d4f3611993cca74b06fc9d2558b8a02147aac4c5990acd561e10c94caab0b10cc16e846911d507aeaad81eb27b54c6698c809aab0702ec0bc5309896e019498455818de61462abfc7472afb1e943e2557b8e9e0e02abcc097012655de9608edaaaeb173c49553bd8eca03bc9de492d84ea1b8449655738a2a47f410c85f2aae31d04346956f87ae1dfaab6c3d70d261e12a9dc45b2a754fae08293eaaad7145c04c809524820d2aab4c6170a41559e083812caacb237c8e5556391be2322a11c3cf0d261d144149422aac311a41a3555f8e7e1a4c3bf555d8e960e02aadc74506fd55661ed95578ebe4732aaac83d07ce460aaa9c0e903454e763a2939caaa31d4c3cb554f88e22002aa6c7a30fcd552e2258469081d552622287d8aa8f11a437d42d5a33e0b523e3c7c7122e25629d5d3ab261555162389432aa87276c3498a02aa831e9c3f3553f837e3faaa9ec3dd0ec609841cc553b8f4e17443f34ce789e6339aa9ac7592a6954e623284aeaa6f0f841cb553587c21e72a99c3e10eb24732a98c233048d27a64f48a02a3d71d9407a91ea9ed722bc14c4f35aa623cd40db8f6aaa63070c0d9903aaa5f024c77b49a5896e12e4a644565934e269401644cd823613342b2552d905e460aa3bc3e7106e491a0a7c46f0112022ca3b814f028609e41e15223a31e014c9119304aa5713fca72552999c646cc0475527a362338c0435525887a12c2a91c0a328120d7aa90c2332309013e13185f4809b0134027551f80c200b2a8ec23305ad546e0ca91b8aa334c54191940906b9545e021809aa603193c1909300aa2b184428e551387be0e4aa88c05b0115543e1f982d6aa1b014c982550b8a2200b2a84c33728854c3e05d930f0b8a541e9bd853f01f154163f08b80aa07007432584d68dcf24244a286e6a6034c04a7055018dd2251e45e8946a9ff13d4a7ec05b09ad53ee3128664a55301d495480d0a30f0144273918726664c12a7cc89311760b5a9e3c1b3278e0832a7bc3dd072553d605c813301f953ce31f86390e754bee05491ad035e0c7497d54f1842e25d2a77c3cd070523761b7845911b953b621f87d8a9d706fc99354e980a645d4480936d01414ab602a92ad24e14f9ea38805327ce) (ReplayFast.packedGroup 6 0x4c8a6c0c54d2b6e4cdc9ba40d1806a062c1bd80d099c304442b3491b83120fcc47dc23329f24c1a0e9c1d311f60ac401e8d8119c20bfcb128d9b1235338647d82ff11f64ed4280934082c717f40b148fb91f63604ac691389237074c02a92cb2aea050c97b48fb83a600f46c0805521124a74938917f065e0ccc25a836311f637046df8db891f7074cac3958d065e19ac199803d1b02015404a88fb1be64fea47dce011b9e4984318864f1535058e2a681b72c16061c48c891b111a236cb59816283a723ec17f81d31e3523eeac68d8111f641f40e9cce11d82015467081d31b023b1497f929d065e36646cd917299c323ec6c08ce11d5f0bfc83a4ce1a0ca4a74197958b24e2360402a958d1d8a4bfc15895c922f60434335955f07da49c40d78ea11d7a3b9477e8f150c9e4e54757947d1e1e159c2a68ce09d8b23ec6c08ec4a0cb23ec6c0934105fe41929a0cd811de13b0601d8055270e4a7493883630426021a6d5cdab1b520f0a47dcec10076015447d84db01160d8c94e48fb9d8200ec1768d8100aa42249c3929d2b160d8c1818183063a4a6c04384ff023e00e47da82af11f612fc951c631226542266c0910c91f723f447d88bb10fa4c8c06c837b21113c6eac68d811e353b066c08f069b0b1cd42b14d819b0a360418383011d8136066c28d81060e49c4290821b25fe3b0a6c2cd81253a36141b195ee9b0b0c1cac68f092dae147c27a84db1b0213fcac59379060e5b226aec7290c8d355e95188b69aab1f846ae4ce199c235543498d569b07223448c85d89b030c1cb6c96d7253a49c4ac5831d06664d0414582b105764f046c18d811b0a08cc99180390c624fe29e0c03d060e4fc40ec83052da14d06b6c830700aa4b2caba81431b1a363c97b4d8580aa36546cb92f69b034a741998d811afe4f026c1d29d06664d046c28d8327815b66b6c84db0a3e5b5ab6dc87d11515b66183958d2dae49c4ac5851f035e13d427f83012db251f475b8e9f1dee4e5475456d99e123b0cb64ce9f1dee3b7c7818f050c625b22b6bc3071dd55b2601b85370a9a5b2425f56d5aa26023ab69cedd030e3aeab68d64503d206a41d696cf821a4dc2b4dc1cb2d35481e3919206a7871f845ce4db9aaea4f0a6dbcdb71b720f0ab24d6491ef95b3608681e8832706040bd819308115b2e39a8666ad9323dc4809374ad8f17942b156c5830210c40bd51d38e4e474ab61c7210da15b063b0853f0e6a191ab5fc47f0c020832b5ed40502fd5aee29b8fb4855f14dc88f42a3855e0a8c1e156b991b622dab5bc05b09ea1352b5ac3bd07560552b59c00726d501ae123800700d60342b58c05b09ea49eab57c00702c15ab6a68850aad57059c00582d6aa1f08cca874d538a9a17ec3f08d52ad5311841b556a78e5614fa9d7c03d01164ebc04756a587da16cc0aa56a188ce1bea198c3312d4159c61bb9670a2f713fc8bd46bb8eea1dc435d56a38a0659faa88c4f52a215a8619a83c2ad3f183c82156298976189c28c5293808a58a400e805d2525126e24d836aa56b13f4a72517786e245da196c32d25695a763ef92bf102620645cc55abab56503aad8c0872b62022ab1bc71d0e4e1dccb1b569b8326089ab4cc6d10a315a5e2e48518ad2b171c2048178ad03147c29086170a15509eaec83330c1a0754b2c941b00be509aa6ac3d729a9509e09c933f0946509a877d68109d613848764e779cee13a426f90ec9cef447426e90f49ce743bc73b84e909be39ca73bd0ef1d0a137473b50ef89da13ac27090ee9a8f351c4078d44ad27196c98f94850dee48142b18731080d005600e801501115a4639887d4a49b012c926568f8ee61bf29e5d3cb25e556b627e95ac812304f4048568d8ee21dcc425568b8c36148ab44c5010a455a1e43788db28e15a1627d9510ad071af435d86250c915a0674184dd1ce959fe3c986bcacfb57d403084b7012a00f4930814eac130e34b04414f80aa4a740a79270acf717f4b0d56798a2614cc94b42d587e60b524b6c4f912d944162819104acef11a416e8348ac8b02e4b224911808a2442b3ac4bb047200b2b39c5ff0906083ab38c37101f959be305855b291959b6142866aacd725cc3f25497a92e180a8bbc3db0785441601f91769cf7441427484ed1cf559a603084d72ccf510c14295b2acc359849465665a35e2872b31c0bd0a7d512e1f9944aacc3003ca34565f8152006c07b83db044d59761c380faacb7431485a864f219159663bb87730be9595e11b82e6869b20cc1a655dfa3ae13620a4c03f0292577ab2ac4630959585e3b885baa523061c092837b252157a623e90369117061caf4888b2c2d49fe446927eac73461493a9638a53f06dc94f93d4aca7195c37b5651916a227a2aac467100114ee29d8554ac9f1edc206564d8cc61362b25c1872bd30fccaf456498a6e40e2b23c189260d591605d81e88aab02f42aa56438f261adab1ed63d0a1959061bd8246ac7f0fcc0c38c48ac7b156426c563b84da009c07f563986420d7a3c7c78f0d6d4c6e0ca931aa6bf188c9af8654ac6f1f6c42246ff8ee61dd41a086cb0dfd58d623d81872bc21604103563387720ef41a4563188ca10f4255562f86422cd2b16c7350c8158ae21081eaac530dc41ba826cac4f096c1ee8443072558961b883750e4a1cdc320826cac4700f409980b901f1)))) (q (q (ReplayFast.packedGroup 6 0x2eb2a9cd533169a54e48394c598cde1acc35686a716422e8c5d483c9048a09cc62c574f81d22b32ba6cb4d2a7309147e3c4b517451e0ea8d804105da0c0c6608b5f1376026c17f91bd01262eb4290851f0c1e18243c18b731f8e438c40b8829176a2ec4b6887b123621ff4379836a8f070d941b49445299612bc59b8b21169a2b341e283e704e204145d887690e8a1a4c46e89632dee1e0c407857b176a178c5c94fc788262d340749533159a2ec40fc88291f8d5266a8d804105da10446608b5f1376026c17f91bd012654e45b98413169a0384a4c81e903ca5d3402f80a706d60f749a6871d23995d3617682ff012600b48d6827f0482148431585e10a3152661b883ad077a0f0408b91cd0e425262a9cc36f05da0bfc1a8841101260d941b48b37164209c422b8327022e5d348d6927903cd0c9e5d681e903ca148404e860f0bce1794a9c955b176a2e4c1e28acd0ed61b8c193574d937610441d683b5077a0f0408b84af29322dcc39084132e9747345a657499982102405d85c727615d1e1db83a9058557be8de904aa83f0c7caf79388a6031c0c98053f78b86507c98d81df06120bcc9fb57458df61bdc1428668ae87531cb664bf197de2f243498bf0ae8306fcad740d381660624069573f89ba51c2b9ec345015d14ae295852902fd4b8e0b292e305a155fe1a187b4a43f24cc4a54853a92a1c3a05ac823082e121c90f957e809b1db41398299053e235401893230466013405a8852a9231e943e29491246d5cee39787310ad20ef4336573987ba555ab9bc68528c53f1e80b83f31f8d46a637a91a8a69b0dc41ee83c2a69311c49a6448f8d464d22245c48f073a122a90ac745242a4f6ab76c48723ea4f6a92fd25f22051a7634e89089c97392c9fdc2911cdb0a5c8394e4b9cda0a4c7254d238fbe348a4b6c41b27f50dd61ba896cadd313f4b3f567d89ea59f2b18c2152c6158061429600847318e411c459d8b3a5bb29e9c0bb27a556363a896e8a91f00f4ac653b387ae523a68fc1191a3d045608a93b2a763025c9d852a9805e4aa2b9ac7b10a315cce304852080f321bc14b8078a98b1394a625575aaea5482b98c4e3244534b62a684e31a595cbe0929714ae5b072c4ba41018df61bdc18e864d02015cae055944f267d5ca630790daae4f185ca715725861a4432b6fc031052201ca11cc2390cc25b7aa12d287015650928c2c70323095c8e37b92052599567e8c484e12b3d5c8624190e2ae3f46bc99a571d89fe5772a6fc4e129d149b604a961f0d960d0400e801f0a3202b4996926ca6ef0a5c993495d92ba21c296ac4ed25a9353e241870716dd353612893769a3f1794a6f4d1d8a025a2a68dcd1b1a3a347c4118d4e9a3b202440b8d1c9a37352c68d880d1a995c6e29b8f9ca4b30dc41ee9258ab1f49c402a958e91a3070c46856eb85ba112ab71c3c92dd535c6009801b0115349e29b8e9e9a47349c6918d712dc5349e40788171012349ab8cc73522a135c64148813103e35c2b8bc3b50e72158a987c03d261d316e18f8c5b271156be2fe95aeae2b06fc926571389ca0144a629333a6664b42b88c0a9015a003c14191a32cbe4cfaadbc6f1050a4bfa99bd36b266e56dab87c191270d5c36aff9458ae17170c04b94d0ae13231c1af5707883607aab82c199259d5846af181dd21ca017cb0880acae070b74056570183ba17cab7fc60b24515bf62f08520adf7015405756f991ce109299cc2810c5219a2468c54d267251ba44bc381031a225c46856f78d264f6ab7ac5b327015bce2d08111099605649d9866900fa0204140802cade30f9c3aa96ef90821e6ab15c81f2c555bb611283e502220552b75c37f28560a72b74c3cb019a0e0ab53c71d2d4d5b9e39c87250a7d5b966498c8f102231ea087c10d021e02a2b71c80716e55b86b4e8b9cadbf1b0431656dd877a0eac0ab5331822605ac0719330a9330904a4c83c2adb346b423780a8ada3177c28c56ab83364e1a297c52f022a030245ecb1d16220d5c5854895912a22f4b5556c988ce5ace23087ba864f041c193561d80c2135ab05c37306ee072c0c78178abdf45b499155938522564aae4c7250e720dc41bb80f701fe050429f55938096564aa8fc47d16210dd604a837506ee12dca8f558d827a59c296fc14b0a064b7a035c00900d5561e3e88310a30b4614abac32124eb49d41ae5409824a2aea62dd40906b52f8e0b781a883ef11ec4cd41f383ee07ec0f98c5a83ef2f8c0fb8bbcaa3b2cec5a8841b16e54c76049803b263954060ac80f6a80b0ec41da837306ee05e4a0295e6a8fb0cdc35f86f8a63b0dd41bb84b7263943962e190e4a47f104c91f88f498bb317420d8c48a82f16c40ac53fb8e9655f29fcc1a123714f0607c83df01fd4ed644e8208a6eb158c9abc731282d4d0608c8562a5ff189c33352f78ec61cea8c3c0bb03511b9e32795eb0e021f843734f1b84663c6a6c1c1b71b064f52431c00d10c545ee2a694c50fc24226483891d0ba941f67759065860e443278dc0b307e6214445b951c8d371384318864f052a1a6caf54f158b8607740bd4ec583ba575216cc03105b13b0605d961c85b30a548c3400b80160b6249fc3d705311ba63af839a85a71ba449e893f116a236c9ab82d28d3b215434e4d858c9609046c284d89b03138c6c04dc1810e0eacaaf4d9baa02) (ReplayFast.packedGroup 6 0x330a23ac67d19d90c9e0df81b31ff10aae155832719d619cc67743278d1a1a046b042ab8d2619e43428ce8855352543bf428d8c62402a026d51b05da0c0c18380c30126013466e82ab051a0aa215dc6a924310aa63ec835105520aec3ed8327136e515215dc7530ebe2d2a154c7d9100a0f1c15487db0eb61d4c5ae8ba111ea104c477957a85530aa420990de8553265ca2a41038dbe040a146c2ab08ee0c0c02083070fb22014176951b19ba026c17f83510186024c146836b057611d41548b0f2dee25644659453048a2d5c3ad87db0e5e192223ac0c319ba0aec1e9847708ea113c22a8b3916c21d7c3d487da88eb1f644028475161a264c34986430fb61c8c39e87210efe257c4a6870f0dba1b4429085190c1e1722321c99328a911d63bc87d9100a03a43af87db0e5e1e843d687ab0f521464425851f096e007c4df898d0c2a021c32486932d5a1adc08184578dba457a15dc7d9100a2d6c4d982a916921d7ca2a87da85530f4c154428d85560f4c18183070fb22014176951b19ba0bfc1a880c32e720a345ad82a916910a3617f83032e720aac1e983070fb22014176951b19ba0d44061828d0cde1a143218b57168a0aa63a2923e851b0bfc181973906c60aac1e983070fb22014176951b19ba0d4406182a9057620c43d485230fb61aac39e877f12c6479c22b88f5164a0a345a34457964e0a345ac42bb87a60aec22b921508262d843718b2688af2c943718b4e85771c3c4a5894912b648bc3bf93db0e262c94a288b4e85530bfc1819739055611dc18387d90ef258dc1e9880506a2190c22b884b05521c3c4a5895b0efe4f6c3a08b4485530c0c18387d90c1e546c17680930dba0aa425b94550fb61c8c39085c92d310aa618183070fb2185430782ff2e720d8c155847705da546c66e91bd0a3e142c0e981e708ea0aa4b3294f485530aec1548bfd23a649ca22bc7830fb10aae18183070fb2201417f835105560d8c1b4973916522dbc59d845716e21c349ed895f129a1c3c371878316e91c3633786850c862daa155c303060e1f64176951b19ba0bfc38682ab078a0f5c1e49557169620f459d470d8fb220141a88b11163a2c3c4198365107a2c8c5858b1f08b61e9c37181030cde1a143218b1885570c0c02083070fb22014176951b19ba026c17f8351237a024c1558b6f16a20dac22b8b710d261c344ab922f0e2a1e0e41885208e2b2dbc4cd880516ea212c22d87a70c1e185408186df16da18a4a7784d116ce174c57b81e708de029cb22802c89a3475c01684d10236159a386c6932dee1dfc59d874301ea2d9222bc7d9064f20ec29042ab86060c1c3ec883f0a41040e3f2870f129a25ea026c0410136546c176830306a246f43868bb1009a2eb41558103100a203c4148827176a2dcc5cd846d08ce0d941b48b5f095e5114a658b3716420dbc22b83ad169a2b3413883270e8a2c1ca2e878316fe13f430f42ab87a60f5c5b983691641040e0268bad2b8e19bc3868bb10ed2010404d951b05da0c0c1a891bd0e2a255c4af894d0e1e1b741558b7306ca0da459b8b2110a60a34371827116be2ea45da836f08ae119c46a8103064e2c1c3c1810910065cec5c942ab86a201343378bad0082026c3868bb10e2a257c4a6870f12c6479c45889570ed20bb418182ab17521b8436f8b37176a0d8c2368b2116be09cc1b788f5089e235414f8b4d091a0484ba742ab86a201343378bad0082026c3868bb10e2a257c4a6870f0dba258c8f395c72a360bb418182ff05562cdc1b1915f10a61c845af88f5089e2d34243848d01d2473456683a903f2451a155c4770dba2eb41a8831d0dc60dac5da82ab057a11b43368b5f0e4223d4ba5404d8e1a2ec4020809b060e0bfc1a880930a3e2eb40268b2106c60da459b8b7307a620a473c86851f8d39e65d689bb051a2ea413e871512be253438786dd0dc619ac33392ff176a13d439785191ada14842ef88028e2b1dfc9ed8743169a03d45c5428d84ea1b8438a404d8a3e2eb43868bb10082026ca8d82ed06060c1c17f8351237a024c1eb869320e60a345d48273009a0d9459b86e10e2a20144078827176a2e6c23394452e991c56387894b1266256c32a87150efd0136181804105da546c28f828b10a62d7c04991bd05fe0c1c04d870d17620a345d48bad0d260f5c1a88b7306d620a418e8e79215a2134307804d202a429c7e79087036e451ea4c8b06809b3fc4227836f07e6121c47888ed115e0132856d0e31ffe0fcc8564e79975a2ec45b9882908e20cd45da88450dbe451a429ccc108d25aa2146c28d0c520f5c145876913760d445d6869320e639e442983bd07560edc14382851982039c0168b3706d646b45af8acd01c2115c25781e506de2d344028b0727d65bda429c8530cd139e64dd84cf096a00b45d180e1048a2d32429c69320e626ec3908625174609145a680e1239a00b41ed84cf16e620a44294629850218a4120428d86a209bc1388b3706ca2eb45b98693105241cc146885309ea3a52429c69323b219ac5d186dd10a655c262cc24520e51c36386851e8e9f130c73c470d85fe0c0ca998b4d06a2030c38686ad18b21d3c5d1470d85fe0c0c18383512a722c841b18bad166e5d445d486e1096a2e8c338892d125e2524386575187d609f416484f509fe48643908bfeaa7354e425a8ba30d12)) (q (ReplayFast.packedGroup 6 0x1a343478a9514f629b42b6892b1511299e501868d13b50cb61ef91cd0e3a299c1969176924f201c8714675924e19d4347868b19e1249e493867f0d0633b2493cce90d2e358a343c687124e2de46b086911ac52de633f867b1ac9249e69a8d310cf234ca343c92716f21a1c3458d66865b0da4a89846707be473439095332ba619bc02b86690cce12dc69d832d099e18a479a4a6787be473438e951301d2037407694af2a66574c027837114ce03bc3ee805698e73134629881118ad2ad6b5e817894d3136428447dd85021f72533c3b70a1e14440bf8ab522ce2ff436d91b914ce437c960898494cf12dc3378225028214842858d5114ce249c5344ab580ae0a14288802b05ce1b6c23a4a338d1a1a145114a27944e2ab43448a9e88eb46e418c4057855645746b284751ac5013e230804f2a260f7c8e6871f288e03a407694af2ba6015c2558219251a4bf428986db063523ae1ef8371096e018c79a47dd850e3cd202bc461009e0f7c8e6871f08120bbc1768f06809f11848f883df06e2013ca6584ab1f9e31cc996904f11d611b4204872723a61f7400f80571f8e46dc305884323d617ba50dc93f0e7e286a517c2ff1e091b963a386e526bd28b633b868f1a6d286650c8a2d0cfa1a546984a2d9432333433d8ce8943319c43448687199d1f7691f91f107be1184827840923a6013c2558fcf18e633040b9871f072e03b4984826f06e21c9c15187b70e5e11b447587dd1e6a0a2437d900b07be12ac1cb837129964ef437d86650602494c50c4a1ba3da1df250cc84306e20a8c1a883df04ce579435e81ed0b62172c2f2815900d2421c50c8ab5155a28cc371913894331cfc50d8a2f143229e4540927f145928be39f856f24e5286e5478a2f14362a1c93fc3d708b949ce8f7898ca4a712ac15194cb0d4e1e4c9d78158a47f0f7c230804f238f0d94255508794fe2a345148ab30e86421a8cac9f513ba27c45048a050e92421e2b791ee9f9f493c38f82e9081131ce63983df08c21f748f8904f0812330438f8fcf072d413e1ef8461009e0ba42554c7387be118402784ab22ee0bfc6c7404f844a086482780ed01ba0504639846123e25964027930922ed31ce82780ed07be1184639917723a6511c9468d8e98e731cc10c904f02820374076821f07be11843ee91f126123f3c8438cc0a2db3bdc76f8c771e05421e17982dd210e3a6477b8edf1e063aa40e1854d15f93f3e1df839106e24bf428787b90b8a3cd4ba4873b04ce0a1c11f404f839e013c9869446809f073c0274c778a9a268a639d04f043e086423087771f9e45da612cc2518ee31cc2e98c8098ef17442e78c76984b307460d85cd1849456e02f80a8a293017c19780aea28f1ebca2350a78ada435a843c05f015d413e1ef83970e3e118420482f5202b0bcc783500b8cde1992495c4cb2571180e4ab896123922494495860315fd3fe61eb890e9f9f47c407680dd261215a4398852d25fa511a7e3c4610fba08640f694810956017c0e9802d008a05423eec235046e1f727e1c2592ba53cd607695a681df09ec0774f2da8be1362757c2950c6201d497c84be9cf3052c9f44e6d827a4c3a6f6c14b00b613e4a3d4cdd836645249da46f38a2617dc92986f308e2183c3fe4cc38d9214625d4c1bf274e56e4ad74b9389ba4f9a5acc03312a52d3e2769196923317f448c4b4b8d7e02ac19b947d290602b437d91690db5040602981008fd31e5c8d387530db5162e0df93de899b096cb9c42538af6559a072caeb01ca2b944288ae881df09dc01640e595d62ba41298ad327665bdcab6869315da2b5c2b5877f0ebe1d0c56f80e529362d3a072c56b0a8226144c180ef01ca2ae412c858b0af62b742668ae084a72bac4c289830fd22b5c9ce93db0ad619bc348867915ba2b9c13e91d90c4a132c2678ae1298215ec3b08ab90c8e0fa4042825301be471a3f4d53d0ec609843f48b4b0efe1e143a1856b15be03bc5a7cab90af657cc5704b4b8cf22b9c592c6250c8d21463a086850efd1fa6337877f0f0a1d043a18ae515be1ac40778add0b162ae23e3c961124a181222ec6e3101e11743bf89730fd11f06634858319091efe3d887fa8ca702548ca465192ea02a402e856689933cd47e1953f1e590b5e22087d8849b1d143e393da849300c40374005849a0014124420b836a41647368e50836b06d486282911d1506d614982951cc506c630a94e2816f46bc976404d860e546c7f98041060e0bb404d8183009a2c948de904721460fcc5a78eaf04662d646f68df31bde37c489686531ee2074c9f88e8d0062014410581af036206d4056915b063a0ccc197913905a2147c93c83c3116e136c89d83c511b6214426487c10f7e02dc328420b8466194c7b883f303a63a3411992790a4244ec2fc860908fe447c095820b2ca20b5a329c3f30ca51c6e8b682d08ca706cc5a546518ca2194c38d4b59a1462d640d781b321ee25d47b84b599d5e08cc1f98b4a969f2c9418382ed237a411c17f90a320ea592c44988bb2a1d2d2ea7c8164968f5ae4a624b25860e25ee18190de923306dc271961b266e2464003927e929312dc28548ef8d123162429c7350e5e1722146c28d209d1eae30085ff22351e0e8e185208e2b210430f462b8056090439a872f0c565a5a386c7350e4214fa354c10d0bce07a2321c67d0ce2) (q (ReplayFast.packedGroup 6 0x25454a81450b420f7c1b88c8b1e6a3f0c1288235094a50742844259952a020429c81410d0616842d882a30ef2090c06e81a3199e33bc544832d06a2013c9de837105d225f45fe8ab509fa435412c89df1e6a08d469a8c250bea3aac7648d9307e612946398f1284b333c435b898304b12ad60408a95277a0d441968a890346090c151804f19de333c29c814105d225f455a8b7a97fb026411b8f34956b118c04080dd01da068c6678a89065a0f7c55a8463077e260ca2b4b7ba77a0d441968a890346090c151804f0d0633bc66780810a72050454a82e912fa16842d8877913be3cd411a8d35184a17d478642e986ce0acc17480af1ac12a560408539028a050406e81a3199e33bc5448683065a013c5fe82b305d23aec54a806103ca2dec76e4bfd85461de412181a315120cb41a893bd18c12786a0e8df88a730f7c9f2853892fb27744f8897d0e8633c4a6a827313f914e6151808103462a24341832d277a54bc3bc824301ba03b41a883df06d20d9412a853912fa00b403e815913c212548bb49e181ba03b498487dd0d6e142a4bec9e113ba2ff44f842a381020e4434183df06e20a8c42b87712a6a1acc3cd86a7095212940ac823500fa0a261b2828890af068c5448aea8a7350746f042a38102068c5448683277a0f7c2da8c6d05461d349f28c848547068c54486830b6a16c463e85a118ea0a8c69a8c970b9a4ef463680c30a721194a668c208a732a2402781a30d0616d462982a31a6a325c2d88c7d0b4231d42e693bd18da050406194cb100a53bc42b897685472a2402781a30d0616d46298a0514064ef463685a118ea16c463e814101ba030c1db823529963cd4402805f03ca308408495590b9e244c4be94ef192e20cc64a87490a7102060d18ccf15120cb49de83df06e2544c1cb871d0eb202040a88157092a15ac1518d3893bf27bc50189db17fa277a040ccef07be0e5c39180c10eb21c7434181a32402544c544832d06a2013c9de837100d20214040807d05d2358c24a814b22e60d9412a826f238a24ac8ca802d13de280c4f9856f2a5d358e0e9815503ca140c6b0cedd16f63aea0d1ccef043e03a46b081a299df33bc66780e91ac30bfca894b7987be2de2677c0970d06013c1ef837119de0374074958302fe556c10c846503ca143c2e185c50b8e074c8ab8ccd02b216d464585210a123584252914f00be1f747e196429ac31c743b991cd10860c043ed4c8b86e257d40308c8b09b133be67781ad07be33bc0aa868302a202142b593bd072e1d64a898a89065a34e6121835118c30d946304cef87be0e5c3ac871f0e4648045448683009e089424a8219043e12a4a2c840722ae33a66128c2b22612a265448225030614846678eea9513060c5449577199f0bfc647d1b92a252a26341832d07be2a24a89815102aa0bfc2818f049513060c02783df06e203748dc8ccf1b1e2a248bb4c8b8fba1292341c6830126147c7754c6384e25352630cad315be2b545758bfd84e224fc1eb874329a52dee74d8ead16f63b2a55acd9722ed2a26ac182192bf20792517ca891db51a0e34187630eb21c74196837118c2148c51784952216453c35e4a2f98c228bca8980e901ba1a0c3b187590ebe1c7c38e832d009e4ef41ef837118c6125c4218bfd02b2468464586972b062ad47629425285d322e3418763277a28bca8980e92965318e1b486bd2372532c2338ccf185644da630c6830ec61d6463083690d793186517951301d246e4517832d044a1a0c3b193bd2a2603a406e871d009e0f7c63181591916118ca6591772bba09fc197828311d62ad479a90e918c227b2645c225277a013c06e80e92966333cabb91772bae2ad2631c1d303ca560c6454bfd97fa4eba517c6830eb20cb46318a2e99173184a59468387be47343418397028212a49c08c6305fe0894291832d1ddd318e15982670d792e3e5ce8b8f0ba62bfa630d6d31d591a0e341804f249e532c1ef8397239a0bfc66793bd04ce52ca619cc91192a203c64c4c2badca30ac4108809190130ae64a882718fd2b76b3c86fa8d2f437434b90448d070f7c8e6832d06e2125c34182b31bd60a8a341c32d0d061aec6f5468387be0dc424b8397275e0f7c1cb80dd249e1a0c8e680ed06e21294984815904ce59fcaee90e915b92dee1f981b318291a0e1ef91cd06e2129424b839701ba493c02786828d2f061c7f8468385fe55dcafc8ab48cf719ec6318c2b13da19f43ee8c608cf719ec5008c350fba1a0c645467b8d2a19ec4ee87dd186519fe6748b7b1a7219fc34b8cee991b198c35f8d350df530de61b8c8d186619e461a4c8d8d26524a61bcc37191e19f464641e588ca07926a8c5f5184a3c4a69bc07d199914ce29987bb0e7534d63b9846722ed34ce06e96751e6a12dc3344d318d022e92678c4630eea0a148bb4ced8cfa2e9a674cb7b1a72359c3418cf483cb2ad40f24ccf88ca1254ac19576999b0894a0b4b79843e03a40a845578df6144c2ab9296952b0f7c0ac85b123b528ce07481ac944f18bc5198a26951347dc74f46758cea50d253dc3970e460302196c32d06020bfc7834a6d844a285e0a0813d0d1f1484286432d87be574ca99832d06d2015a196c32d2a260f7cae989a90a2e473439087232a6619bc1b8868f06ce459cb5091588d1f03a49de8a672af208940a0952f142e) (ReplayFast.packedGroup 6 0xd543498f6b12f125f66408c3d18ce31f463d8c2f0e861b8cb3586932add25ce19f83df2aae0c343ec883d107e0c6423a8465065234d44b942e9982a315c1748c5318a217443f3897912b65cdcab68c4f04c2309a4b9c3df287a4f942668aeb0e8614e656a8aef11d62ba45698ae50d0a49fa19fc4751a6a02049de833f0962089410f853912d72b7c2b59381297914e6258821f044a14e4576938115c619d48914539828214e233ac81d1016325a19fc37106320eec931867502fa0cfc8dc492798fe308c2e88c988d2b30c462f869519051b465728aeb0d1a2b4a33ac17d06e20c641dd9263067e14e6a8b9512867f03a40d3417d8632119469a804f07be0cfc289817d0302087c92780e916f2055438f87212a2628cc12d82f3061a35c436884ff0b621684945896a867f0c642328d35009e4ef41ef8539043e493c0748b7902aa1c8c39087590ec6544c19f825b124e00fc33a805b09f2022a33ac67509fe16842fa896b865a4422493c92709fe140c2d085f5065a444a493c03f124d0cfe0278081065214e45bc83df01d2087c0aa95132cae493c3b193bd0eb250f42d886db14660cfc12d8b19162a12f4589433f85161af469d929b219e0cfc850831f1edd249e2db8d710116060402d85c312d519d633786690ce923ae5718ad10ba22bba42bcc7d189a3204347c77d0b9f25cca7745398652013c18c846502fa0f7cac183970ec6544cb2b9201283214e22cecc7d18f21a346174539809e0c6423281790026020404d831688eb0c6423283291a6a020402783df030611d411284b1108214e4ac1817902fa0e5c2ce81550026006c28987210ec616c437d84d50cda1ad404d86871e0914e623a8225030655dc64783df27ca4ef402780811a6a11d411284b1107e55dc049884106320eec12a825b0b9e16c469b853302a911d60c1831908ca013c23a85392b061a3cabb4783a1be411c0c38ff28a670e4406e80ed06e23cd4b3a850f0a222694299468fa80214e22e7cd3b0d7a1a5a29cc08108ea12c469a920107be0e5c3ac884288eb060c18c84651a6a013c1ef8475072e1c8c29c817928b2004c04d8eeb0a3a455c1968f028a73060ca898497aa2e28ba23ac04f1a6a0c64232849902824e040c19583277a125cab985f5134a14e423a85cf0d0651548f4468396be2e2c5d8815f0afe3fa22e7c5cf083a2d4c5ae857f103a448a2e7d0e31fb220740af8b5c8a734e045aa8b99173a17cc2e091e91736107449344978282060cac184970a2f46e47814497865a454439187310fae125c5aa8aff1736057c20e8fd8892f11d42e88bb316c22ed45c6815f083a15fc7eb447595f62c14584857f1022448a196cb8f065a2c242e68afc865b173c2e88b9486330f7c0408318865302041ef8463063312ac8bb821f0e3a0e5c8dc8d8e854702a41a3428987be544c8e68f350e420902140c46503d10966231828322ed08ee1ef80dd14f5079650185392a5d068e4038c8081030f7c12c91cd0e461c7404093bd2ba652bca9980dd01da068c6678cef15121a0c1968351009e0dc414484a9094a09bc151815900d2074c042807d03ca08ec18c96850d6e5324140919508ea3cd428b86da84770264194823b2a160b9a18cc1d31ac10a8e1ef8259239a1c741b88289094a125c38f8081295e54cc34185b10b42051442182a30632200c31087830a111886032964c863302041ef8259239a1c743908289092e0dc425282a3295e54cc34185b110861fbc2d08bfb0632051431088eb23b5188600e852114d10c6614088eb0cc90a8e1448259295e54cc34185b1108616841ef91cd0e3a0dc425284970e3e574c04081a3199e013c8a7964319e20a0432e880317f61f7428886db05ce0c62144c08104b252bca9981a3199e2a24341955b051216c42d081412996119c6158d508513556c1ef8259239a1c8c04094af2a6603b40d18ccf15121a0c196828910ae0a8c3478495298e021478c85012d0a53243108d508d1f2a240d182592a6652bc144868310ae0a8caad83df239a1c8c38e80812ba603740768ccf299645dc112813d1aa2269449591572ae61a3c07786b690af0f7c12c91cd0e3e1c7404095d32a661a0c1b884671a6a1ff4a658a6d229e45aa151cc331036201c649428984b254cc42b42599512068c12c856b05124e044be82a315d525f60d18a89277a2b7a151c2590afe0a8c54481a315c50ba66258c530afe3132151c25907be4ef454481a301020e4415186831a6e260c174428987be4ef454481a301020e4412c82a30ad6090c06e80ed0d060cb41a884a902b201a4042807d051225f441f8255005a276c4ff8a0707ae4ecc8f682a092fb020412c828907be4ef454481a307220a8c341856b0952056403e804f01ba074c0f28085065a0dc429c8f351f8608d469a84a50eee596461289e08a7327bc2bf89f685131a0c2b583df09520564042807d05124ef454481a307220a8c29c897c85130dc43b89535094a1a9c11a828892fb0f7c1c882a306e231b45018c7d1e6a15b411a8c750eee129229cc68307be12a40ac807d03462a244208a0305d3095479a42a38ad627c44d289f50ade15b450296ef13f10966121808103462a24341832d06a24ef415185390b6205142908259096e25f4159850884b30964aad80810a72050402780dd0346079434185b10a42))))) (q (q (q (ReplayFast.packedGroup 6 0x20403d83b70956089403e84ad100a08640dd8749083a1e940d1896f12d225c44ad88df113206341cb876305d20c640e28ca12ae232b218cc08107be01ec1db84ab04322c12174c45907f1071619f943b073a48dc0af8af0831b07c4061818d02be2bc457f833f160906ee1ef808100f60edc255822517360f7c040807b076e12ac10c8b0700fa05f41b784591642013c04083df00f60edc2558219043e4ef40dd958302821a0a0ddc04f01020f7c03d83b70956086410f81f1095a09bca8983970e7a1d8c24b880502f2004c00d80a901362e8c5d8868d2ae21da40dd83d712ae23540e28e9884a33f4c0bc94751da505f69de8b8b00fa0f7c040807b076e12b440284ab043e086402793bd02fa32a468a845902be10743d292371fb22394ac18971072e1cf40d1417d80fa0f7c040807b076e12b440284ab0432013c9de873f02fa094434686810d260ba420e90af052e39ac09e83970ec6350a174d3bd07be292c5248d111a261d8c3ee83968513174422f954c84a3201439f956f12b2245c5a981a3883a55f20becc9f196a11640af841d292101f61ef808100f60edc255821f277a2b7c1ef808100f60edc255821f044a068c3de817d00fa12b440281f113b62b8c575857f0efa07964b089250c0d06ee2bf87c70ef9068e0be807d010201ec02783df076e12ac10c84ad043e08949de8aed10662b8c33a896a82fb01f41ef808100f60edc25684ab043e09bc1df804f277a1d64a999477107a0e5c1218235028254d40be81a30a6609640dd89df15da2b545778ae50dca2b9a0ddd3e50d71068e1db80192ad647120bec141046a0efc14387c080fb0f7c040807b076e12ac337807d0eb254d40a0839680fb01f41ef808100f60edc255821f0da101f633783df010201ec1db84ab043e08949de8763072e04f40a0953503ca01f203fd2b90b7e17ca03ec66f2a6a19ec61b89490fb901ee040804f277a0f7c1b88d3506520c641dd847502fa08ec174897300fa19bc03d875912a254d41cb883d0b6a05149f2866f059601fc2ab862724d21b6c18b407f8d2a28645168c3480f701f40be82e912e608ec23a8081034619bc1ef82c5238201fc03d808504c209440dd82890d162814501802c851327ec4d4802c837727ac4f6802c834701f40be82e912e611d419483df03761d8c0d195d2837711d40be82e912e601f461b81bb0cde0ca469a8081009e0f7c69d864b0b06544c8e685390e4234dc3338669096e32348a582888b0711d40be82e912e601f43258d3b186e06ec337831908ca0ca469a83df0b060e5c39086670cd2132c37d85130bee16742d8884319d116760aa8157044a126401f951124be16722c1c1bb00fa19bc0be823b06320eec1948d350102013c9de83df0a7208942d88d370b05192e53389a88b070e4407683df06e214ccb3a802b0c965bcc56e45399086285c25841bba77a020423a817d05d225cc03e83df2aae48040dd83290ebe068c29c80ed0cde09448e0807b010a051434381e51a65155e33385570cd114e6194831908ea05f4174897300fa1d7c1ef9557010206ec0d1885708ca34d429c8aea834719bc1308c3723b218943338c8d23c901f61ef808100fa1d7c90085830346215e0be82e912e611d49de867595be1d0c5754583907a27820e0c6e328a1068e040807d0376068c0be82e912e611d418c84651a6a013c9de8ae311d62b6442b8ade8377089441f84b0834711d40be82e912e62baa03ed3bd009e34d418c846508ea05f4174897307be4f940dd807d0346313c60f8c8918d2321463c85d113b61a3a0d1c07d037605f4174897308ea0c642328d35009e4ef44fc81c118e6249c33a81a318f907069de847502fa0ba44b9807d13f2160c0e049f98e821d346364583a77a013c69a831908ca11d40be82e912e606ec03e858312d72b644758adf15d6215e3478aee8b0715ac633874d11d6215a0e0c07d1a6a06ec04081c10b0625aa493cc99124e31ba4b5c17d05d225cc9de81bb08ea0c641ef8155093225ac7804927924e31fc3478c9483830c641ef8159093207048914583827a210c25841c182fa0ba44b993bd08ea0c641ef8159093225aa03ec1bb07be4f940be82e912e611d418c8465077634d4040804f277a0dc43ac9533072e099412a825b13c2498c0e0953502b25a1403e8ce1184a160a03ec465077655cc2fa8533299201f439a852d29ae1ae22c1c5830f83260c299458380fa148c88441c18b6a52ca0ddc17d05d225cc23a831908ca0ca469a8081009e0894258880510822b541ef93bd089a4f942c181c1189e307c6448c691906321492889db12f206ec4ad8c310efa096c3e09747010a317a0e0c9f915d106ee3d2836f0ed209c41eb956f12ae237c91788d52a9a51040dd81c11f820c841fd49f987be4ef422693e50b0628cc62b87a313f128ce3d28aef13f31d1c9288977122e1f0a2c1cc55193230fc6378c87192232543d3874d0dc61f944bc895b28c655bc2b58583187205640428c648d1f15fc408868e93ef2bb4577880715d5278625881410f35277e2da86ad2a69276e3a18749192925f691794ee92e7087caa9433f87ae50ea174c4750632119422683291a6a013c9de83df067e1d7ca1e955704860c343ec87db100a20fc41e87a1099a25f41748973183230ec6388c6d18d630b4a9d827107ae) (ReplayFast.packedGroup 6 0x2fe61f183690955247e1ed84370955233e231843f238d22061e9848d23ea214238bc6e1125a487c387468b85ba1a2a2a8c8cf123e18ca129c3d91022041c129857b110222248e489630aa21c5c3c0490d8042004407b40af921a02ba5f4c3cb2ab92e8e08288dc972b0f6c21b84ac971f04c40274b7ba46a581a5bcc6f7050a1bea5b0d3390cd212ec0164b5f8d7e1bda5aec051025201d25aac47d2c712d363e486da969700e4a074b37ab5654824bec97d12412c9e94e82792b69292e01c8a4a96131ddcb0b4b0784f21f02115c1d504552bfe27c866129f92b9e3bb877509a52b7699995ea894312843e89350912f0eb41d481ec819f033c44b4ad587520eb410b816d03d12ad61e69214952b1d8c07f4a898f921f349424a7b8d421bda536d74725b529a6148803112d5299e1db83a90595292e318940e8bd717ac9a0493f84e20d5449f4a4981d2544a519c46503d928b635f87e89433170c0bd44fb80b613ec0464a178a5a17a42e449f9906e1ff24f6c3e304f20b0a4f5cbe92421278690881c301664f5a4efc86d111a05924edc5bf0a3126f6b6c8348933f1c0c14b95188ddb0c8c3f086ec89af5b640f4406580ca198c26b49738c9e0c846cd42d386420b4a4b7d2752a4125ae025948710d6463237ec1e908e61bf44b4c6fb0c4e19a24b0c5210a3e0cdca218b4a924f1434a67492595a62ba41ac8ada91d70db4229917d0ed12396417943291bf20fc99a488387a61d0c0fc943911064872244c82b09111e661f387988b3b0f9c420859c9133119c9664857871a0114b1d448987a6080c244943a8fbb11bc99547c188de58623b4c74b08420dfa223c44723d11b96419843b09591b8e1b8804f086e0ef41e0951323464a021fcc3ed07f11a563ac95368d1705b492443998eb20f841cc411b8236527a343c43b107a12b2341cb33009d19d61b495248c07247c467459d8eae169c3cd41fb8b0204140fd9436825f041c29280cd0aa647740974557886a4fd22a2c0f901fa0e340d444758bf6155a22fc3291b8619d423a8dc30b3a0ca439283b307620e9c39c83b506e236340268303237e1514301845f1bc636ac86f85370cf704a41bd8bd68c07180c6e146759af20c1c6b9464b88821f5a303c4e129c116766e995692e661cdc44383b30a3e13c433483291b861c941d386071b6a35f417f85210c8e0b242ce46078e6e0ecc278866909b6181c01983291b861c941d3864b05fe148432382c90b5e015c6f4464b8e6e0ecc3348d951b3236446c4864b0a4251f430a8d9d0dce367a325cd7b29d60a541808d7e8c0f0ca46ba459d8b5e015a24bc80f17f10ca66e184970a3e16746e187390e4a54ac29f873707660ec41d383b50a020ca43238d8d060e0134ae18de31b52117c70095f102aa36dc093863117d516762ce84759b1611d46e1459d8b3a562c194459d8c0e167490697172d6e192c26d851e8c0f181c6e1464b9b86483439c87250a7e523caf886750c9636f233ac1d311ee37346d0890100a64dac6ee464b807212fc318851f0a0237a22cec59d1b86192c6c483071b9d192e2ce833f00b613d426a85f12e2d0ca66e1830105620ca22cec3b51b860ec41d983a70b3a35f41838db68b3b370c2ce86079b220c1c6fd459d9b86167424b85f189fe147a2cec59d076a370c0e983b103da125c28f8dc3037e1ce41da84c10ad214042f88603860e36322f8cdc30e6e1c943208d9908be378c70086310a9a32aa2cecdc303a635ec1838da28b0720c436d455789ca45ea29cc7e11b0514ce33c89b28a2f1404a8a44979b1611d61838dd688bf0bfc6df43f98b661e6a18cc319270d0cfe6e5931d1b150cb617d8d8a865300fcb124319833e0c4a174cb4d08262d7a153cb991736201c5ce427b9a622eaa13bc4b90a8d09663dd928484a3140425a4235900e2c8a10cc7630c9107962338406838b119c41b84b283473aa474f81851d6d063623284632df503b63ba941d00ae37aa027c437009d020602b8d9680ff0efcafc407d8a6e3fa203dc81d15d5018e22d9490809f02041ef807b076e12ac1128219043e013c031825b2a25018e9de827704f603b406e814100c601f4016952f0aca26d42bf899e80fb46e428789a50be212dc8b64063aa660a9ca9a404f87be020403d83b70956087c9de8371009e555c90080ed01ba018c8dc8ed280c70edc25581410432087c11a84ad107a20cc402822503e20efc03e817d031a018c0d1851700fe17d20ddc2e7062d068e2e58ce1065906362b2802d012655cc4de89870ba23c0a0bec9b3131e0d544c6407d876e0efc141956b0aca515c4d289a1136e26344d1832d0afe180c19f404f80fa0f7c040807b076e12ac10f8219009e4ef40be87592a6651dc1cb9583028206340d181bb046a0edc1df82832ad614ca0ddc1bb083a3f640af8af315e20d5458141bb961e2d6c1aa8b2683470f7c040807b076e12ac0a08235277a0efc02790af246210742998259050e1bf45b08b5b164e1b8c864418d87be020403d83b70956013c10c821f00fa2d7c0d183df00f605f43ac83972a6608d40c68b20834709440af8b06831b0374076807b077e26ec4dc8bad005a0d5412c8b3682fb05f40c6804f16ba013c58783df010201ec1db84ab044a013c5aa808107be01ec1db84ad095607c4402857f03ca0cfa0c6c17d07be)) (q (ReplayFast.packedGroup 6 0x1d4421588bf2de219bc55084bd024629ba215c4b70ad6166c2d785b3151a29bc4e984bd07962a8490991df145204bc55443838b4e0dc4215436d9476202424285a7053a12dc51f836d0ad6166c2d785b3150e29ac4e78d710796484c8ef8a23154a04be03684c3025d0db651d84850b4e0a743a4880907f200ac00b88bf2de219bc6b88a6b02474914353826d02450a7653f880914f1048e3ef85110dee28ec0918aa1155e290c5148aa90792091436f895520de24c429b88cb0705048e3ef85110dee1dac40487a3147e2a745118aa506da0914311827302462694543852510ba24a43194123947e0f241b685350ed6005c01480fd139e0334ac6829d1f1a3e1c46487e302462352242c4851012202c5494485955e205454c442b8ee21444287801700525bd43ac92850f761184215944501f21a521fcc1071476298c4048a5e874b12e425b85e30b321582083c9bb1476359c2428cef0b4e041c51d8823097612dc55b8a79153a35c48b0874914d62a9492285af199e188c5119381147e09142a88768820f28ec4118477097612e425b92130eaa477c1fc8ab714f2288c4e78aa519d2473c3a483cf0eda09cc5438a4d0a4a041c2b8836f089e105c46a83a51192244c90e8553147e130c64f8950890b33bc51d84851ae6169c55b8a3b1046144425b94ad13da23ac8ef86f893db29cc353959891d735c4535475794e22a8c25e8a80890b28ec6b38cef1476208c25d84b9156e28c450885a719d2114453c8a870ede04243ab8a9d24261d5451183f9239e0f3c1388353139e29340fc836f082e27b424247579476208c25e8a6b248a16bc5119381079e09c451f824511d5169e25c87570b4e14fa6bdc43108d91aa6239821b0d5135e623995969ae7359c51d4d71953a12f453c4a738b5e29cc4a4476589721d942a34d679ace2abc4168a989acf208c4128a929acb0e6418486949a6b143c014817f1a6a05ea6b1c82d10562ab2677ccef147533a625c84b719d1358625d87550c9135463a987a90fa931d601580170eb631d269cc43b233934de2888a5188c65a82527ca4f1036294269ac5e70ffd16a600b802901ee16a407f4d338a4234c62d7851e9a2b1a044d74c8b945e2612513ca27191531e6ad88c78873f118c1a442a187ce144428794772d6612b214dc2a1073e0a6a64fcc9f0d5a29aa689c75d0a7d2a0e2b78a829a2300ac00b863d04d933c628886af0db533be40f89b691b30eac46c4ce98b36178c2b04ce1954e1a1454d4ccf8ce219dc5114cc38ee61ea49424769878e1da265ac807136d1a06340898c995b1d543234cab8b6a021a650c5110a1e0f9cb6484ae993f32845578aad103e297a559cc9f1365207640e8a971532206c549481d903a2abc4138ab2903b208440e8aac956f32ac40b8823156d32ae558880d155d32a640b89be99433284531881b14c1328641488231565327e4db881b13751626a1992f50d5648122b9c56b097212dc4db85890ae62604a6489a2993300ac00b801f0052159251dca3b1e15325e27f814e98e3143c63846818d0226da64ac6350db5324e13e866c991326bc36f89be98eb1d7c1364a3b9476446451d8c75206e0c1c1878c8d1912432a51dcc75227628ec4cd8c8d802e026c1839524947744ec51d8c75003e12dc18382fb061a0c3c86590e308f640c47248c8d201a405c01984e105220dec1199593048e3ce445191ad233e0c749914c81ae8e0d1a524d243258528ee51d90e3061e0c24ac584b5228a32044d54a3ba70e31d452490cb2a4a07dc649830d2b164e1c63a8a49219612ec8068c8d20a20dec51d86470ec6264a649cc7520a64e1c63a8a492a4a07dc8654c91946e106c5234c8f81d616a42a04c8dabde3e1251dc0c3052618c451d9627143d29269c38017003e013417f830722fe12d45249627228a32347df4a49803e005c8bf8411010e29248a28fbf096a323651d907e99172a7450f8693153d28ee1bd8631147532260fb90e2990f005c21e809a990b264c20989969907266c4dd842113253206318907e98ff19bc282899c98eb31d48884c7d8296140ca3d4c7b896e31e687495fa98eb148430b8611096e43ec25c84b70ac2448c63b913094fb067c04d4a7594ea272453e4a73802e007ca9349c9897212dc2c48573139253245394c73812a17046614265867a02ba12ac25504ca00b25f4d1cb2ac62fa242cc10707b215ec42c878098bb0eb491545938bee17cc2c992b88b1f4f3c2c74c5598ba104c2108c5498e300a4b624c6f80a606fc04f93a1252931b607d966301ed31ae2b1970b257131a62908eea98cf014c9824c659d6e3b6c0c58e9e98c32de48ec86f698bf18f47824799907a1e6262bc5c129e5314e29b8fa08b6f1dc42db4c51852e53aa627c3b70cd24812512d535144a03f2626c4492669312e32383010c81199e1db87f10ccd0a1e02d82870cd130fe18d8311187b1b1436d4b0787d22c1a61dc0cd17d1237e3d4844111bd0e8e1ac82990746123261cc47706b222f2619c7af0fb530c62e19700985f1a8ca7d4c2d8ec214a6294853e984f119423180ac93db041422988d4853b0f5414e942b2b19180e1b389ec86ff0dfc3019152984b208c1ac848698470464b634c1f8e4658b260ac6d925dd05b60b6846b0aad133622284cc8d1710c43454bfd84b653da5fdc21f2501) (q (ReplayFast.packedGroup 6 0x26cc06588050a2212ec25b86dd0df209f4334866f0749114639f80cb100a07144d786e10cf20e963be895f129a1c220e2c4bb096e324a08ec9bb0196040c288899b131e26cc1ab83a5023a02d40e288350df226bc2908780816b263c4d9835708a2032c4028511097612dc4db873f07a602d437c827d0cd219bc35586a50efe525435a40b587a61cfc06588052696265c20b80b5090e26ac47895bd12b626bc33c877e823b040c4cd89b306ae370c0658017003e172c3f792790a0e20d42f385e30c1626dc4c489a3023a22b41e981f5021202244ce8985191e1a4448789a0874b040c4c7899b13660d5c6e189bb019612dc1d287ef0a0e184c3059019023a407426e899c8a0f266c4d983570196040c42681c5135e1b8486443a5931e266c4d9835708a2032c0818511074a49f4283884d038a1be44d787818dc242f2283c0cb100a12e425b8619106a15844db89a30e7e0f4c24688f112b61e043bf857718fd0e9608184b72032408428385210a3e23541d28c772039141e081901a823b49e43b9801f005212dc282850713a24b9404285e70bc60472502c325210127e6355866893a312dc290884d0d6614124e5c309034d208642e88210b0a160454b48218ad6272c41089d093eb143c25c84b70ac227b695c81190be5124e0668858837714440158461092606ea1e6c3cd297e4e724edc4b9096e04642b449d98e961cfc52049d38ce658aa4e2c2792359255617a834a922b005c04d8c8717f523763b1864690a300ac00b801f0052266c2b2820513010fde3d2844f082e0fda319c9b7132e0f4c3bf844f082e55944ab45ed820e12e425b8119257215a430585ec8c47041c40289bb135e26dc4d5899b0e7e0f4c311877f122a18ca38bc25f11911c4625b88dd0a15040e4aa810306a226ec06582bf0e2e22b43c9856b100a19bc4db873f0efa257c4a6871113651ad633789b30196201425d84b70d6a19b4385c6dd0e151c5e33780cb136620141a8851f0d621acc35589ab136e26bc38b8711131e252c1b3895b13360f4c42849559376032c25b895511d631ea4aac4b70976040c90c89af13660ac44aa86790ce226dc46489aa92ab040c25b84bb24320d8c4d789b30a22263c37c86e11e2e0c1c8a1410386a226344dd89c5020623be4db89b32766257c4a6869312a9040e065880506a223bc33789b3053622b4290851f108220d4353899b137e040c4d748ad896e141c738899c853719bc4c68017003e01a404586ad0d4e26ac4d78747053609144c988ad048654ca456c437085e266c4cb83cf089e02d214dc8ad053523be00b801f096e23bc63d8505011523bea9a8993131a00ac00b801f096e26cc28f850b010e32fc3aa89ab04da23ba4e2c9c513a627644db49d5802e007c4ea49d3937627144e9856b019626341a887790e7e26cc42688450d2618544e48c7b00d247ba4e9c56b131a27644db89d30d2626ca4ecc017003e34cc63d89d59956022a4e9c0cb100a26341a8873f2ade255c91783651366263c138925123de26fc03488390a4231ea4e4c4bb096e09c4139898f22c226ba4e2c9bb01961e4c4c689b3136e4ecc4af894d0cde0d444aac0cb100a1c4249fc4bb0e7a1d1c39f8649153d24c62108417146924a61de83ab02b1244e1e7844f082e3092081c7a308aa040a475c5210a3e185428548dd8a12235630a8520919312ec656412f825e1a043498aa48d7728143498a00829f1aec0a748bf8d764ab212cc46704b121762b58a74904315fc4e44071806601c23f1c6c316991e660e98b268edf12e44ed476b8d2624fa372c4670dc91a1e1f086868ed3024c92e40ed8ee203b23abc3392bad139e27393008ea30f9466646bbab1e1472144c5a5185908ee40582888217042c11d42d7907e0b5a2f5d6b12cf916ce3a987988aa714b42f5434d88ce0d32065c7bd01951546017959c818f229c063406b800201aa292c13f2cbd130e02f9292897b1aec96c442b8ee258da1c1c03125210aee0c2929e838b12ec25b82ba825f12ec25b866f0d0219a455340cb9476032c559412391ba258a065c42b0b4e041c1f387710196048c25d84b7025e328425783b1076e119c2308d37250a0e0c5228a530cda1cf43aa841b0eae4914248412f8856041c1f380cb02461444208812f14e649142d786a70d5a4e043cd873d0e3e124423381c513f20d9437c4491956228ac5558aa3148a0f24242c24506fd04be21585a7020e048c25b848507062e043ab8a81148a5bc490991df0ad6166c2d98a2b15562a3c4ea83c9025d1216065810708560f9c0e285a7060a0bf46b084599356267425e89a087f3070c7e240cb820e0fe41f3842b0b4e12140af80cb0e4a1ccc3cd860d2385057e09189be819712742488411044600a42d38225043a0f9c3b8801f19d204741e1826f085a265c5ca8029002e03e4287817b08b228344e289e51472057c0658f7888b300a400b809b0a1e05ec22c8ea902be262222cc36f13e227644e189f508b20f2c0828c3b0ede45f2242c2230052005c11280f90136143c10e817b0bf228bc1b6442b947600ac00b801f005226cc4108564820f041c4cd43f9936e28ec40d89b284eb09d44c7436d9932088c4c2429d8bca07a2091c123137632d451d42598a22143c1dd846104b1048e3ef8a3b0056005c1fc84850b4e0a741c1836d1486) (ReplayFast.packedGroup 6 0x88413181810bce50bc086847303da46b40559161025e3b5a131c11d020e0dfc08f884d0bf2211404281030976007c25b86a901523b5c68a86650fde3acc76a8e9719ba3a8a10cc11d020642bc2008a3b0196057c10c881d155e290c5048d350832098c5274401820642bc1bf8401084726ec4c98423130912462d8884c8803040c857811d010a12ec25b84011a2a19a41db8bfb1905100608190af096e320c5fd83b71a6e43448ec8bfb08ce174a1bfc085002e007c04382a98e22147c63d412f825e1a0451042199476041c914881c823b0864208837f023a02142488103090a51dc0af88410a420a861548c7a823b02141bf84910eaa1dc408184bb0972370c39d811d2ba219041218400823b040c10c841106fe1d543b884bb0972370c39d82a1010a1244356879302390a86150810689231d5400b801f0116021c4ea86ad197d10061bf84010a3e34cc3568948880331ec04281031a22415a1bfc37f010a00ac00b826d0a221b6c081905b07930214122437f810a00ac00b826d0a221b6c10c8411020612141f3947702be2104950809b2c620dfc122c98d132609144d5437f8a221b6c28785f3003e00ac00b802920f626fc2b2829f8ba2262210cc9bb0a2208641bf851f0a0a1b6c29085f90ee2021408184bb097212dc0658835108212146e190af0792100439d873d0f0e1c4403480250cca124414f8a1f1442333c867429f8bda297451b8643053d17b63d180cb100a0f3c22a88f3184900962888017004a007c01484b716f22d8437b44018206144428780170f7610c420087088a0b1ab446443c9819620145118a3f1562297c1e4874b0f4611549194485931a26cc1ac899a86ff021400b801f096e17b4034808b13aa141433786ad13761a9c1bf898d132626ac4d783c90e9612121bfca23153a28fc55282450e8e09ccb71429f86fe1d2c1e480cb15362a44139883510820a7c2488a5b115e11544788c248bdb31ec4dd82a901950dfe122905a843326ec042802b002e09b43aa801f019608641bf851f11aa1c4465f808686ff005c00f84b718f6022c4ea85048433032c042802b002e09b400f86ad0f26022c08ec51f115902d625d8218810b144431186db06fe02141ee93e4810b02d428886231376032c30186db023a21141bf84930dc60212249c2dd08d9021604290d506ff02d44dd80cb0c06144431186db023a211423884b70976458442686b50c6602144028279020612e400f841105f20a8c9c585ed0fd6124c41b89d908960dcc8e7863506fe1d8496980690efa26dc4c98981130a1e040648ab4906f12ec25c837125ed124e2f3830f05f212e46bd8493058a362c31a44938886276410b84110196201425d84b9075a0e9c1f481e90c6a1cec0ae92d30ec201a42498997089e5242249c9c7146e298452b849314a91c2604d83148dc724c46484603816a09e4081863307c60b14337860308c602144dd80cb100a144400b801f221a1b6c67886b1136e022437189930e121044216873f849a1e944cb470988c6005c00f8089122a143c01484ab06222fec93d82dd02fe322a319c25f0c651ad63b88773108918ce28886db0c47021488645d3991226ca1bfc2790a22007c151938b29122c1a154c793115902164dd80b504f2147c2e986b50196235425b80850a1619bc35886b30552090c31142a99366147c4dd80cb11aa12dc042850b0d6626dc05a82790206021416183c51376147c06588d5096e142c35985110d621b6c49f86b5108a11c433785210c1e20143bf895f129a0aa48d788030dba1c22154c959122e02d413c8103010a0b0c1ee83a71376147c06588d5096e142c35985110d621b6c49f86b5108a11c43b9866f100a12ec25c8767239e1cec3d087eb06920b3c3e28c910196201431940858d6a12dc25c85211376032c30788d50ac202d413c851f0ba6201408180690a0202141bf82c507520f141f583dd108a276439f95d12d82200c36e877d136e1e0415487088f0319e45428a3d14ee124c4e6477d955a2a1c4e78a3f092629e239fc0b504f2040c28f850106fe0b141f585d30a4226ec06588d50c1e144436d877d0e2f1c5c39f8aac8efb12dc25c856121fe44fc63b91268e7f1c5c552867315390dfe28f80b504f2174c4dd80cb0a42040c288837f0efa1bdc41a873e8efb56d41a5473f8486147c28086b5016a09e42e989bb0a22096c12f86db0e7d0dfe28f80850a021ad429089bb0196235405a82790ba6186c08182f305e20dfc121825b04be0bd439fc73f154a297c5568a9d13a628fa39fd1330e2f33843388679153d0dfe12180cb04f2144400b8029023a54d45ff8835144a1cf437b8c65035a59dc4e189fd13ca28044fd8c5507960dfa35ac5211376032c05a82790a3e174c30d81030a220f8c231883909561bdc1a486b50a020bc416246b585e2180a2e9c4bb096e27e2283c7a708a359ac9ed427d8ba63c0a05ac511016a1bec0e28103137626fc4c789b3135e032c404925112f224cc4ad892d135604744228843136e1cfc33c877f27b60f644c9898106e21d8c1128259123d04763578716816b047423381070fe609f441a89bb016a266a13ec11d08ce041c3f889bb0a0e263a08ec9bb0196047441c883704f90e961d2832306423d321d2ca051ea509f600f802b002e00a44c789b30aca26dc2b984510e7e)))) (q (q (ReplayFast.packedGroup 6 0x1f1c3c24109823a013c10f83db0dca26fc08389a10212005c04d850f097212dc1dc84650b2626242b4827d1345087e081804f020e26843ae810902f906ee081804f020e26843ae8109087605f600b84b90052151c904853e8207013c08389a10eba04244c2811d002e026c21f84bb0972057c096873b074e040a096c3af077612aa08ec0170212026c083804f0a22143c25d802b0972007c0148351025a20cc41f84a9093e117c4d08565137e26144d9875d010a057c39d8775291249ac08e415f8a1e00a43d7817f2aed04b60be812d1476057c4d3417d86a2117c027824d0eba330c4df412d820e2684084804f097204b2097c771136d04b63ae85470a7e16a421d94af06021f62084c04f002e00a4220812d037628ec09782d7021232340be9445299612bc07e83e711be26fc4db880f136504be09789a6837704bc027883f134d05f6220850f08c21194aff413790663422097c04f020e04bc4d080eb81d604da097c25902fa013c096821f04c6096400b801f010e17e42908107107a04bc1b289a1130226cc0428c7b136e263c21c83d90cde11743a28992825f013c220812d043e098c12c84bb002e12e401481bb0956247c1d783a715120c6c63a873b0f5e06b407e812f0ad614fa0ddc3bb0762118c0dd426388820f8c33a836917f2233c1dd83b103772a240dd4259809e110408389bf10661ea499a89a0843f04b402784410972087ca8d824d08721d7429f856b04b2451c09789be84b320cc8e884b0825f26cc40a8993010a265c2e7812e849b041c4d0421f820e013c4d081378eba09da096c215043e07c402784410306041c25c89a106da26044c489b308721d7429f8277020a264c2b580c3079604b44448963025e201440a93350f5226fa097c04f14764e7441e89b68213013c41f844104460b5c64681ac804b12ec25b80250cc9041e02784bb0056005c25c801f005204dc51d824d0ee61ea423381070aca26cc09788270e761d4c4db4107809e09348b4898928b6268c0848467026e50cc2e587a90ee6041c14584bb097204bc39d875b0ea6289c7fc89b6825f013c1d3845f06a204ba126c1371476041c1458535009e144425b89bf02fa269c4d9880f136e55542d986cd13aa16bc2cd898108b226744d1806d0d421bdc4d78c890e9d05f651d815f902a26ca09bc107009e00ac00b801f005220cc41f883d136626fc2b289b70d260f5c3a1808508ba1a3c4c79585132d04766448dfe810b021414f41078a6a013c4c68107069a07144df89b3023a20fc290804f069a32246ed8dd91512443208ec04f1476203c4db91d50d661abc22c4107931a14d4288811d004a041c37b411d9a6e04741f1804f106604be21f84ac823b144425d84b706ce1be490c81078d4a1aac22c4103876212aa065c631219d02162e585cd13b6268a027c0850196013c0838805020604742b5812f131a26ec4d9899b18f60f3c3378793108a21344db860b0f0a257c4b1894d23ce244c4cb870b269504be08e804f020e021400b801f0116021c4ea8490823b04bc08e95350206032c04289bb13660a6c456412f8196098a05ac2670169040e08180cb009e041c46a90bf0206032c027810711aa148430784b70972158485a8c772185013e08e8437023a0f6c081804f026e49f40974137a48e057a027c11d07b60dc40428103097612dc25884ab07720edc12c8d37009e1d8c3ac866d0d6e0dfa097c11d020604bc0af8467172904be24c8805010a047409b817d07b60934065810327ca04bc18d898d137631ec456898f048619bc2b5879304e2286c4db412f810a04740be83db0196040c00b809b122a46f421c822307261a541cb812f0486289c410873d131e318c4db417d823a0f6c04281032caa118c255813702f9093628893e50db505f693e88050196047404284bb096e26344dd8c7b115a19bc2b587930c32210c4db89c922c2286c35b82432ba504de00b801f010e04dc027412f810a2632065c085131a26ec0658805023a021424283db0206144400b801f02fa118c48f843727ca1b6c4d5812f21be1d1c4cb841d0f4a2614b188bfb1312021c4c083d51d1a1f0c6f8828f174625c2097c01705ba33049468316823b0aa44dd80cb100a04744ec8085090a04bc337898d136e264cab78959122e0934216896d132d0936042811d136e0aa44dd8993025e19bc0658805079205f439f80cb100a124c4df87a304990f261548085090a05f423189931376040c288801f0822108c20d899709260b7434580a905462de41a542a9823a098e042898d11de26ea10cc745079904be08e8085025e289c015801704da0f24839412f823a021408185110976005c25c801f005212dc09784851376032c13182a90802021c68a87750cd219941de83b3076e2de43f787eb01562454940873b146610f43b08c71043203fc0d14401825e10040428485002e007c154808707ca098c081843d0956118c0be4401802e026c7824263802e007c25b927d18f104be08e8017025e026c0818ed7136626dc04286931319086635d89dc825f021410c8103023a12ec25b843d020e2114426812f061e0dfc1108eb31dae345433486650cce0ef405587ef03da3a5c76a81bf141628443498a14825f047410c8085087a041c42688450862060c081850f0976007c01484b7096a1904184871f06fe) (ReplayFast.packedGroup 6 0xf4c07583710ebe033c08e89b3137e322422a8107090e10440978a890e761e843f2897912b6042405a412f875e371c70195570566099c35b411d8c9a12ec33786810e2e0984323410791da48bc478895b0376115404283d3004a013c402877f0f0a1c4c3a1856b0fca1b7c0838a78819f03ac0278103019d03ae00f804f106226fc04280250c9a06ec00f804f1062201422a80eb043e1e9c4d98993191219e422840eb810a009440280eb132604744bc895b0a664f6a08ec1bb08aa0214012864d003e013c4188805136632244cb86790fca4f6c38c8957125e1954ac2827481d706ec22a8085004a193400f804f107620144c983d30976104c47a96ed11e219bc38b88cd0eb6191c1219540810b007c027883b136d009600f804f107626dc4d98025135e1dd404280eb0376007c0278831100a12ec25c89bf1326263422a93db2846257c64288b106e61ebcac2873b131e1d6c122876a81d702140758775003e013c4188511097612e40e286fb08be49940dd804f2b0a0d8c64290ae81d706ec00f804f106220140818485038a087c4df89930dba113c28340cf899a1212042c01f009e20c40dd87750ebe12ec25c83710e761ebc09787a1100a12dc0428957245e26fc0e087e508ae263a042c04f0eea1d7c25d84b906e21cec0dd83d3100a1dfc3c287430ad646bc4d04025803e013c418866f004a26ba015c7a90ea64d1200fc085019e00ac0148017003e1594081899b0136013c29089b3105a28ecb4680eb13260dc43af943d099a330c04382a1109503ae081899b009e005c04d844901d605b43a9811c81d7013c00b809b089203ac10f411d8206266c02784bb0972370c857873b08261ebc4cb40cf8206266c0278017010a026c22482ff060e05f4a998753132630cc29080eb132d0216081804f097612e40678351133605f43b88753023a28ec290845f0e762a2493287af132e03ac4c983e1239a07dc04280b5816a26aa0fbc2b3056231ea042c4b9009e05f43a9811d14761dc425d83510a42117c932882f137e040c4cd89b30e761e8422a87af132e03ac4c983e1239a090c0158029002e007c2b280850fce25fc8f38979115e26341b583cf0d12458c24682991312214413787c082fb00ac0148017003e1594081899b06a2013c4db882b147605b44c983710ebe08c20b6c103133626dc1e9882b0ae6013c9ce896323ce458c47a8989132e05b44c28203083e122a075c41321a9033e081899b0a42033c027844921aa013c0678103023a28ecb4680eb03e205f40fb8a89043e013c224899713661ebc0b68c33182a26243a989ab08a622044db421f809e265c4d9958506ae263a0fbc373132d05f6081811d14765a340278413043e05f45448371132505f602780cf08921f6c3d489b3023a013c06784490636090c20980eb03e200ac00b801f005215944df8085132653bca1e84cd016a25e44bf8981131a26ac45791e707a21a241d1415f9fa20fcc840412f88aa113c52940eb81d6047608e89a681d7033c027844901d6057c02784bb097205f41b987af025e1cea0bec52102fa040c6e18daf03ee43520bec10314765a3428780cf2bfe057c4d381ad018606a40ae804f0a2212ec01584b919861cec54487a106360c5c12182cf05ce05f452f8a4d1562113c1fd88e112ee1f9c2e585cd13b62a1a0bec103097612dc0be8a65148e116c1fd88e112ee1f9436e86df22be29720bec997089e0fec47188cd02fa264c1e3841306f905f6081804f287a13344288485203d03ae0af8103009e1de40be8a3b01d60934118ccc3109505f63bc8103046205f2075c04f019e040c42880eb287a269c4cd8805009e0f4c0fe89a1132650ec4c4874312b205b4465899708260e0406184490359057e027875302be26dc4d38a3b020608c6415899a82bf013c3af87530eba033c00b80290f9e06b407e821f02be15ac42e89a504622a5c2b68a8a846315fc541421f809e1d7c4c9415f809e1f3c0d68753136e030c02787cd0f9e201439e83cd04860c6a067c103009e005c01480cf10a208c410f815f0eba1f3c3af937b0f9a31944e189f113ca03347c0415f843e040c067885104620934027850f1986269c4c289bf02be02149358db282bf12ec25c926502be1cea10fc21f134d09362908dae843f047451d41bb8206266a0bec10314b22a5c4148a9282131d04339877e819f033c027802b002e007c0148565023a28ec3e881090a42375a084c02b0052005c00f85650212047451d8103133626141018411009e143c25d84b924ca330c3b8926b137e26dc2b98455010a12246ef8db3134205043b2817c823b040c4cd882d13650426081899b009e1f3c3a98d631475033e081804f0a1e00ac00b801f005204240ae94292bce10144cd89850aca080c08e8993078e107c0dd873d0eba033c4d041bb805600a400b801f0aca013c28784bb0972330c39d89bf24d6021486d411d805600a400b801f0aca013c28784bb09721d7c661873b137e49ac0428de682130424081804f0056005c00f8029045a102c4cb899b130a159420a8a2f0282269408389a3214e2682084d5771309041e25c8d1282070474083804f0056005c00f80291342040c0f881bb043e4ef490083db0dca260406189bf02121a1c25689b7100a20fc1ec89b30aca02142b98253134627d42ca899d0d22)) (q (ReplayFast.packedGroup 6 0x1cfa046c0d71ec2418401c87192892442c3188eeb060e42dc1498743072a0c3c86a824b221206fc23d86bf012653442e285c71baa4c7401d805b041a583c10385f90dc6444408f84f915fe0234032873b058a1e243e683e31099092e44f889d114a45d412580090e1100a618780288e87035c8194741913e2274446917524411cf617d873c8e7f53f426c84f90abe31aa39ec629007a19fa38fc62909b1035e77580d71bda1c6206bceeb270e060c18796ab2e1e0c1c38c944921aa418488591031fc63e8485b8631016614dc06b4719818e439a38bc7550f391c4e02a96d9075a043c16293168e231c746ae46afa0ae3e443578fd081af00d41bd94a12db6035a077c0ef058910e602a803d08711c2e2938546818f3bac18380c68e1340cc9cb91088d4b17fcb01443986d210e20b1c4dd02c51a4635f82e10d221eb43d986db0d4a1bda364c37706e20ed41d3950087f306fc1fc440180a61b221f8c11b0acd0ac60e5824c818f031c85b8eeb061a41842008f61056239f434a805309110ac634a96ab206610047b08053061a418418790d527120c7c119886d10de223445a88db02ca0b447f183f1072a0ac4884973f2205100618790d5237a40cc23d84011cfa0c34830829100a211ec35f84e12312219c42f88c712024db41ad4401861e0bec84691bd21aa37546e982a1253a4f8c7f18cc1068610046dc46e38bfa440a037c29127125644037886e87ff0ffc0d640c78dc642dc775830d018e4182372c30f21a9101623f8404818f0bec216908c80df031c03746e3a16e3e847758f61061a41842f68e7d23120a4443088a5006a0bec846830f0466590486a45eda8c20e8c18785ec8d935a1c9ad46bbadae42da357c45121011aa627193e68d2b0bec84645058a0a4e22346d5d10d191a462e4862b0a6200b2347c30f26691a3642985c90e46191a345c7f50fd6187a343c0bd01761722341c7a910621f5a340c98b13620d644cc467f812e02ec01646758df248141a3426184c21f5a339cf070cdb01348864667852a416a13dc27b0d2633b232ace4b215d188e32a90d48b4f169c3118e7e8cab1174af4901a8ca7011407e91870915190e63095d10b2a101a319cb1d16321a1458f46238b4e397c1498e4c8c071d741b387d68bdb025402a929d24de00ec9c3834302de069c9bc81d10c56174e01685cf8a6203022e6c395080e076cb9e801b02f116de2a085b395be16b66938ef68b530d1c37c45a7a7f642ec14a90568b372584b6b4595876e47649024593ae4a3baa2bfc9bd235915ce19282f51d8d159600994ba890f1b0c24345618a5a1582299c0b30312035a28cc5411a4e2dda288c33704ea4d82287c7c91089141e35f92888a0b21cc18f970888770bdc21d407190be01c2268d0c7061a416225dc2fb05e641d225cc03500a63c6a25bc035282512a601d830f093f069c04d449b9ede074c7454493860e3ed2248c1870366466c1f989de82cb06cc1f9818702c912361f99414891759749fe4489ab224622243c5c105c11216258845d16c511fe2e086c905c10aee23d82ba88bb102c865847f215d116e7a88f572a423dda22cd26f253a4f8cb1981e888af04b435a4455901a2eba229c18d17f1114601a8f1a88830c84a90894725e510ee1b690da88734b946dc442d80a6507a211c0bb083f4f4c1a6441d85ee39aa20cd51b1f511056018895287b30f64897440b88f65c82202d48923260b82200c3f317f22d421fdc18724950f660d781b328423fd216bc05305ad0f560c48fc484ab0d9c2e44017802e09521e9c01718e50f4600b9328879f005c3ee43cd802e1a0a08dc01702350f2e00b87688793005c9fb40ef802e03ba1e3c01716650e8e00b8652872f005c2684395802e4e4a1c0c0172da10dfe00b958086fb005c941436d802e500a1b4c01724c10d9e00b945486af005ca2b434d802e4ec2175c01727d90b9e00b918a85c3005c28c40e7802e039a12ec01704b900b600b802c85af0c9498142b3a9ee5b520b4c31f07e6070c9be886d111a22d40058168856300ec0ca80bb028a581444b9370855f11bc912834e85530fcc11992e28543005c937865302de4e1a14fc7b908190a6e15e849a84fb21ec001427785ee49b213ac7752d1d09c60c489e084df119c419943284c71fbc63042618e46172212cc321052225ba129c6f5269109360c79582848b1b141734231888a555a10fc01712c907ce85f804d1ded07b60f981fd03f207d45e04117812e171c94c40d9802e02ec020931b02f64f4c0f68897021a4ca408b937b01ee0b841ca40d5a17e14dc7ca400381b2000c06a42038a965ada0fbc8972d9e07b20e2c3f31f89070646c95068377005c9669735080d05f65cf868d175505b669d91d90cfd04be17582f705f23b6208ec4f1299d042621782e6820f110c34a410381fe16b407b40eb8eee16da067d133218e1c0c89c40cd855e5aec7d640b5875a4a9a042d03f024a3eb2027c63d0fc500a696e90d4803f0e9c1d8801e804b48d4aaf401f88be0d442594017804a28ec00f8103009e005c01480b5133626cc4c98085105245a44db89890b4e1d4c36689a11986260407e83a7076203340fc952d286618346d240b5809e0dc43af8cc3010b009451d8103133632a44d94025803e013c28884bb0972201441d88310376009432686f7010a) (q (ReplayFast.packedGroup 6 0x54840598d56823700a49c3819f061a5c3c08d910b221e439c381864f09be0b4c846411b8296435401d8093033631f408d804920d242542288fe68fcf02cc0c48d3c8fcb062cad747dd80664e7a3e3c83908411f0e09587bfa03a39840928f92842311ec10847bba7f633423d7ce17036e38523d6c3f9013d18660c386188e83061c2fe86198e825782293c3bd0ac618820cdc03b0126046c73c8c7d1f4e0b0400d819b26e1119e42684671085046e30c814b0a064b7ca4680150a4e046a3d3d4491e091e960948f808f430184ad996672bbe4c223c8d0731f660dec86e45d38ba60b82328d3bf0ca11e268d488448d77475c35d80fe8f0b41841bd8fa0831b06345fd4781ab6e13623a3c86b25a11bae0c58bb88d77331c07b4505806214122aac7bf0ff61ecc1704211824a08420e0d10903821aec38287e11dd60c3417d908d20c20c8437541c1838200a42aa878121aa11f43a390671de659848de82fb1fca3e94849818906f60fcc9838425a56210923c0c029061e3bca2aac1c1005242f417781d321263a04019855521aa1d1c8338ef3005259848de8fe50a0a3e923a3c029061a3bca282c37b1e360fcc0c49307112614144474555861e3baa0e0d6d70382155477690b90c16418c86d8029222a1d1c17d908e8e8f08cc3a3455583820c3c77641c1adae3bac3bf86bb0e0a1f840e082fb074907064028029061e435423e85552a9e070469245559a0e155467f477f8052443a375d521128e1baa385d30b1d8d16ee2de870b0b751df626b8f0a8e7b5b748e04353917a0d4c61c873c86a72dbc1a98b348ed72d6c5d6841b16911da61258cc1012e0b823b2c09525e2017412e46238eca188c5d58811175d1d965ce8b99101e2e5a236d64f08d905b6337816c8e8b483464b413b827659ba315c4e50e8901fe1d9807e8a8b01142a24023804618aa3acc70312e51d3e20d8be88e8f1c145aa4745805e2d72376c7050dd901fe1de807e8793025c1e447438442023a39fc68121951cf61aa8b288e331c8439787d68e27135c87d44a78d7e024c20244998932129c0a5947e8b77052c2dd47098a621cea37dca67037513e627c8b7e8ad316540dd8c608237046c2b4442194a210822dcc5b90df6208c4148bb08df72dc440d8b728dc716fc62b4691a57e5a74b70882b176518ce5768ae3104a2b6a316c46f218901ee03d8aec8c47209c40a8bb2805300a4305c30d1dd511565b784551759118e23183468bdb2b6c575881315dd135e26b85ed1052205c5d945ed9756204c5d745cd818e0ba487145b9975a2eac40f8b6e8a5f15940bc450f907611bc782450d8a5e00b2236c46d2a8e330220bcc551882311c20b8c42846b2c8411a8b1e88e711cc0dd44f996fa201c5c044f78a1e4d5442244d796de2dc44078b7488df18cc0bec17d0d261a245d0442196f20d1c37d42e9aa3a0ba420b8421167110e64e08a030af627ca1bac6851e090d0e239846f0df508f6aa189fe83c32edc60c85851841031e69195ca8053031c01490e680df20fc41c8c61283100a6775830f1dd600a4b6b8093275201bc1ba806109f101be35f865b240a024c9d485c30b8a08f41da83b305f613da014c0291cfa3bac18790611dd65b5c03782fb0b9a3d8485b9595211901be030802900de10e40f084db236a39ea037ceeb01264ea403780292dae169c163834329b61a3458c863122150d0e77596d70b71078677596d71ba657d401485a7058e024c9d491bd087211fc8aa83430b7e135c31184b10cc6198465e873b0a1a132c0f0443980de3bac17d843880df17b477596d70052169c30582fb0c5a00c42768f63212242ec0378fa28c5b00c47b0948710c222948858a4b2119182ea8d8eea8b730bec2dc45ed9dd65b5c17d96612a3616e22e6c4ed221516e684690b70466442c8c088ab20663e84433812525a9092e3dc8408847b092c11e84f88497024c9d4806104960dd21c5c6bf0cb65c8a0f0c53d03c20f0c3c8838b028e16e41f796ff01f513e604993a90d7e13e492b423d81264ea42e285c70d7e196ca4497230c6a0bec11e86da8a0f1f349b142a988da551c204423d8f9a08f49b1424b81264ea42e285c705f657d435f92570cb618d41a286db16be102412585cd01264ea412586bf0db21f341544505915621ec03544f98cb60dd414182fb0ce910e604991bd008210e226bc0612c7a587221cc061015625d4046862b07a10dd632d8b5f09b21ecc50b43439dd6024c9d480290d7e1fbc5af8661080a1f3436d87551086182c2ee8926867f11f4282406f809601ba11ec6610c5a08f433a42a9a9124d8c33094a30c59092e0b7897481af11cca194029818e00a477582a1270e0bec19f83a30bda0c3c06b90d520c24f8c94e834303a60c7493781af0336060c19f803b00aa025415495f506ea36e41258553160e0b141f585e1293a090401693311286440a154cfdb0552422a125c05503a602ac389808c81af4a741a185ed27c60bec01d82a100aa025435f94891b7210e49f88690811b135c05440298e32512406b87431dd60c1c7b09061221642dc01c8631052602340148fe30366092c9ee910309d20c3c86a847b0e8258d4b5f84bf222223f428388c725c1092e35f809329a2079c3468b00811b1c6435f8eeb0126534401d874300b60c3c2e290d5011a060c0c58fa10e7a) (ReplayFast.packedGroup 6 0x3cdc7be88411196407a200d22305b2407c17f90068277024c82286dd270e00ec09d902b00b613d492d82d78112540c073413baa1a488c485901f10ea0bb49ec9012814b029409d82d7223a13ac74542d789de029409d81b5237a0b5c46584ed09350b5e052813b1ce506d64768f048277029427786dd036a46f409d8e76836b3c142748ef6814b13bc36e80a505ae46f40da8f6f1f6644747458129005e012c9c7885f22ea463405090c50f860bbc89941b5a37a10042a088cb093606d47908f551ed204a414b815b158a1cf458a41b58936267c24d85411f2a42fc06a8129158a5b748e084d1036a2c5224dc8cd1cc510068de8401093639d47ce8f5f108242d224dc49b24463c847b488df1c49126e7ca90bf11be398a200d1bd0ddd0b5e74c8f051c1e012c16b84010d3e3b4a200c5d506023c1a16bc04b1dee3c1474f884125a23b4c42f917501420c9476382ef1e0d029627786dd014a46f49c3970f0276060c0cf82d71ede43d47d9911d1fe2014c0598401225618442a08537006e2e1424d90c5231e21b4437887911b615f224dc06905fe0bb424d42d789de029436e91bd0276150425c82d71f3a43b47af90b50a6e0c8c59690f705f60d2a16bc64f05ae1c0c9118f211ed2056c01b858d05a612ec7a742d785ae431a25cc6dd237a04ec18390f7060e0bb417f9387033e5c3c8de8f7120ea124c86f8ff30972428a052c4ef1d323c1477b80a52d623b7ca86890b10ea46640d78e6d1d521004ae18f02814b3bdc27780a509ea1462052cf051d323b7c91180a51e0d23be27684e91c8123b627484ed1c191d1e02587472629237e0288adc89df3bac81991bd2216440c46f8e7d09de3d840258fa125a2217c8ba918d0ba1237e8198eeb20ca016234fc297006625aa2ead1bd1e0a3bdc2778ec300620a5431885212b8617e430d8f031e161f84380877b0d3e24dc49a893b11f2235c43484bf00ea15c42ea48cd8a8238bc7418537119a233e1868e8c919b3a2c3818351058e082c66d413b812600ec02d84f52e1e04ea465c2ff2b821bbc7218f7d1e6e411481c9007005e13bc094804b0a6e3aba377d27d060e44cc17f8541096a3ed488f82ff0a6e3a340949075227618c43bd8beb19c635122e8d07d216d16363188293127212fa16bce77014a0c1c7aa8f95218a0354268950d006e232a052ceeb1da63a6475b8f051d3e3bdc2d695c32a1a193c01b8f0312062424483890b0a9a23e44a2890510ea12fc31882ef1d863b1c2b982d70dde029434285d10b19232e481863111f212fa44bc8972c6123262588cfe917b090401648b1ad724c2a324c71d0e521924a0e489f83064f4cabb449b893641cc029889e915b015405481e3235a4e2c6e08348913f43748508ff108a23eca435c29310d522560cc8ffa8f770d4416387ba91270fcc44a48898b860b82440d5b705c121ae119918490bb58cc0464841852e210226ac4d506460c7c855485190a204ac0948f8290a33ebc0929040848f5b6c1234841805e25aa41ec35127f60b1c58e48398cb64c7ca428562906f072c126818f08065c42292c0a9001e149213cd44b1d8d02be13c80ae905b07744ba43fd87fa09320b0c19d027e0e14a358d1f01f5002e436888d116a002c0b047698ed2391471c81b31c4d20a67358e43030e38da413c093090e0774b8285c321ca02b41e593ba90431fbc37b46a583161a9240fc3332899207685183f31fe5205e48d8fb48e3f01844ba808d02321c7c1e840f581ea150240acbd917ca104c5ef480f87064d64a87458f825253142a6858e8ff70ef4b1047ed8fda21223fac03102565c523e1d0a1064a44d232cd41d0cb21ae23dfc0b303120dec95447b788d210223d7d6eb2a951e963e187bf02523dea158c1cb26ba0ac4afb824a8eff0c94979476987f21eba232c7b708c9021604286af82561e92204c4090f6e1da20ebc0f9278224a40eb432f80c2510c4ba832f03b2361220fc5c3083d09f613e88b68abb01842ae855901190ff61fe91a288cb1ee417044538f26140cb5184bd0db20eac1db84ab1099063602a8453031a021a230c46108ca57522ddc055012a0bec9e893e1253a4e1c254834927164b2c13f80e68a1b170cb8642a5807e0a9404344d59ea20c847bb449980523bc2085c10b0ac9119e016873504810e969bd852901f1070631091d72611016685b805909321c14233910d03824f749bc80291dd60becb55834b074a15040a58d0289331dfc88644678932119c886830d1da11266886805903824de423390b11ea6014c768910d2e1e0c3c17d96ab0d5e42ba22dc45b20e5119e886860b1dd6443402c81c126f200a417d834b1ec2119c19187051669119e83390eb085a424a0cdcce3270246cc8d393ac8297314c881411b863e0c8c8524059a16e3bac08d910d22224e1c0c1830d061e0becb55970f0052435402c819a82771354a81850c80b34de41a5803b1bda04ec88590e7221e193c38183a51a0a19ac16680592b6104ee0a586130076140c3c992df02762c242dd87250eba1e4c281935108ce4b9424c415f8aea161ca37411ba21a3bac17d9387033e060cb55830d2e1e00a486a815f023637b40cd415fa0ae42047e88f9102be23ea08dd10d00523bac9c3819f21aa0bec0c196ab061a5c3c08d819ba21e440c8468fe31f4241843c280370a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d2052c855013a15ac02782af022202847ca80d52106049c18784d1014a42ba157c11102b6028438586dd013a138c187884d10aa0d2c3e1832310ea21e40d98af303ce0abc2fc852090f31b7404e834b064621d471b8fcd061a3f2421695c11fb921d604e90d51fc611ec0da47c3a15e420c7e984d1064a0fcc0d9818704664c8c8c887c31171215608882fb09c52136a8d84e290830bec0ca830f270e0f2c05d8195008203641d294c72b8a2102157c8551662183c22e4111909a0c8c050870b0dba15ac04e81110a820d3c7da411189c62134191815b01421c2c36e809d221a3a349c38183032a06847f990df036611eca9181b5019e0abc280811090ab2cc4594860f09610d3e2b581270a6e0d3a426c0a1218d1f0e44896ae87e3562c1f8434f965a0d3c562441f824e2ea21a7d6b5069e0ee41d4815487970c3c0ca80bb05f6107a0e7c0990d8a53420adc7c3109a13ac01980a10ad60274095815b0fba073c92683250366013c8618fd32106170c1e5484d8f8602840ad90c69083065405d817b0496581241eced72b8e3b3a41bd1332bd643da3faca190c1e3ffa3f3d36329a101f603e8f788f8702742b580148f4b15ac2a0877fad762b121e3c097078e19fa050c4e305fe02823a3c3071d191d0e755860f1d611cf6b9490e281431d0c050809d0ad6005402682ed06060c1c7da81270a6e41d439e90a2814302742b580a08e874194271c09d09c51cf605290de8e3f1c143bf470b813a15ac0f8801487e313d402d96b729fe54441f880888ddf4fec585432fa6860cba375c0950e3d063621e818c8d7b01a441e45bb860e16ea06cc19501b11ae601794108d3f582c41b469d805244320cdc03f03351a6603487a4822f1cc408b41f383e6440a32fc5132e4501fe1d5807e817f171405f46598a3600a22eac5210051163628f802881b3025c06c41178e4e045a2c3c3670fa90f1e1e380668afb15ac4a1811501f914ce327869c8a2f15343828d5489f7186c98844ef90964d2442644e38ad6013a25dc03100960a449b3427d8256049c7154209824e1baa088c47b064606cc08893c70b0e2be20dac41103e206cc5798b7b1651044623d81b3030e25749ef40038c62000a03cc2932b51000e01c812703160dec29b84bf1ade000a027c01503e21b747758d8f1d323bdc6c680a11e0e15cc03c863d039e383c01f850105720bd435c86bd06023b4c1a581b5009e53743ca87871e0606fc2fe858b10de21c446d92772e7e3b7ca3684fb2d6e197c32c811f02225a941e1852d0616227c10441b586023b4c0f88f0b09061c1418588c880f33c1474c80a11e0e15cc77b80150dba0c0476997311dbe09f40da80791c1d09f677584f512aa13a459541cf8096073a050cec31dee3a6477580151e0e09f40508f03037e1f7470795c11dbe014c26e933681433bac77b80392b16383c025812b09d64b0c926885f036645d475480a1012e170c19284bb05c109f67758ef71d320054782827d1e0606fc27195c11b023b7a271cef7036a1fd4707427d9e0a3bdc01c863109d209f4707804b02564e4492682d910be06cc76f91751d520284b85832509771b14763427d9dd6570493c8edf1e161c043bd827c857f4f9c76f427d89c60afc13e44b995e64aec5944475a796162a200c1bf03663aaa1f8d71922b10afe48488550d3109f6271950c82b7012c0ad9314839f02840adca4910dd02960c5837b04fa4c2a048c0b522c9002e1f9800b014501e698a812b00f1005605280150122056c79b81cf061a411a0e7d039039e407c80384012b16390a0e7c307208d056e05280150122073c15f8f691eaa46f436e854102b63dc417d8f4f06960c8459642bf857e0c34ac5911f237a431c1f88fb4857f0afcac58475217e3a0c53495c721dd11d6ac582bf237a11d47ca84011c5d11d615f958b2b8611d48de85410dba12e427795c705f60d2c25d83230a6e43bc68044bba16a398c27084ba89df431c1f8c3f109d63a3225cd5c308ea136c27984b905f612ec3a38e751cae014c9b596b92a4112ee85a8e5d210622c49b544b99d1a29a48634475a1863a24200c4eb14d10fc63a38e8c857f46f482c8f8920d60afc25c8e50857f46f49c385012e1e067ca8a90591f1241c482e87e71f91073e0528015012246f4ae395c3039e0afc7af8f211ed23894b898f6c857f0afc183911e857f0c1cae182ff2b8e43dc83a912d2e7e09e648188b526160bb485141cfa70e140415f87430a4502467b0903320ca42dc02c8e7d01224c5443688b52a421a548864091ae4a418200ac0a5002a571c77540159dee3adc74c80a51dbe12ec78380911da6005470784e5262a29a443684011d8622d478181cf1d520c2c17a82791db500567758edf1dee3474280803d027a49ec28b8f0b002a0064781870507e2137469740919dd63b7c77b80912b86383c78184ef08ea3c2a277d27d1dd50246280809089773b7c77b8eb71d323bac74f84bb1c1e13943a38ed31e0e570c1808f031d86531448188b509dd146669384be89df0bbc38544bb9dbe3bdc75b8eeb014a1b7468e85011e16145c69385411e0613742a687e11a52253c69544b989d61d1a24dc4eb09ba382a200d687231d04ee0c48533270648b2052c4ef014a411475b903909d2411479b813b1c861004815849b009a1a7c80f449ba08a) (ReplayFast.packedGroup 6 0x6cc03e42a38f9200a435f88530b9214b4b5b974510621752143c09d0006079c0d181a50ad6054c20081e1176e306441d95550b02126a0dec7e5100a027400181e70ad615040d181a5004a00a435f86db037a1aa413482f50c72095c1cb82e1050e163428581c10cea133c01685310b9203043d983b9054622ca1cbc0030ad615040d181a50cc90a1e170839718c216543f585c90a6200b4a5382870b510e5eb5b839729fd06f635f86db06020bbc9b7868d08da0b844f38a0713de275c4f18749036606f420d94908fcb027400181e70ad615040d181a5004a1afc3e8830b0db61aa410181530b1a1ab43bac40103c11aa6001856b0a82068c0d280250d7e1a3417086659a4e27ba088c1110db5194e63085952865175e0f2836511651646279969289ab132c3e144618d7e0c0432186da88770794210411198c2101c32f83b723b1000e21d80250ad602744208003014215ac26a815302221182211c0a1084511862308fb689ab009421d8003012e028404e8307061e138c92d82fb069607dc444958b0d821b543329279096211748648b6b16da2ca45b7867109a9157e05090c889c70284887443b800610b2211c7dd225d107e0508e130fba3c420fbc0a1225e2e4c87c40658d7e025c17085c7072a02ec17d8195055207da001c41f00ca00941ca856b013a2104000c56b0a820094000815300063a247d8853702562b12001c5fd037e028c44e87e50fba38ba000c0250052562c9c3925b03060c3428f84db00023ec4895800320e100069f380011f39107e0128395083e3c0c3ee8e0e883f00941ca82be814745d446b80a30bb20c743ef88b2857f009401485912b820afa032c0250ad6027420f884100c907deb02834303ed019601283951e06009435f8029012e0b84032841f0b8a171ca4483950ad602740df84e3032e5014182851f0baa187c3e8830b283218d4144820b058e2bc458a83430aa6571458b85711575019620f8edb004a00a41ca856b013a01942af441f883e194c01283950846175c74490db087604ac184909f10aa41c22ebc423083e009418784e38fba39aa211c56b083e054c74f856b0a82049c6938ac4883f009401483950406496c18784e2840715ac2a080250052349c2af859109ea2dda000c127037e17f4ba093a50846227400088d7083e175c101971a8ca7009432986a900520e543ba90db1f3639ac28f8127005e136cb8a4775872a0c0c73187dd21851aa63298025072a1aa486d8c65278a39aa354c025060a3b4a329c025072a194c1838685861e42ba329c02500523b4cae0830509c71aa486d43d98c3e175215fc2bf1e05057e23d80a11fea0f640af90f8804b009427141b586a202741a5847b1c7a396c18f81b48be713d499744e9830a3fd2242c56b0a8214dc5df44618ad61504ad0442d81423c220efc0a11e222e4c773412d823e081424d4025885a0d442b5809d004a44340ef84e9090a15dc1a884b10c1e1fbc8fe812d08c24a0425583ab07b60f9c42185f308fe28722f9c3512566194c18d4485885a009488681df090a13a493c85f305ae024c23f87d9081604ac034856b23722b0407494c7257a0ba486f45f3885a077c88684e924f2102c3ba4577896202d45bd87ef0c1e53742fa85f30a5a24ac989448590f23a3427481df221a10b41a89279081612c42428b690c0244ea242d10d09d257040ef842d06a249e4258840b004a1f64ac582d70ad61a142429529040e2dc40d9857715ee17945b34685ab822dcc93c958b012611fc2e584db16de1a14365838116ea040440491008d0b2dbc206831316a2066c5b885b90e7a42b4174868504ce2daa43cc4e903be4434216835124f2102c25887758c320d441b683168c3306a4abb8ada89d313a430c46a99726434a30cc1df21be00942168f070d523a4ca8d85fd037e18643ba46a9a21a077c86f8025085a4e1cac581950a3e13d4354912d0e8306cc3a04855809621523bfc4eb2b2913a63ee912c83bf3c1c9fc802480cb13d40328ae72d6e02ec0cb940528ca1dfc27483c303be28623bacffb0fba38ea354cffb1fc21aa47fe455f9e062e4c76f44e9807a53fcb5b87750cc6157c2b183c30b8a4f4a103c4e909ba3f7a0afd19b10de21c446d92772bc2057c10348759142081a42ac2912b220922426c03d02860fac04347c395822d9c2b88b648f4f2c0c578835915ed1dfe01e81332c464decaf9470b81fe4f04aab449b9786329c0ff8c1c812317f488440259f6a15ac01281530a8252e2012c56b0a8214dc01b81271e0e10b404e910d270e060c562841f012205740d9802515f502461a8809124f254945b28483081606648004091912a0d4486d847b01222d92249c49b0802124c09593fe814b153405244939c224f9c705442da18e10b4783866d221a124c17f851f0606562c83a84db21be000c899459189ba13a43d38ede885b10b478344e3814244e2216c66d0ad6054c746856b0a8204ac3bf415b8ad6056a211d3a323310d3e1c086f685af170c0ca836d08450abe02592c282b7049c34c8e2c822315ac42881271c6502962638907120a1642050c56b013a028400a405ba70e0104049958b09ea016c16b40a189c6029419182af0222056c050870b0dba15ac04e854110aa1f0c1a78f8f1c5e496c1868f9d085a3e223e1c56b0a820d3c7d044758e0a)) (q (ReplayFast.packedGroup 6 0x2741038093061e0134170847f070215dc22e85dd11662de437b865b05060bec36d8347266a531c13e42838ad628b422e830d25a65b041058644840f019c01280290c1e1afc2b5809d040e14542e085dd0bbe188437b865b0cc228b415186db037b06f403380250052183c0018282837b1f4c18281bc85074cd414142a3804a019c014860f0ad61afc10385df0dee196c51686610bc217742e085bf0a2a172c09b94890002000c2c68289099e0a0c15187d304aa1cec0228368854715ac51680290d7e027418282f925a610842dc90cb0e8606cc3d34283835255dca60420780ce009401481370d7e0004001856b2752006467382070db606d40ebc0290c1e1afca4481d7235e4cd4182843f03c2480a0dac1b50351081e01293a90db2081a0ebc0110d9200848ff80ff03ae531c69c9202840f009403380290c1e15ac5168021026e0004001820703c248c49698987136226d44dc898b0d0206cc349881b2a4a1fd2103c0290c1e15ac00880210d7e522418083052d8206a436482a303ae480a033c0250baa00941038001026e000c2b5809d06ea0e5c186861f00521afc04982e1009a01042c682fb05061a8c32e86290db61f8c4188687116600b41a383b900cd0a0e37b86f90cea1a2c141827f0d0e00b21cbc30d03d90dd601280290d7e081c04982e10ad60dd427988390a5a4c7a1bac56b004a0004103861f00061afc04982e100820c342c682fb0d1a1b6c41887c916f21bdc3438023099e00b2103c207026e000c2494287826e00942b5850b0b19081e01280292b8e081c14342bf8ec64f9462583ad0e6a158ca4e42a394a212bca6583db12190a1e04e800303ce1004abb81a915a1081e01285d50ad6187c04e800303ce04dc01286bf0ad61f4420086db0616163434689872d5904de01280290d7e000c2b5813701260c3cac582e1061a1754ae081ed24f2177c63097450e321b6a0f6c6bf01260b84429868d0c3e160cba24137804a10e409b41bd8d7e0e0420288b307620be41a34137804a175404e856b004a000c15f832703da06f40d49577005204dc2bb845d0c3104de2b58a2d0d7e04dc36d830118c25b042f1838113de27cc2b78a0283db00942ea80250d7e00a400182bf064e06f40f681b50b2a31842e58381060a081c0d991f8840f48c43a18483133248ec25941ed804a17540018025057e15ac19381bd060a28b435f81e103da1b6c17c830b087e081c0d982871352283c1ba8a12850f1afc04e83811166486c1438d3b1e090a1e0d980290d7e136c08087a708de20f2103c20724060e040808ea483db009415f8001064e06f418281e10d7e31842ca838100425194259920283c31afc2f085e705c2489c45941bdab8200a20dac6bf08921b6a0adc6bf0616190a096c0a11fe901f673381b51cdd000609680010006078401240018002000c050856b025a4e1c0a9807d09d23eda03ec07d1f6d04b6000842c80fb049c2424001804a01f400181e10ad6009403e80930002150423f8003013a4e1c1838153025a056c0de81ed0ea60c3c3eb41ed860e1afc049876f05c215ac04e81ed11662de437b865b05f60c3c210834708ba0ee495c87c2837b15ac014830702b64e1c0a9830d0d7e024c3b7847f05c2522436d830f0c7618d49b7857708ba0e9c5ea879b1b5a07b4063415b80521afc18794dd0c1e1fbc41085770d4e212a096c56b270e054c183830d0d7e024c170854108fe0b1c0968a2d037a07b417d830f084211748f4815a84ab1d6c59241ed8bbe07b20dec029270e0c1c18682c70ad6054c35f86db061e4dbc2bb845d02b7056c5ea88290d2e3e540958297178904b60148307270e1afc18794dd0c1e1fbc2bb850b0dee095442586610f9a1e741d384a68003009403e800303c215ac03e8025005204b4ac581530d7e024c17085410002187c32f85910cb21a9c2b08942800315ac04e802500fa04b4014958b02a6150400181e70d7e024c170830f00020a1c3f185c90a5a06f45db8c1b0ae230620dec00303790a1e012807d025a15ac014958b02a60c3c00086bf05460a1c32c883514f5000603e8025005204b4ac5800300010a1e2b5809d004a04b4014958b02a6150400181e7050d0d3e351858c825b009403e8003025a078618781a6825b15ac2a0809d0006079c01286bf00fa024c170830d270e0c1c3468153058e1b6c18783670b92481c096800190521f7400090da825b15ac0f0883b2aaa04b213ec4d50b19056e163856b02a62ef4614812704fa38c40ad41ed8bd2250a03ec0030346069401286bf0ad6027403e832707b210e40a983970b52460caaa9235025a163490186a7069d04b60f68bb7025a305a2d4c6bf0db61ab42c64397804a000c0d281a3072e01f224dc41721c510e6ac58028826f1c64ba285e70bc60e04901813708710f66012856b000601f41938a2d034606941cbc6bf0baa0e5c4c182e0872f15ac2a085dd29810c9e93c802884ab1afc37b86db1092210c35183e70e2d01f62b5802500fa0f62101c25505c107860f086d1064d01f62b5820302a601f404e800303ce15040d181a5004a175441d877480fb01f401286bf0db6080c2c6856b02a6000c0d181a50547027400181e70ad61504356828783c206f60d981bf1fdd01f604e800303ce15ac2a081a3034a009435f81bd050e0a8c17089ef13ae) (q (ReplayFast.packedGroup 6 0x1a0c13382570d7618848d187f7054606f218cc0290c361df2157c0290c361afcb588c610b2a194c0dd82a3a3f63c2a14fc0290c361afc28f82690a160a7c11382a30db60c0418281ef121a180c07d41efa3d208c40f78366854700a428f82690a16186c1438d790602574214fc35108be1afca448131027e0cc437c836b0cc60c04a39428786a2117c35f948911662de437b83352346198414183012d810a0e24588dd01f509a6014861b2d62066a015c13b00520004ae1802a84a71634122c6bf0d4e1ab45af920511ca1b6a0fbc6a30d62197c90282e12866052208bd43301ae045a0a4d1fb0e7d045e1dc83a902ae089a015c1490ad607dc09d80290d7e09142c8802b2b163b4c08b8edf04a60404a19826f07524814ba39183040d05262b581f7027600a435f82450b22562c08b86db0c5e3b7c12994e911ee0522015c24503ee04ec01486bf0002147c13486db0b1215ac0fb813b00521afc122859104d21b6c182851f0056136c459836503bd09a609d80290a4217e428f84db0ad61afc2c886a30d5a2d7c37c92050376025c18281ab145e075c1b289e8848b07dc08b813b0ad628b41348245058e3c141058ed31e161dec3838cf4848b09a40fb8117027600a435f95c10c861b6c141871906225d141be87ff286611c432f933904890a0e09d80290d7e045c0fb95c10c861b6c134856b145a10fc141943308e20edc1d482c508de0d4c862428382761afc08b802903ee570432186db087e163426d856b145a077a134c13b03ee15ac516811700521afc000819b2b823c140918269286622cc37b825506c611ba134c6bf0db657442eb8407018e3c2a0cdc6bf08c20c140cd41f7827600a493e800082933b0c01c8518822f04ec01486bf000215ac0fb8149022e164418082f51da63b7c763934710de236c12994711e05094e2b590ee840f077c129835283bf0404389402b8056077a0b8c09706ce47a4154852e822f04ec2c6809d000204ec0fb81490ad6081c5168f0504d20c0490385410d7e142c293811705ea19d426584cf050606ac04b82e102e209742374283850628bca604283812e0b841b3843b08de025c8e0825d02ea089a08bc6bf013a47cc31f873306ce045c3d482f5035628bc21089e91e1509a6185813a847b1afc37b92052b99081e12186bf0db60c0417a830b0c7a18fc31c826904ce095c12f91a7047a081c2c6427da6c60dcc0bc4207840e142a11ec097035611b45178a0713fe279c50189e3047a206cb83420785c206f42e387b90f6606ac5178421018e126a0a4c13b00521afcac595c102920c2c0cdc7192e8a313ca1941498276000401485d50bf2163426d86bf060257042b5958b03361b6c1858c610b2a06ec00c8097029206ac51781d7095a27a20fbd27d0051077e3538b5e837b522417081c10cea133c01683690e1104ee88680012b86077c7838001237a06f410381f705ee437c7da9075225a3fccb5d803701660dec09d41f7837a077c7838001214641d4863831903ed081e0ef8f07000246f42b5970f040e0bdc86f85411f6a41d4746837b2d7604a45629513167d081e000970f214641d486381f78efe3a320dec1df221a3c1c000927d237a15ac28f82ed09b614842a090a322763ed483a912d0bf208ccb5d8037037a3fcc05988d121ee571cae091331d1a0a54025812910c506f62908093251a064418181bd00261f6420481bb1a3608740bc41dfa21a3c1c000927d237a024c17f804305e60c2494681870ad6150486f809d214644ec863881d063e11f4b5d8cfb1a16236423141d7a2623fdc46890fa839b00ec9c385f3044251b20ded70f03220ee41d48495039a46fc11341b99fa60fcc8414187ac9e0a7c170415f863e0b5209bc7232d2104b686396df20e9048e6b692f480fb352caa88d4880071c8c990400181420004001904880cf196c27984d30dee52149a9400380fa000c17d80668007019c091807d060e000c000901f2026390c275830d2b2a401a001c0030002562c822412380ce000403e8307061a407c8099007063e4e1203ec001208d019e0008eb680b70fe49938b030d262c12012c7071605000e00080292069000603380010006009402d84e3037a0c3c026812d0abe06cc0508e8f21c204ac157818708f621d202dc07d0b96019c0008003004a06f4183830f09c64e1c02d81830142157c0af90e080fb0004012800300ce04dc091804d061e06e417d807c837306e409b407d814201f20dcc0410ad606e20dec067085904de0508ef3061e0c1c09b407d884601f2091c12300ce107a091c06700060004012856b007a048c1878307026e06e61f881f6826f02847f2911521aa1d0485e41238142019c77995c103bd019e01285d500ce0094014860f026e1afc00080030ad60274103812301260104187804d05c211fc3b7838122de15dc22e85dd11662de40da82fb0db60d1c99a94c70f8506d635f94890c6a3182091c0250d7e019c04e8003000204dc09186db036a06e42ef86f716f217742e08515040e15ac2c6850b0d4e195c0de41b98d7e15ac0eb82e08247009403386bf04fa048c2ef834f0ded048e01286d9004a1afc170802504fa16a435f858d0d621a8c4c586f7135a26c44da91f913720f5c469876d04e606e49d98123132909f6143820780ce0094014860f026e1afc00080030ad6) (ReplayFast.packedGroup 6 0x1afc038402b805600047d4802b1c5e05c4050c5f1005100ae0b880a1026202840b880290d7e000404e80c51dee004e049801324fa0b84015858d0cbe1a9c51640c5aad200a2050c17101420e540628001038612a474140a1818a05c40e481cd014200a20e6c0011d05028600081c3014243b20e4c0c502e200047418001207200040e18307061e4e1c2ea81830bf2446c85f8c6f21ad070e0008ef6818b05c4062815f805218242ea40c582e200a4062858d09fe13c473a40f9ae8a19a41db81ba818b05c42ea817100a6130401486bf0bf218542c684db09fe13f4a74889d1c1e0c340cd8e631d12390c7488e5102be4e5c0df80f91cae21b4b3980c5096d05c60b8910d00020706b99911e82e344340b881c103863eec0008fad00663ef427681c929d655a47c041c9852e0a547cc8f8b05fe3a820e1d10d02e2070c0009569223d070e28f84db225a00ccb97904683833ed4886817100020704ad6911e838300cc28f800109b613f481f972f2249067630494e280e3537c03841918066147c00084db09fa5cbc81c417182763a320afc1bf272e21c493b9615083904ee09d910c827f000487b911f218e44cc27f920d2bba137ca9290472276120c5b1413b8a3e13fc091c001223d045e47383fa81f306fcb0740a1839a496a008c18b07a900060508001237a004421640a1802202842b580f90a823edc29b8f0901420044864813b013a0bec1a5811b165903e609d801101420c1c784409982be217a010c7cb0fd9006644c843f0e325d12008c13b0d7e00042b5809d0022024c17085d500261b6c010802a802700a4187927d05f6570c8de80930d7e0d9c90382a904064a340c8970f060e004c00c8179022e0d0c92088b2805700a435f809305c2570c93e865f061e17542c682fb061a46f4a4486db060e4dbc31286a30c8e5744321868d0e461c9421d82a9039a149c946819125a6004c0bc8343043607241f783c28023004409d80010ad6175401486bf0c22186c12987e8804300a435f86110c361fa4350865e802304ec01480012b8604ec00885d4803309bc210401182e204ec01480010c36026409f8021005600442b5819d2e3e088407e84470f52088c2c684db0246006467386bf03bd02662b5813b0056048c09f80290002186c0b8858d03820044ae480990d7e522404e80f9235e4cd421d8411047a111432e86ab121a468c2268991136226d44c59423133103e60088021000203fc07c875f171e1114341877c83830c04182801100425c7c3854171824604ec01486bf0db6000430d85f9027e0064673809700220084015856b0b1a136c3518b5f240a101c8d78171044647ec0eb41718d7e1b6c2c686a316be18f407f93c101f22e3cae9830503ed04fe09d85d5027600a40b883670d7e0b84000802b0c3604fc0dec18f033a098209fc001027600ac0b880290c3615ac35f82e1027a048c32f865d0b1a1aac0de83670d0e522409f920723d21f5c10180ff01f61c94022821b23460c44201824c827f000409d802b02e200a430d856b0d7e0b8409e81230cbe19742c686ab037a136c32b83670d0e17e403394890fa610fc22280fb043609f4103813e837b0d9c35f948906a20c1497a845f240e47a48d18203031e03ea0b8c13b0baa048c09d80290d7e1b6c17080010c360d3c32f413fa16a430c4688fd2824704ec01480012b86048a098d5c30051048e09d85d5005604ec01486bf000215ac30d8131031e06741108223027e1b6c903971f0406008400880fd0246133423786811dad048e09f813b0d7e00a4000802b0262063c36d861b033a481c101822305de09a4180846d024650cc459836308de135c856899482933c143188ec2827f00040988221005606740c7813b0052186c35f856b027e0524321868d039e0c420a4c13b0db204ec014802b000204c40c7819d05ea11b431c863f0ad60884111813f0b1a186c35f826704ae097c0b8828902920b820b8c3ef008a522404e93ef2ce203f42858021017207040de83c30fee173209fc58d04d2142c18096c10d1a4ea4010801900220afc07e4131827600a4000861b00561afc2b5813114a208940b8813f0db62e5421f971f01f504fe35f8a51291204fcae896c103ca2de437b8625050505c635f81710db60d9413788b282e31634134850b044a00a430d813f050e57440f2413d8eba14a2098c13b00521afc04e8001005604c436d856b053e186c09e82270686035c4598b79068e0be417a971f03de03ea09ec13b00521afc04e8001005604c436d856b053e186c09e8171058e070ca19847106a60b1c31641c38ad6000409d802b053e04f40b8821b013a04c4000802b027600a435f86db11665614126861b09ae0b1c865846f0f4e3ffc0e1914082e304ec2c6856b0056000409e850b043600a435f809d02621b6c14f861b008a0c2c17a92070a4e47040b8810b2e3e03fc3be83910d0504c62b580290c361afca44858d055e142c0988227068604fcae896c11af22de437b8661050504fe022863f04ce31b2098c58d0ad60abc285829f0052186c35f8131027e086c15195d12d820c643ff8407049a481434686612752191c010801115290c6635f948911662de437b866104aa191c3928763067655842258310854716342b582af0a160a7c014861b0d7e522402282390c7e572418c82f50616)))) (q (q (ReplayFast.packedGroup 6 0x52c18785bb270e435430e8091031a11ec68c412d9dd601dc85b910d2066443c18782fb0b764354a8d908d221258347f140779cfa3bac88690b7206604ac88784eb05f64234190830d20c257f41488076818b10c487281a481430284775830f22190286886860b20c243547759661237a0bec7f18fa11236423204cc06129b6510c4ba88530aa63cb203cc2910062490c453959b2dbd01c60c281b7176d00ae241847b0f89009657484491759002e005802b004a46f40e140258002002c038802b013a0314096807901420d44012809308fe04c41e5830f0aee0bec04c8e41207a404418684ed2b2a401204cc001027e0264019829709da521c433885f118e45d49e480011f963f5c18f9478813310341a88e351cd23954186847b07e60b1c04c8cb2827f000474290d92136012c186847b27f6316a098c00b02450096005835100023bf475a8efb072a0c9c2ea8ea71e0207840d98024825b0314000800b005602740508079025a04fc42084c90262390481e803311de4dda098c1cd0066000488e8131223504fe000903f1d0e4494893803302630a5c27694ea825b000475a8e0d1df23bec01988ed18a101e6000800b00e2570403c40c58002002c03895c700f102669fd8e850526393a03cc001005601e48de800b1ded01e60968079001600ac0008099009a031481f9029203a3f14187902505f60c348089005268e0c7c1f982330e35031604c800b025a000405080c505f6447a062c02b0016031400090ed001600047f490970922435a062c2f7018904b6096800b0056000404e83951dfa010404981950176170c1e4888905ae0db49c3817f0d8e10bc07b892904820f1a096c0790132002c0158001013a0284096903f207640a435f8841061e04047e290251c8205a4acf901105e64012096c02b025a546c03c82f30d96002c0008123020243b40008e832b3e41aa096c00b00560004a8d90ed0002002c04e84c9005603148cc886d111a04b484c90db02ca3faa096c00b0056031409680011fd205a484b412d8002435a080d58b061a07b42ea40c580020c3c0d08309213a4e1c8368e87294a5652050c00b005600040f940998016070a03cc00b000201c6014910680cf483402c405b92fa1812005c00b2ad200ac00591bd0931006644380d8801700640af80190056027402d8f070016443495a806700e2431c9fd8033208e44cc0628ff280e3443404e802b00ce002c95a82f30612437c8638ff300e20264851400b80564434a9592b5001612d41638e651ca601e474a40678c1214ec0ca80bb0b860b9c16b940502fe49ac94b842f0a7a4aca005d52b07920bcc18488291cca391c71d8e5921be06cc18f800a80b719cc01540198056027403380a100320c1c032805b01b30c3435f802901260b84187868d0db6028e10188d5240d016e35f802901260b8404e806503ce0c3c18684fd12ce568c258865f0c9a197402d80a320424024acf902c8147012c3d6886f11b6181c815405b8d7e024c170865f061e00cc025845d00b643cc27094df0202345c652885f0dea06cc0398cfd06aa3f5202dc30f08ba19642fc8069013a06fcad280a3194a21c444e891d041e0bec2ec806d0fbe326c64088b28033028401480670066027406c813f03ce04b42c685d511aa568c26d85af00323ae402d8eba8033163426d86bf0802261c17085690cbe1b6c3268019026104fe03380a101b200a435f8069012e0b84096858d0baa2354ad184db0b5e197c2b4864d0db600640988ebb1d7e11bc37d84d6826304c47868ed51a9e3c4a098c0332b4a53ac437817d11b6181c771412d8142036401488d52b46066a07ccf05169e3b0a06cc887005102860509046818b06cc276932681433c1c03380a1018a44b4ad2886f248601c6019913300e2431a062c66d0055028601580a10cda1a7427e89670a3617e4896845d013a06fcad2887124ee083c106811f03061e0c02080bb280a03649bd948b0cbe195c9b140a180960284181869d05ee0c24ad190cd215241ec24490fc8143012cad2886f24860c0c34e83092b4643dc270812c80e313b4947406780ce00a405085f11c8600a4015809d00ca17c418788291d121afc014809305c2214c015830f009a235435f802905c2197c22e807109fa13c407c4065861e010418680648143019c0508e0e80e319642fc81bf01464ba2033d10d1e0e3a34015804d270e562ca1f813e80570004015817100e2057c7d4402b82e201c401495c302e200ac038815f072a1afc00081c301260b84033903900024e647f4406780521afc27684e121da019c88e407180e200047d48071005605c401480c52b461afc74f8f9d1f2a0c3427094e927e63e22062c07102e20c1c74f407182e2027406280710386004e01486bf002501c6062802b02e21afc00081c301260b8481c80290d7e000409280710262019c88d803300025cbc276911c8263000487640c582e200a4ab48131005605c40628fc5016606448218271061e409a0c8cfc51d72068c4f54131818a00ac0b8802903220724183813109e240aa098c6bf0052025c17095dd20560e2c034901f209604c482241c9818a3ada0c8c6bf005200cc27094e910be521c75b9043061a401c14a8191208903160b880290056049403880c50b1904c6186870709da1eea062c03309b613c4b9790f280e3) (ReplayFast.packedGroup 6 0x442c36e835100ee140c38291110f2601646ea8dd318d200ec97385bb25364e1c0c684a9055a0b0427787b52df5027e000809d0e063d84b448f6e813b0004381870506a21b7404e809f1ec23dc47ba8f6f0a020becae0971d1e9e0d2c7af8f6906421374595409f800200ec1a8809f061e0c349c3811b00ee016488590d525ce140c819818d08f60acc3c28b3a82374e1c17d8055007649c494e87990be25b6410b9633010e0d242dd808d01f3546cb5a409f819e562c886409d8e063bacac58f0480a7000474c404f80a63a2c381804f1d19014e73e80530bf2383cae3851f1cea13f4741809d119e394204ec001013a395c73e8e250a3e136ca908e8d116e22e402788db123a1c1474892791d1215349b584c500921b7caf680a8813b0bec74640538a4239f2027c04f013a395c190835f118622d4a9080531ca1027617d8e0e80a70c34707404f809639ac1878e0e809739f423e847b1d2249f4721400b9282176a000c0f9009e052c0af80010016012c18382fb2a564834a1f901f2026410c0e1902b26161d6445a9045127a259c0e7404b8016000402581231c85002e025800100160274747814b2e66568c7448e75037e014c04f886f11b6319c4438e8a813b07c4000800b01f2013c0a5809d060e0becb8e830f069611742588b29023604fc864400181f2013c0a5815f0002027418382fb061e002c85f834b0236425c86b91212a42005445d81f108f621cc594858b096249e488d404b801606440af80010392012c0b28fa9024a073425d90be82cb012c0c881d72b4a21cc46381c901f2013c0af8001061e07cc86b8323031d012e0c881d72b4a21bc921815f0062012c0a581e502ca136c27e972f232e3eca0b2c1e502ca06440eb95a510e249dc0df80f9009e077c0f681cd21961a9434241edabba052a0f2c1650322075c0df81c9009603e4027814b02be01349e682fb2105077e1838f9482cb06440eb95a510e6231c0e480f9009e052c0af832314d205940c7830f21c613840d890d283af07240eb81df0296057c27e84f12e6644ac16c90f283bf03e4027815f0002075c26d8a69060e42fa0ebc51f0295072600091210322057c018814b039a43240e48291256a571c89790f909c253aa0e4c1cd01f2013c0af824305f607220e6c0f9060e013a0e4c069013a0d2c86482c702361bba0c8c14b000206440e1800b2ad244820e1c00b2091064604e80150296221c04e80150246052cad1902b2e66410c82286e70a4204ee30a904a824755a40a540f9809e052c0af80f90246002c8639139064604ec746931510da21cc43788b5118e236ca9090a30322411cb9381c3106d06460c781908387048cad6814a81f3000488f814b2e66002c0a5804f02be03e490697272b5a44e47468279106d03e6896800b0296013c026815f208e44e47da81bf006a03e4746972f2b4a136c43895dd24ee44ec352897a81f3052c027815f2b820bb487b90a300a64f32027cf070296070cab48eb70296013c0e197331e0606fc0058f0902be0bbc9d58ec6809f000404e804f1da6052c0e4920d0c2e002c0af82431e12383c0258a69262a21bc92180f92472138476f41c99da6052c0e681d71d6e4ad40e483231db63c1423d899f1c1e1c0c9ee8d3f1dbd075e75b8ed30392075c76d416582ca162a0ebcf0308f6057c0e683230392002c0a581bf0b16548c43987050e06231ca3c818f05163c2c7828e0f0c2a06c422941cd80163c220e4c00b1e123adc769814b064607240d881cd0c123c2c23a8f02839b052ca7181c982be3b7c8c7886d116a548417c8ec682973bac0af910d060e052c819800b221e000488190b7039239f40eb858b231e07320ebd0b70016443c43688b52a421a520e4c00b221e0c8c0a5903305224c5443988c7061e51e486a414b8016443c000910305f6423418390b700ce54840a58e7c82bf057c2c981c8839b44249ee90e682bf07240af830d0399073e38f904a839b000488f815f05fe431c0af81cf21be0bcc0e641cf8612057a0e6c00b039e3a348519139009607344cf913b12ce44ca0e7c15f05fe0bcc18490df270e000404e911f218e428c005952b241a0c7c1a5912d208e06fc23d8af3112e2ca20afc15f1e0d059643989450e0a0c8c979415f800202740b2804f809e057a0b2c00b1e1215cc1808ed3039e3c1462f92b505ea3c0c76381d71c1e012c019931510e621bc4a292430e3e3c2c0d896e91dbe0a2c0b241d7813a002c1808f090ae63b4c0e78f0505ea0d2c906896706163c2c25881691db5073e0058f09133e383c27f920d29ca3adc781940710e621bc4a288db18ce3b7ca7f81b10c9a1bb478541cd8e0a0cfa0e4c1c920c25ccc0e641c9a0c23b0c0e49075013a002c0e6905920e241dc19181cf1ca2483418782fb200e41741a581bf08f612e20e7d07720b207344cf888720e50736000906a83930c1c83a41b38b0e0d9cb6141a185f606420cdd38705ee069a0c8c2f721bd063e148947882ff1cc42e0817d13da17ba0bec5c10f620b820b8c70504b105a6382847d19fd0596270807282bf002c77f414b917621cc98a4097812e1f9a09fc325210504c62ff8538825b05f4617827a80ef3d8483e80768143072c8a4869f0562063c24e83fd044d024620883f3030e2eea03bd103014204b47758077007640cc85b8541221a)) (q (ReplayFast.packedGroup 6 0xc3c0a580930d7e1b6c00280d90d7e028a0cec1690295004e0028261000a0364187830d00ca030c17d83070d7e17542f8819d0026187c0e787c7056208f40ef8b3b08f60c920efc37b03c9073e35f830f061a1ba49b786da833b0194061800501b20e54ae184a880cb001406c809300ca052c35f82e1033a0c1c17d958b061a0c3c15685d52b8209b418f8207039e079416b82b10c220e0430781df0c62121c3b7846d064e08f40da845d07e634320cec14b01261afc170800501b207b41ca95c3063e08f4193829f061a0c3c02681e505620bec192829108f60ab423683f3033a15dc5a8419d872a11b495a819d058e077c65941ed80ca081a0efc6bf096210844198263283101962e5814b00ca05a611e8013800a004c06c406582960c7c18782b1000a0364026832505f607c403285d5055a0c9c2fc888a829700141304013aad2004a080c5f12b82040206cc02904b10066a8d8018806313f406c4005860e001200ac093012a014a002c325029600148de81f1061a0bec18780152b5a4834b9381df02d200c4101823106760892018c2332a4222dc453918103ee09a4018829106f654c20b4c28304f641cc27381ec800b05a403480050649077e13e82af049a1d6412941698dba0bec1a5830d061e052c0b481ef054609f4141827b08f60c845948a6d09622c2c93c93fb03ae571c4b381ed16b209e20b4c2fb061e052c0b490af050e0abca90886b116e093492195c72312094a0b4c3250dba0bec1a5830f029605a41458293052207dc10195c706420a941a984b1016a49e44b3820d0ace077c2a68b2e82d30c3417d814b0dba05a41908227040611ec1388343044a571c19887030d790d0e8c484e110be0d0c48086e10c0d09c619082fb029622dc8cf924311820d8438182312b8e462411241698dba0bec1a5830d061e052c58582c714da2ca40b4847b04e2259c00a4347800e54c21a1c051006611ec9528072867f4c9490b86da86771c0c34d4335832e03ea124c13f1f423f8c846830d101e4182120c3bf0e521bfc12040d1aa420c848cf88c1031d001e09288a9115621f443380d1000e092203bc1872c7d000600080768663000422d432980023dc2193c0011e5d071e00081c6864b00047aa43238002387218fc0011e410c660008f2a85a7000479342c180023ca215fc0011c290ace0008f24856300047ad42af80023d22156c0011e9d0a960008e208547000479e429f80023892143c0011c3d0a0e0008f3a84fb000479f427b8002386213cc0011e8509c60008f3884df0004704426d80023dba134c0011e4509860008f7284b300047b3425380023d62126c0011eb908f60008f36846300047a8422780023cca112c0011e9508360008e26840f00047b642038002386a0fbc0011c5107be0008f3083db00047a041e580023d120efc0011c45075e0008f46839f00046d041cd80023d920b3c42502cd04261c2833d021107263828440838701a409fc69d027d03063918565072203020dfc771109a0f0a0d0c11508ce4ae20c8cb6516e215bc5b341658f86057c5c18b9116822b1c4418afc82bf057c5c4857b1589057e2b8856f1595053e2fe888a829700047b0413f80c6443a03cc0791189048e00d800f01ed046e0ee97031d8903e6055833728625424a1280ad2512189c1b593b7057a19a2031c00501f2046c85b851f00023d5485b8dc5218e0ca436e84f50246018c769412380023d5485b958b0dba596c94e966d216a048c85f927124fa4de486594ab218619446ac412380023d5485b8dc506521d1401d8ed28237000407c81d31d3200040e983071ee103e60028e631d1a0c1c70740dd80c25b644ba807f12ce13cca6781190ac6573c252914f0e461cc43ca88452d060bf43ed409f8a9a42249b540638b76018a04ec11b0a41018e02a96d9253a00ec17d87450f320d2422c80f9010d013e94e927100aa4e1c01d809328ce46f410981d1010e1e6416d82df0ba500160278351013e048c0029133253a018c83a84b510d60a4c31890a316320ce416e82c526fe0f745ab8b6b168a104c0d08f0680c7048c002910d1be644cc6f7809d007e053c26d84f521ee018c80a90a280c7193c1694005800a018c885908d10d6164c8304063800a048c02a83510dba4a743cc96d92c660d2406e83510dba0154b6c9271012a027409f82e10296574436c85210a3e2eb408d85e1051213fc18888030d1a2e1c2088baf02ba519c0bb87490c3e2d6c402806282971b741a8813f253a0154b6c8349050a0eac3cc8ba5163a1b6c5cf82310cee31645a4413fa53a0154b6c8349050a1e6436a8521174a2c745cf811b0cee3c1206ed29d04fe0ecc1df80552db249c404a803f061a0a94016830b027e0b8436a826d02160f3406e946702d63194492413f854a05d4298810b01821b8c9649644800b0be417a812305f602747758ec31e0a4a7418e863105260d7446188c1114a24048c080051db600241bd93051d3e17ac76f412380023dc40008f6f02463d3c4358f45061a3a62091c001027d027e000804f013a027c7b88123027f0bec74c412380020d4436e8f4f069658ba04fc04f013a027c88680010dba01dc2818055220a4184091828b027e55d4846413f85f63baa091d29b1dd5027eac5804e813b0d4436e809d013e048c06796892219048e00087030a42) (q (ReplayFast.packedGroup 6 0x2f1c6658cc9020a18144918921110a226c0fd81c7195e0e748f08398827307543099659045e08b412481d50c2600042fa87f32cb204e402f941a849b4fec33342498c261482123d27d0b2508f61a8845f284d08c62908dd2845b570c34e42278e72067495c42258e6a02f445e420d8ea61f52103c2150501002600482468407025428986f302fa17da0fec06112ea533cb6c8119053904462a192ec80270e8c35f926d0a42147c05585c50b8e004c27e82450c6a187c36d883f1062001c31b84f680271afc28f850b0026235408841f78c9e357a0f7c1e32bed07b63b78c9483cf001413741e58cd659b4aeb41df812a07748729705111202b417287b683af4fe40268312800f0e8c2e285c70d7e166c188951b000d059e3fe81e302cd027e26e809e833b5ccc0ce41c3a8320e8a0ced569110e117c1a8819d0e6e1ccc39283b307620e9c29085f10a3e2354ad182cb0b5e101c25986692e8a1afc3ea8641018e015c702419d833a14820dbc4f12c39067630a83b10e66200c6fa845f0c2a185c1d883a706a212cc0c8cd3109ad00a68de802880d70e7c1164037805246f481980d11fc6019409f806906a20b3c01491bd01a210441f9830d006e29b48f1906105222c3a01bc06507e611ec5a88065059e03442088093030d00a61868028806b02cc01b95bb01a500a617d80d100ca06447d080291f8a400c80780112a1e0dec22888b710f6229c03581c31c7d00a683082fb211a3e840148065006a016618390b6806b00d41bd835100b239f414895311146467ca90910e83230bec068824900c9034600296612066019409f83070052443c85b82fb061a42340689060830b0eac2bf406f8d7e01ba053d633014e02342bf816b04fe00b20b8c47103750196049802f0d860d9c36d802f0d86024c002830f21aa0b843d985c706ce0c3424395d10a3e148417d84fd0d5a1a8c18386f702e2053c30f805f108a309c0324171800a00bc18790d5061a574428f86ad0a421b0c04982e10f660d9c93e90e3018e088c10e9318829f21748d6402f829e0c3c0b8802e813b1afc04e800482e30c3435f86c520ba438484290dd060e21ac857414f861e0014372814f2cc2209c86d90270a3e13f4ae3958b061a061482e414f8dca00bc290958b061e0c3435f86c5029e172c39e8307215e41748708e6b02e242120a7c0050dca00bc28f84fd2b8e562c187830d0d7e436c0b4814f237a417481381859cd6434c20a90d682d350bc401816788e202b20a7c51f09fa15042908167034e088c93e90e30dae053a0b3c0050a3e13f42a085210d7e1b14183809b001e1b5c8d680a92c66023493e821d21c6053e68d8f9b0a6e435a0a5d043209241148258d692055036626c85e50a4100be372830f005d01c6030807080cb15fc02e81e9069202b2017c02f05f60c1c85790850126001417085c51fb21dbc86d830d0a42147c2fc806524fa185481390d7036e4e547cd804123721bac0c190d31232539c86e958b1cd5019682e90db0e6a1c8c90390e30db6072432390e10d46197a017c307012600141708065061e013c87080d905f64214735830d20ba14840a7882721b600bc11990af052207248c290e321ba052c36d414fa04e172418385cb0c1e42bc39e84b108ba1c145b7402f861e409c290802f0b920c1c30785dd0c1212c499a87d708ba435c3a98190805f0014290882721b60014a8d8f9b204e0c3482e804f1cd6053c056915b060e42bc1a4851f05225d1ca61802e829f0014186905d210a08cc0278e6b21c2076c0b78307013642bc00786d9052207248d6857f230a438c9c5828521ba20ec35b414ba4fa372422b8634809f00149379387060e0bec02a929d009e16ec0b7885c81b30014b3095c30b91028e86490b520b2431434d8e628123018c7474077800a0bec038d66709b1019618780050b1a17542cd809305c201942e485cb2b8649e40f083810c121cf425880a90dee09ac35384d680cb00142cd858d0baa522404982e1061a0a84b30951b2986372400386db0c6a0b1c32a90271f3600bea048e6a800f17542c694c30dd20b9c055858d0baa166ca448007002613f430f87cd1062594c39d40138a16235438c86690cbd001eae395a312ea0b1c30f87b5107620fc1f74005861e0ac4183830d064a00140098065053e0794017829106f6001ca9882fb055900160a586bf000a0b9c0b44005861e001406c80712b860ac411e806500260c3c00280d900e2570c06181a705f60c34183807703160dec04882bf0646080c059847b07e6059a048c06500260c3c00280d900e2570c06181a705f60c34183807706f600d404882c105a60a441a3409180ca062c009830f000a036403895c30186069c17d830d060e01dc1c1887722e24c1c1f982ac80ef030c049827b05660a8c13e8283024a061423d8091258a01da038c30f00260194061800501b206740f881df00e20c34183862f26de028c13d82b303ae0a8c13e81250575028e0f881e70186028c0c5837b1826053c5f08768829f07c49628153188611740fe86151889028e85782870632436c148855080e306740f881df03ce0c3c0a5801300ca030c17d830d060e073c0518153029e07b4143831921b6049403841ed83e2079c0c5837b0412132460941df861e019406181a6829f0a0c15981d7054609f40a782788147) (ReplayFast.packedGroup 6 0x1c0d6822501ce03c475b81491dee3c2476d812b102a301c36f8c0284530054002830703b606042cd807f12ea19ac28f852103a6142c30486150aaa3c0c7828edf1e1235a478541db800a0ccc0ed80ac8303221c1838ef7000a0c1c0c095c7060246b418e81cd05de074c101800683cf0d4422f418186a2079c22f818083cf0c1c6c74181800a017400d82ef0a4201fc1e1914f060a00e40f3927d0396128c0c081790a2617142e382210c6a1b6c8f487d70ea60fba0f3c00505de017403f914f060e221c0e683012b8e14840e980070c3e12941b5831d03ce080e7818ec71dbe3b0c5a3932283cf0c1c0efc8871ded073e00290392cc23bda0e0c0051f3e3a740ef8184831b4a8c83a41858382005400281a1000249e403282fb031a10440d383070962061c04d82e9001e06120d0c1a12a2d070600881c08343001400081df1395066e000819a830b073c0c283928337079c0d2418d800a000441380650822069c04d800f0dae02a4b7e805a80230054002801100aa089c000925b007615ac9f88203270e069c184819b03a622b405581a124f212a4224818d000a15ac45f82510a02150402a823d010e08a48d8815f170616145c8423d8ad605541f683e90b7208c623791448453001402a856b010e2b1c8d8815e8023001411382030ad600040038153002202a4007809b034e0c3c3d2830f0d5d00460038011025600040fbc1291ef9004600885210ad6150400081530451078e00a8d6508960d9c1064011800a080c11382310136003c8d685210bc2016c307856b03ee545c000815300220c1c3c14011800a0b7c0f1800109620c4c0f08065271608b40088f94847715b45e54231840600040d3856b02a615042908229958a089c2f28229060600042b585e50c1e15040a980d5045a482c1f3822f82be2b1a116cac904572b041ac8aba8453183c000856b02a608a456592450a3d08a6000856b02a615bc56341f7800207da113c001040606940d1856b0a82349c56f42038ad6079c0fdc1df000907de2b5939a83cf07340e380050002439496783ff2c21071e00281e703ee071c1a283410b86077402d8203022a3c540c08431081107de00281dd0159079e1ca910c839b07340ead5e30009073600285c303ba006c0c080ad06565b1401c41c7905a00120ddc303093d06d6002859b000214840f09270800b001419441ab89ea001a0b6c5fb0b1d053606391fb037505062a68be682731d4c3ce4105adb20d5c8d640dd88d605dc0f440af89e659a204ad27900fe0cdc29080ad2b32179c4b440938a46259cafa950912ea533c06e8c230e6205a2048c465081d01ae361805b812a0b82003c0071c1d012e3f081f6807310240ed84690159001e00387471cc5001e746830d000e3942018c54d158d001e74681e700ca01ac0039661237a08cc0258e3700b638ba003c35103ce01ac0188e83006e0b3c01c80650486390c23d80af012649e4290851f09b63a2408280070a6e38bca8d80411c6e1bac0b18e74800f0b3c20880910d7e4b1c20483a31aea12fc31786db000e04f441f8e3707e6342a082c0911aea35dc119841111fa23dc455848d230238dc74595c7002502be0328183031646e4717409380ca10442588e8304660b3c0f38093012235d41d186bf0baa163430f8487072a07842df85dd07020aa471b8975036a1bdc1f9848d0a161b6c68686a70d56239c3de868f08521912035c2fb1cad00c60328411006e067401880910d7e1754ab494892b4618240098e36806302440ae80370baa1634304803080b70dec0c483f3091a5be2029c50b0053025403089750bca178426c92ff2d59001600280528003000402995c3000200140e64001ab8604141168095000205f40b34001845a000411e90b7045a443c9bc8e7d00b600a4148906080b75c9411680010c1a502c2e081d5038e144c6189659020a4434371805b0db6111c2248c4d035601140a080fd0036506a02dc22d000218340ea823d05ea456c03595d8805308b400081d50c1a17d42ad855900b6060c0578139076e05342d085a31dd612f40b68029222d05360c1822d0002075430682288273016c0a6822d0002075430685f50ab6596411e81c704ca04e20a6c183045a000430681d5029a08a2057c1d50c1a596411e81c726f25d1c057814d07c608aa02dc22d0002075430685f50ab6502c2e08c312cb208f49bc81c7020a07c42e581fb00b65d1c2a480ae83f71c1488c80291de9016e2b58ca319ca30d467c81fb19ee111c65882270c0a016c4918cbb12b6155c21a939d07521f5c67a878d241d089e408881919ea33143a9864a83f7202ca4b823a838f08b40e380010c1a08c20e3c733020a08b41d887fd076a0754a6d8227235504163098521038e0414196910c838f041422f8351076204e2082c22d049204140004139845a07548ad83492bb1041609c81d50c2659642ac81050b2e08ba057c0af0785041611e81390ab215ac12482470c2620149bc81d503e2172c08281fb0b4e0b1c28490e919a632746658cc90c0a248c490895b113650ec1ce83a1038d07ee0ea86132cb204e40fd85a1045d07ee11e8249048e07ec09c81050c2616f40a6855b03aa596419e95d883f7443401484a10621041611e81390ab215ac124824703aa184c402937903e2172c2cf87930b46169c16390e9193a))))) (q (q (q (ReplayFast.packedGroup 6 0x437c17682ff1fe641d440b90a280a7437c7da81891fe5011e783800520fa011c098851f0a4215ac03f81d3014a014c83e8161ab8e3b7a052c1611b1e0054002835120fa117c0238001026215ac290851f014a07bc93c84870ffa002c177809127e201fc1e1914f060a073c38c87d723e658043c741cf800206a4abb856b039e27dc78541cf835255dc9c083e7082e3b6a0b0c005098241f4098851f0ad6074c285414b800a01844ba9443011a06ec08c914c808f41f409880472b8e052c76f8f03000a002c0e98007298a241c48e8eb72cf63aa20a5c00503a6001c098907d008e363c1a8845f0602571c177807f03b64cfc25182bd06d60c741014047800a41f428f81310ad6074c285800520fa147c29081310ad6002c03095f512ea510c0dd84d90232475c99e8c23011a1c8c93e94f10f2e0c0400a800520fa14840058119011a086c93e87350e4601fc1a8845f2db2573c25182ef03a6008c323802d008e058407d920724b205340e741318262052c781907d02965ccc77b414ba0fa0c1c026813100160614896413183be0c1c83e8521000a077c176907d05fe01340059139026202a400780490606437c0a5906d213a3fb42288fac829755a40db4131800a005483e81df0a3e079c17f804d0b9601fc00581d3045255a446a88870b5e06042aa866b096a0b240a580571f7a3ff40989144845341f402682ff05da002c836909d1fda3eb448d897a83cf41f4ad1911e83bf077c77b907d0a3e13c476f41df9e12079c0ef907c83cf3c1400281d3098241f44758f0b000a074c373800683b7207c00241cf80ae3c620bcc005289e0d4422f85110002148493e8178823b00142ae811c814b0014113835108be07bc9f8807f015a02940e68d8f276d073600291ad00fe002c1d782bd05360dac0d491770245025600295090129072e002807f00160cdc94380ad00ba1bf20ddc0052c02189c02dc85300b506de026800b0375064e14a8b1883030eb4975417b825640ca068c9750009002e068800b1dd5034600580d1221903c61c283348063081456d400b801600c407888872265002e0ed80f100621484002866f03a6001c2fc86090c2a44b489d817922721c0437387e121ee06dc08e89750c9a152c0d7800b29b105e6002807f2a120cdc05695990cd21cbc36395be81bb16bc0634031806203c488f40a5800a074c3a8925506d5028600284310071024e050809317a21a2460140a198122f4c33b8c04812719c433e8bce8063001405081cd03b203c40bc803100c2024c27980a52e2e1cb426c40a5800a00c40308975288603c40ec81cd014205e404984f3014a1364adb972d2c021cbc386805b01ba1c840e9800702f6013418182ff02a61f6c1cd80852d76437c5eb8bdd08362fca052c00503b20284afa80f1039a024c2b184cb0e461cd405280968127001403f94cf2c3a5c5c2b180932d9500c600280a103a600c40bd804d24fa054a0bdc0f11e0d00c60e680f1030201347878005039a02840bd8181009a3adc0e98007025619440188ede83030014050817b03a6001c0c0812b03ed060600281cd0142079c0e980f10a3e142c32881d903b601fc0c087950a8208ba0c0cdf3078505ee00281cb09f505e600280a103b2076c03f81d32a120cdc13a81e7094a499c11240a1800a07340508337015a072c0a440a5800a01849a1937509b102860e6818103b6200407881e7014244ec0028015039a076407881db03a6147c29087510c3e51a40e58221003602b40bd81790656092c052914f248a1c742c3814c814b001403f82fd2b0a192406383ed267d028600281cf0452029407881cd03b620040c081e703a6001c0c9823d0142187c82692390ca23c3c3f08d53180204ac81740a1800a0ebc07884a301425a6c2a087d92d76346a11ec0f12271073e11481db039a200407881cf03e21eac30f9125278644a2114c0f12275064e00296610291029600281db03ce076403f83c31bee00140ec807f01e207340ed880103ce0f0c3b8872b0e3a474c0528db728d2072c3ea853f039e006c05680c729520cac24e82232d2a064a052c0a503b3001402e81d90151029600280f103b6079c03f91d30786379400287710eee076c0e6880101e2074c003812b0c0208a46fe80052bea1ddc27587e11ba201442a68497014908a66068bf5181e206ca588c10830300140c0897503a60896285851e830300140e581cd0293187c29040f1860a001411481cb03b207340ed81810a3e14842cd807f03a603c40ce95a30b32169430a85af0cd602fc1808149044a45dc11e93730daa1b5c3b3423d800a08a40e5852101e2147c2d285b103a601fc0ed8181039a18542d7859b2b4619ac180814903b208948bb823d033a0f0c1f1805b060e05bc61b8f0480d700142e3806a844b001400a81cd0b36148407886150aaa147c2d784d7044908f60c1830701f63192112c52101e218541838f0a82930ebc38e87270e2212bc16487d700ae053470340f1800a08a40e581cd0a42187c002822903b6060428f85210b3601fc0e9850b04d6510c078805b0aa60c1c26c848f0db60d8c28740f1800a147c0e981db0302142cafa826b05de00e411481cb03b207342cd807f0a264bfc26c971723ae158c252834d06020cbc1838005002a1c8c36086470a3e074c135807f0b364bfc361816905de) (ReplayFast.packedGroup 6 0x1dac387894b12b622bc9d9829904e62e9a0dfc0130ba205dc8dc8019110e03d49fc91af143a09dca8d818706bd06d62e8817704ee004c00c8521110e4fe4a8d8187063646f493c83170fb2098c0d080c727020ba20d0c5df0bce0b1c056401982ee004c034829f0ba216342ea850b0c120062080c10105cd004e009827c82db1f84159415b8a264d949b940138026030c2e88293030a05da009c247002605da050c4e10a6e05b2009c05109c2172cb8981a104f64e34430885f111a24049ea94e1036a1744061806908be09741378281050e0b4c050829f06762354113820b0026056cad441b58ba2221c14341a1ae2617440d095ad050d06862e880692d0106160fd8184820307441ae82d705ca02b204ec27906421b141ab404f83423b7c01e8055056200dc18382c30546090c9c391bd2a36013c0eb832305b60b7c01680e7065209e407180e12c8a06fca9585e10afa43c2027c09d04f2013c0da810083433b7c8de902b006e3b7c020809b0306001c14890f700ca11ec28f852109b617e49574059865a0c6201bd10d1dd6016401b8694828f0b6c0164135828e04d415640dd95d62ad456b405f81ba147a021d5170086235415e80ab061a0c2417980a106ca546c0c395a30a42147c30485af00b604c40638669062e414c205836116e22d4412d8267055642b2021c069061a010c18482f301420d94a8d951711aa5ccc09882bd029e148428f801b00be16942d885af122203f4063822f04ce08c2083c8d504c50286a8b8309034e0684186836306ce02840838bfd06d20cb4197436991aa04c406382308143545c17980a12a2e0c34184836086cf0c24186836591aa1f621b1d51705e60c240d380a103420c3413383618a42147c30a85af02620af43ec85cc86bf0ba418d41fd83e20cf41318b1083830cb418c8abe814f4d8c13c401583823eaa002c1fd0009002e0058005002a029a0a7c00b029e00120b4c169000901c600580710009024600a8090807300e4002435d80165844002416782ce001203bc00b00ed02be00580af00090906120800486af002c2bf8004805300a4002409d80160272051c00b01450d5600592d68027004c00241ed802a07b21a8c015090d05fe00a817e82fb00540be41b3802a06ca1a7c6510009046e08d80048213042400240678016019a04cc09900090316062800483c3002c0f04187802a061a0dcc00b03710d36b09800486971bac00240ef802a002c077434980161a621a3c0150aa90d16002800b002a1e821a1d36900090d063b28004811b0234002433d8016117219dc00b09a109de13b80048197002c06540b5801602d2067c00b019d005e00a80168673002c9c54337801630fa19ac3d300090cce0058c5c8663002c5ca432f8016247a196cc2700090cae00a876e865300541e84327802a0f3a192d46900090c8e3ab800486430e8c002431f802a5342105c00b04150c6e00590ae8633002c94043178016432a18ad57f00090c4e936800486235cac00240d580160352087c10f00090c1eb6c8004860b4fc4002430389860012180c52500090bfea67800485fb4ee400242ef801659a400242edabea0012170d61f00090b5e872800485a7002cb2d42cb801656cc00242c98f6a0012135c26b00090b1e00a837e858b4c6400242c3a53a0012160d66100090afea218004857b002ca9242bba9e20012159d2fb00090ac600a8368855f00541b342ad867a0012055c0ab00090aa69638004854b4b3c00242a3a4e2001202fc05f0009017602e80048543002c76c429f8016431a14ec00b219d0a6e00590c0852b002c81142938016430a145c00b21050a1e00590be8507002c6c342818016371213ec00b1f2909ee005901e84f3005417040e7802a039a13ac00b1f2d09c6005834884df002c7e9426d86720012134c3410009099600584aa84c7002c2584261801612ca12ec00b2189096600a825c84a7002c18b425180160c42126c00b0625092e005831a8493002c18a4247801642d211ec00b216508ee00582c4845f002c165422980160b0a02ac0550009089e00582c68407002c82d41e780164162016c015005902b60568004815302a400241dda35a00120e8c1dd000907360e8800480c3018400241cb97ee1d5465f81cb039a079c66b41ef8bc205bc42941e78ae2337a052c00b1792336c05286990e0621420f2c00b0962102c30c40938016001c0a986990125077e0f2800483b73c7c77484e71d99074e29995ea839f002c9fd824d219d072e0e58bcc839b16042ba8cd4839708ec5e441c387da1f02082c005002a04120dbc00500160ef402e857e82f3001402f89c482ef002c769417180160eac1db84b282630054002847302e202b207cc3c1077607a2052c12b02523dfa04ac0050016561c0e1405b800a1b1c02d407f8d7e10fc36d404d802a11940bb96290e75011e0028015299e5874a2189750aa62202018cae300622ae2005d07d009a002cb998005009a002c83e804702f2542444381ca809b001483e8047250e003c0bc81b680170014005907d008e0cdc05681af250e01242cd81792a1209d403f81d3000e3bf46cc8ee51d7a4edc27293371e1d002e002907d008e4a1c02e800f066e02b42cd817904ea002c1d383a9030203e404a9267053606dca658efd039a089a023d07d008e002c02683070606)) (q (ReplayFast.packedGroup 6 0x14840dd831f0c3e01340f780912a6a1c5441d96eb06bd024600c80130ba20bfc279807700e20afc03084d92b6e517c39080d10376148418f81ef03b21cbca178091022204bc3ed4091816e004c15f85d105fe13cc00c806109b2517c3868069002e089c1428049060e03441769177236e03ec06a834917e2097203bc0130ba201dc29095c7057e034403085e50f02036203bc5d10026147c0248019029601a400b95c7044e02dc068806104160a1c0bb80772a36211c06a81530149012600c80b7002e004c03085d1060e0afc068806900020c9402495c724fa147c29081bb044e02640a6809f063e1b4c02b825c8093004c00c80b700920a742e880d1039a000415f82ed08be13cc057968b05fe148c1568317234a158c42382bb0436087409b80c71a360f8407d80d48093005c33780950092024204ac66f002e073a048c0170cde12d403482270032033c675407f85c600b200cc01300c217446738019016e034426c855306420a742e8801300c2006426c806919ce02dc05c80d10232158c00b8553064201fc0018227032603d203fc01300c217446738048803301a400b801300c217446738227016e02e41a680d105da117c048824904a2175400c942d012a01fc2228a2d0c3e0c4410d83ee8033005c009834d012209242ea85d10156018404e8251057e032c37a866100d2339c05b80b9060e034432386d905121d8c3aa809f022246dc21e80fb0031044642280c7062d027e2e8927d043a027a048c09101eb005c0f340918122019400982bf0de2174418f852101961984034801700c2339c11380b70172034407a864705121d8c3aa868d064a4acc0b7834902a603545f8829504ea082488e40f581ea004c03085d1060e0d34048830f0812019415f86f1063e005c314806919ce089c05b942d027a082c66c8cb701aa06e4020867e81eb004c2e8806119ce005c0f3863104b9024600980610ba2339c00b8049002e1744009834d03ae09340308ce7096a0afc378831f0dea01a405b80b9060e0344048834902a603d2048c5d10a420184192861b05760874048811101aa0c5c0f18d471a8503d625a8069044e073c5e740cb802601842e88ce7008e02de2e895a3002501260658202802f004c2e895a30092174400980b7002e02e407a861e802f005c00980d105ea045c2f28070816f174400b860f016e0bd408b40b78ba2005c93e801305da117c11c83210d7e02dc2838162822f004c1a28045022d058e009801705da117c11c83210d7e50b405b863f26c505363cf91a72aa228b41d58c3d0595045e07a8018802f005c04bc0130ba213cc28f85d0802f004c2e895a3002e02ac00980610ba20c1c15f80d100d2117c05c80970a261bc429084d92b9e04648eb933d0ac6307c08b8045070e4f0407e821715aa4954ba1931b1d820d5208bc06901ea054c08b40f581ea004a08bc01301a2174403084d9023202e499e834901aa2fbc5f68beb0ce2097204bc5d10026148404b80f58576545c0bb4097802e004c15f85d100c2034418f855309b21bd4a4e85210a3e01a405c834d05da117c05b81d9062a025c2e2817502de187c3c583892a2e03d43a89179003103d622f884524ca094a05bc5d100260c7c05c801301a20184046811300d25d0c08b80f50612006405b8544822f004c0688061011a044c0349743003201141d240f584860cec0d440b98172036606896fd063d02e615f80d100c21bc406c409f829a0c5a00bc01705e60a82039c4ed09d6447200cc0690a820d240a980d51589005e00985d105de13c406880710aa60c7c9ab8c230a41004e03485d10032089403480190ba205dc00991bd0086005c03982fb013d028e0b486cf0f6609e200dc01b0172023204fc0cf014501ce0348019044e005c0ef817700264fe418d951b030e0b4c10581b9197100662e8888700321384275823c80330124337801880bb05f40b340498a42174200cc17700320bec14f4019802e17440bb80132372060c9fc831b2a3646f403481b7030e091c13d81f304de0a2c0dc804900a204ac0b1860f1126098c19e890b17b6131c8dd91bf07da153c68583c5121e343a00bc5d102ee004c9fc831b2a3646f413b8019110e148400b80490ba20c84a4586bf0636117c93c833503c207b405687bd063a09ec137828b067a0b5408b4049848e09ec0f9829302c609ba00bc5d102ee0064290851f110e09dc00980412a3646f403481d7036a01cc00b801b00ba01243a8832d065e03f2024c5d100d2004c0bb91bd2a36010400c888704ee075c0da8073002e006c1a785210c3e02ac9fc845f0856012404f94c7055203f428983912819027e02e801b08be0d041e18303256e0abc60a401781520c1c00b404980e617440bb8019110e148400991bd036a187c13b81d70bf20104a8d80690fe201240548017ae86591400b80fc80931f7c2e888870092091c0f9809f052501ce0df85d102ee06d400c88870026546cb53853504ee075c28f84db2372060c9fc831b237a00cc23b80b5065a2fe404683030c5e12fc47e88e900e6207421340738ba205dc00c851f09b614d40198013237a4fe41968bf9110e5a9c13b81d72a3606d405a808d060618bc25f88ff10d246bc97682792372081c05686f10156117c1e183c5009214842ce80f5143a187c40282430cde061c36e831b00e6) (q (ReplayFast.packedGroup 6 0x1f438184ed0dba028c93e802f0166077c30b8edf012e1de47858f030097193c00c87e1009633cc69083e3011503a675b814d000600bc78240b3805e5c9c77b927d00c201f47818f051e161c0c2fd816c80fb00bc78480b301a23c14783927d06421754ab48a2d1e1604c42a9821b043a3bdc383877b018e356c60587bd027a15c403e40b39e1200bc783858d2ad201a2017c161005e3c0c00f95ad1dee363c1888f0724fa0c8428f85d51e16197c2fc80a129ce1a8c74f81af285a0c0415781bc805f3c2426095ad24fa3bdc1a781311e06145c785401f833a377408080e901660674b7387330e4a0e9c1b880ff0a42007c01781070002085c30d822304425c5c3cd8164820f0e9c1da8119158a04ac6be401f86e62d4c1b88b3f0826106c5b28b8b044620fc00f40ff82020674b7380e901660ecc1d883a71b1a148401182f3021203fc111843d04c9040607480b3033a5b9c1d983a700aa0ac4054803b007a066cb8b8b830202557c0d28ac502de027408380b916ee15e477b41078e4a0e9c3ce815f1bc5040602a80a9056203a4059819d2dce085c10a8523010603fa074c19d2be203a402a803d056103a60ce95f12dce0e9c1da837106ee03a408c80fd00823632074c19d2be246f46c640b3833a5b9c1b880b301d2572407d800f02d202a207fc45f170e040458a40e9833a5b9c1d383b506e257c456f80e9025e03246d340e980aa0ac41d980b300021ccc39c83250b92027401d819d2e2e02d4b738ef71dbe57c45c1854d1bf502ce1d3819d076a0ddc1b896e7016605540748da72be2032659f80c9158903a61d383b506ee0dc4b7380b32be22b7a066c6d704f102ce07d80ff023200f2045c17902210216011910c80a7045c55d404d8672084c0244023a146008c04291bd0582014c02690df1f6a3fcc40e80b32c8e223c43d9569019a1ae488f4085a08e022c02680030046437c01c847b010a03a408e810716a209341f980431fc213f42708b6281d3437ca8d8fb52a360764001847b0072062c09280e902660f941ef836115b503a655c8ac1049a0af44b38042810b0134011803901d2546c08b80850a82033456240e9a23e437c001847b025620740e08b5081170134001802321be00e400081852372022c0be92790fb2098c823847b05d203a488f812b158105f600094e509fa010a026c02300aa051c01d80a9060e026c158824d019e03bc026818502f605f41ab833904fe039c024417d9be60bf20bdc0f102830364024404d80aa02a401d8023049a033c077809b009a46f40ca808c809b0154054803b0046026c02682170a41015e2e78278809b0934067814700aa02a40d3816f02d609e412c802d2b6e013402482570196557c1f680572265008e18493f90282015401d80a9013629f40cc81850ff60234011832882830c24001814120ea0a4446a8887227601c425a818d22661c1c675416392ce44ea0a0c003061205041489074828305049fc8163223e3ed42a081291792045c0cf82c502d3086c2904163a7f203320a0d3f9019a4fe42a0830902f204241f480712b8e4fe488f81851f6a43dc896834f02520502082c05501e204120acc055028e032c01f81370151055e065851c82270f7412d810881df0eb4089810d0652012412780ee82a7085c04680872275012e3f0864f009620ac6b5413f83b202ac1e1410186b22d9205ac1ab05fd016602c81c70201016601b8001035255dc05a8ef700b204fc0a88c4924f20cf475b415180aa02a40a3933b05d6492202ccef7029a04ac00081a92aee05dc02c8eda829b000475b40b582a2000405a8ef7027e053413181a92aee49e40bd8ab8827f000402a813f002200f4183831904ca0f8c024415182a2054c02a8ea91db63c241f982e11d8d054e00081a92aee3bdc0a981771db63adc23d812b1779054e000811f035255dc0bb8edb00b23ada0a8c001035255dc77b817700c63b6c75b812b00b311ec02c414d87ca046202cc0011572016456d409383a2024a0a5c3ab075209c2067c03f019e02e4026414780aa07720a2c055007a051c0ee414380aa00f405481dd026f01345838006808f06ac023406980d2142a099c06902a104be0348156823301a40ac411780d2054a088c069045d0426034822880e301a4113400780e2001a026c04d000d01260248006811f023c00340f58266001a078c143000d036615a8006819f0ae400340838106001a065c4ff000d03160a2800681731404003406780ce001a01dc03b000d00f601e8006807f00fc003405580aa001a02fc05f0a4102de0f881e4815f076c00140a58ad6072a01ac1890069027e1b88108813303140d640978032074a04ac6bd0005024e000850c803702ec00d405d80ba0d1a048c771038500e601c81868117075c01b4089905e3542043c00103c101de273800280e30154044404d80aa022a024c055010d00a6ac5800680330a5c001401780c21362002c3e304c1000e009806100d2174405b80190092000c0ea80050a4213cc15f80d10bca00a41368070800b0014291400380ee012400c80b7002e004c0308307057e0344034804d023207a404b81190ac6000c39a87310e46211c113945f053a024c02b953523d61e7495980f10fb60cda026c013057e174417f84f30032018426c945f0e421cd4adb8071009202dc06882ed08be) (ReplayFast.packedGroup 6 0xc8c17a831302264fec02e8b111646204c58f406b886e098a021c0370022000400a804300f613f4402895100d611142dc406b900a00e403581a92aee02dc09885ec80d72014049806b026247a40634043806e004403d84fd000200540018805024a010c032826300e24feca8f407b8a3e00da036d7330191013621f8262802b032c062400180022014098807b011200540928099002200dc40280c7009a00141f28235019a006478284fd09f201b405740cd8196023a03dc0890132004401b8805016601ec6988128810f0064589407b900a04c4000c089002a049404c8011006e20143048001054a068c0438ae3009a0f9c03d4089802a049404c8011006e201421f8449019a182415281a315b62b8c40c882b15de2bac0838088819b20140088015087e0324060c0370322148200ac099002200dc4028263002a148430480c90321005601b8805002a03040c2813081830054402809904c6004463281ad0262021e01b86090c650056402809904c6004402f8036802300dc0048037100a03040088125002a043404382af0fae1d4c26b4087806e00540c28805021a021c00180c70a3e11548d8813306b2208c5904087806e201408e80c6803b148401b4015806e20140a44011818200dc4028011029200dc00f8805060a03340d49577016e005402a8147007a04740a880a901ae02f400e80870216092c3ec817b055a1dcc4fb410b80aa02a44028107043e1784348408780aa0c1c0a3801f04a60944138833906a20efc02494f30215007600e808681af01540548145025e021e0438252816f201400180b70299033615281c70002046c1ae40118182004406b80cd024605840a6800309062dba0b0c0030266120c0a64133806e20145b98809021a2dd2091c011100a11242228133247a460c07d8123075646bc09e809d041904ce40280370022035c26b844508661124182801f0ee6041c3d481670faa02ac3fc801d0eba1d6c1e1824901f60fa442b40cd806e20140868805006e047402a80a9028e0c1400f80cd018e04cc043c0870ba904ce134803d02be09240bd82fc819b201401b811d019a031a08ec03d003e1dc408e80b90285033602a80a9007a2014224844502661a442f080cd028e09e416f81b282bf1c7439387d482671d4c91e8c6c81af004406b88050c3e1a440948753247a4e048c1844908660eb407d8123011a14ac29f412f80aa00f40a2802d04fe0d5a06bc80502610046008880501ae000409840d7802220140988015854a068c00a40c9aa8a035c05640158a822b6c56f80d509065922008c0370a8220140648449088a04bc30f85cb054a004400a81a3296e2b6c57786cd10262baa097c805025e0354b2484830d222b6c5b4923d04022b02097c541171a2d9440c8b8481932014064861f025304a45ba8b7310162da2094c129176a20945ce4129901a20645cd40c980020a940d18aef15b6203457640c1806e201415e832d04c601340028331087e0f9c1f28111018204a406488050c3e03440018235054e0a443d590068253032400d9178824b0c3c17b808481931504402861f18560a9c3d5964901923df2060c805006e044402683e704c610fc15e82a513ee03040c281a28183201415e8037000a098c02683e707ca0444152832d066205c419993f9024603ec0948c6d01ee1d8406081248253201415e803704c601341f383e502224fe41968331024605c402281258c4602a40ee85e1013a092416f8278823b1e7c1f683eb00910316062803d000d0446098810d80ba0684290410780ba06842ea4099801200da00ec01d05c100060008098803b00741a141019dee04ac75b40ff84fe19fcb5a40e986520232069c10d0231034601e804881670f9c02640af959e2b2c4038acc81434fec11a409780ca104418682fb0ad6147c1358307015201f403893fb00d2014c0c096cd0696099402081f70455014e2b5951b1efa04a4029407d85f60774054803b0136002c077832102de0232033c10d00b70fb408c404d865a098201ac01f060e573c0544005865a0012004d569001200d40008055064a00a493e8131008e016c02680631e1100d60f88035237a00ba01ac1f1005e002418682fb0582000c93e8067000200d47f78fc91f9a3de47fb8129014207247ee8ff501a2571c2ea821d043601c4116403580120c3417d8065061e000c019800124fa04c403380231f623e247dc8f8f052208cc0e483f31f6e22cc18e82d1116e229c46d9531149653143c895c71f39008e27580330a6e04a4069803510fe0fcc455905505220deca5a87be8013019c78391bd0582012c01196bb05ee437c02b8033000613ac7da8ff320ea04a4148837b01a600243df4057858246f402a8147007602a40e682db05be015c0164077896a01c40e78b18809b01540548307028e00ec17d804d0135019e000911f24fa04c4033807d0052011c02d807680fb019c7f4911f1dee46f403282fb061a3ea484b850520d5019e160806680ef018c890405b8d7e016cba2406783e23bdc017806680970bcc011402f829a000c75b802f01d23c1403e870309da1b7401780b303be49f41a380af1dbe025c03b87790ef63b2402586171ded03a675b8003029a01f436e802f0166077c93e80a301d213b438180ff1dee01a41a781011dc254147744101812e34b43bd913081ff)))) (q (q (ReplayFast.packedGroup 6 0x5c01f8043002a07c40108067006a065c022807f0091011602a80a902f2011411d4067828e007c1c28067010203440bc823a81030154054830700fd00d601a802100aa02a41838011007a051c00b803f0086007c00a81f118da03c4033807fa4f25b32033c03d00aa028433f8241010500d6008803d0e3a0e3c01a80bb032e076408280f6806b004401f8055015200f400a81f101de49e4046402180aa02a4008803d028e005c01f801f08ee0be419184b500421c743e7838f2dd6051401380e3064e1e2c0444021802e00fc17c84b5028e09a402a8011007a010c00f801503e200841d683af01e20e140a180d118da06ac1668197047e0234307803d028e015400f817f0e7602f403f832a8043005c17c84b5028e09a419180550152004401e93f90086007c01a823b0f3a02d4024966d01021f0200bc2f1000200441c6824327f21044021801503e23bdc0108101002e13ac59e8ac3021e016c08c8b7d07d2021c0f540178002010c00a81f100224fe4010810100060e34121841108ee005c3378067021e016c08c82b700da07ac03dcb0d06b22d22036c003163e0d645d54067800219bc55e822d03d61acc5654017808600540f8801127f20084080803f04d602a400b96091e0a006455d808b008b49e40c04017808609ac054802100d2077400a8011071a011401f81f108ee043c03380d3029649e404681972bb61aec00b86f10dea09e409e88448043010c00893f91dee11dc01f838d008a007c00a81f100aa051c067817b00f601b418381ab01063c140478271029e0ce4097827f0c1e01242b2811501ce037c052860f004204b409c87ae811f01540548147003e03bc17e408380aa0c1c09f80a080db015403680a880f701540548147008a007c09b806dad4e576c93c80f880bf5484784403f8002005401f801080870004008801511aa00fe19e93f91e1500c65cc8b4300022ad410c866f048601c2008c031002a004403681f10a421854080801500da004401885210c2a07c408b85410b5a2b12018c0150022000c23d812500ca437a008c01503e2015403d8031024a004402f40318a3e032c2d6851f0196150402a80a9028e007c00a81771b1e00c42db81ff170e2b141ac8b07162900c602a80a90062147c0658ef7002a05dc183814703e211dc0d681a502de0be4190809d06725ad411681271d3d00c6018807b00aa051c183806d08ee010c01f8269269d00fe01f82488087024c2a0801503e2010c0d281a30b65010e01f8249028e0b7c191814704d2076401880930a8200fc03d8055015201b400f847705b6092c28f81ab0172562433584b504f2028c05f823f02ea21140169265010603b2018c03f00aa02a40a3806d002a07c423b839904920b7c125803110765bac02181a48063051c0368055015200fc049801503e2007c048824905be11dc04781a5034600c2047c323028e09a43b880550152007c164879507d61e2c25a808f035619ac11f80a681235ad4048409380da18540ab40898f9e1d9a01fc06d007e007c30a80cb02b21c74395854701d500fe000801503e201ec067808902ba00fc02a80a9028e007c2a08093059e08dc191802d02d605cc0558adf15b20354227848108f60fd4471895b01ca1dc40488141059102ae00a81f105e23192049c541002a07c403d80cf0112076401f8147014202ac049817703fe16b45628b8702aa0d641f48b14815701b402a80a9002a07c423b81ad02de05ac055803f00aa02a40a3801f089209640248091058e2112050c055060e0d5c19c80ff0091024e000854115be035403d805501520c1c00f801503e211dc492825f04b6096406c8ae523ae04fcaaf874d15c21dc455c94b710b22baa044c03f00aa02a4077808c80f70154036801503e211dc0c2860f060a07540d281a3006201ec2a0815515be0fa449280d480f7183c0ab406d802a0cf4092803980023c2a00ac099002a104475b8065208d008e8219039298a40aa00ac27b2066005429080231d6e411c18682fb007201ac30a90490066401c80990390522548459b88b70c62236c82294c52b8e40aa01cc0012d3e412a011c0010a4204ec75b9027002a1484035860f1b62007c0558313010a00e419086bf061a0aa481c90070522008c7e2813f0b8a546c0ec805307d23df419f9649269a19ea011c085061a401c148901320720c84055851f07e6008c5878f7d00e204241ee86b10082006c1f4942d027a03f2035c0012095005600a805500c63adc82482e10109017e042805d8076026c0d3804d80aa02a40a3803b01360b7c021c16f04f100560008055209640cc75b9279002300a403e400f875e0efc084400581960522000c0370012004401b8805022203044028037001e0444008807b09fa000400a800304c60014059804d06160282007c037002201ec27e8001002a20140078263000a53b40598125006e2014088823500323c12007c043006e004403d8001100a017402f806d0fb211240af800f0206006c30486910b5616d407d400f802a000c27e801f001e01146a081dd049201c49fd8b19026a2aec5888ad303fe0a3202fc07b006e201400885b90b5e0444094405d802200dc4028125010a09dc3ec805d00bd010e01b801100f613f4402895100d6010caa485b8808720140358037002201ec27e895100020054001804305f2) (ReplayFast.packedGroup 5 0xc00c93fb061a3c1200dc00b00e6000c9558867118e0d6a00bd5c7006d005601b801b002e0054783804b2b8e49e400f9075223e43dc20a912c803f00dc00490468037000489d4017806e3c1c025818d00ed005600080371e0e021413b804b002a44e4899913b20ea0b640d890f6802b00dc00081628023007c01b400f801601c49fd8b10801700dc00a81f10022010c01f800f00aa00f40548029002e11ec010800b2a3646e404282f3008e03bc1918145011a038407180db0c1e034411d83eb0afa0a6a005c01503e20044021800b001e005c23d803d00aa0a0c012802d00b2006a012c0270022003c01e800b004a0344018802b01ed00c6008800f004e00940a3827f002a07c401f800b0052005c23d802100aa02a401e801f03520b240a0824a80574dec6a64025807a03d4082402180aa49e403e8176802f003c02a80a9002200f40a3800b007e010c00a81f1002e019493c801b005a09fc04e8be3074a03d46c78104802f002c86f400f80160054001847b21be019476d400b802e008400580710006010c008801503e211dc00780450061003e00080170042002c038847700060d4c04a93fb082200fc00880c3001e01b455a867908de2c6c12a8788801f008400b800b00e211dc00a800306a64fec00893f9008607c40078249059e0b745878035045a043c02d400f8042000c00b800b27f601c400a8481082200fc00880c30fa2148459088350e965574591885b0f4625c4015400b80020084208803f0022030c3378025001e0be43e8804900622ad403687870015012601080250006010c008801503e211dc022c385088624940fa81ff0f4e034c116400bab8e010c01f9279069e11dc35a851f002a000c1a98011003e07c43ca82450d5a06dc36d811902b608b40ff81f9124a1e9c079800a806301ec0014025800219bc00a8021002e104401f8011018607c40bc81090f2a0e141f48045156a2af4095820503fe07e401880dd004a2bd2022c021002e05e408483e900220e1400a8411007e030c0f88acb025608140ff81f900622bac58280258c1e065c0c0400f802e00840078015000611e4240801127f2010c23b835304920b3c16e8049051e0a441ac8b5b06de0114116812b024207fc6dd8025109e23841fb404580020084001804906b211dc00a835305be0b6c33784110086004406181f1021e027c02d8045169101260008477002a0084001835305be0b7416d82cf0cde10440218011018607c45878035045a043c04f805b161a011655a806c806b008400a800308f20044061847703fe24942218449161a1d3c590400f801e1922010c02900aa02a41838011007a)) (q (ReplayFast.packedGroup 4 0x3401c400380120054032830d0006006c20893fb00e200340fe809900d50036006801c8013002400a4005800a00da000c00102a5007e02380368037221c01b4019805200da00bd27d006d004e93c80368023000478e400b80162d9a007c0012279003630a80368013003c0088017000200dc17d830d0982004c02880090066138481c904b200e404c93c82910466008c481890b114a22d400688692a622d2ca9080b10c5601d41bc862f20923df408f87e30642546c02092ed01f9005e0178036802300040088037001e13040098051002e3bdc6c78f0b258600cc4308953116a3c0ca6e835100b201a43e882f9061607b47638ec30d7e017a00bc001006e0bec18680650982004c00b912320d6425c2909279231217e488d8865111649dc7f482110831005e000803700660c340328953002e41e493c9070802f00dc00580512586219493b8867118e04ac2608013052251e418e80ad0a4206bc2fc820e801f00dc004800f00263b7c876902b061a04ac82f804f022e1504b8d8ac4801f018400b800f063a0afa007c001006e002400180191e160194186841104c6003a00cc0370032000c004801b1d6e40e4032830d05f649e41838097082201c480984091976014c0e2401b803201cc001801b1dee4474032830d20d618c403c818e8033) (q (ReplayFast.packedGroup 2 0x3c24190854d00de002a000c005000e00e4001801b0012026400c807d03aa00ec077809b001e00042ea4007810a0042002c099000a001c01c400f8006018c00740078006049401d805d0136001c06d8144800b000c00a801b0132001416f801d0bc209e200dc00901510056001814680130154001c0030012) (ReplayFast.packedGroup 1 0x40098007000a0054001801b001200ec04282db00ae013407440079e0e001600480010006006400e800d0026005c00f807d069e3bdc0318f031dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34985 : (runProg 6 (evenMask 217) (s34985,get4 s34985 0) p34985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h86 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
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
  have good : Claims4 f s34985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3262,(R Z7396 u54 54),(R u1 Z3 1)⟩,⟨Z790,(R Z4176 u120 120),Z790,Z790⟩,⟨Z1482,Z5041,Z1482,Z1482⟩,⟨Z2454,(R Z6690 u54 54),Z2454,Z2454⟩⟩,⟨⟨Z182,Z3432,(R Z7570 u40 40),Z182⟩,⟨(R u91 Z977 91),Z4620,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z5177,Z1623,Z1623⟩,⟨Z2656,(R Z6861 u40 40),Z2656,Z2656⟩⟩,⟨⟨Z511,Z3642,(R Z7795 u54 54),Z511⟩,⟨(R u86 Z1134 86),(R (R Z4778 u8 8) u72 72),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1863,Z5542,Z1863,Z1863⟩,⟨Z2864,(R Z7021 u6 6),Z2864,Z2864⟩⟩,⟨⟨Z670,(R (R Z3976 u8 8) u72 72),Z670,Z670⟩,⟨Z1330,(R (R Z4867 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2236,(R Z6048 u6 6),Z2236,Z2236⟩,⟨Z3075,(R Z7199 u54 54),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3278,Z7429,(R u65 Z28 65)⟩,⟨Z816,Z4296,Z816,Z816⟩,⟨Z1513,Z5070,Z1513,Z1513⟩,⟨(R Z2487 u110 110),Z6739,(R Z2487 u110 110),(R Z2487 u110 110)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3472,(R (R Z7619 u46 46) u110 110),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1015,Z4688,Z1015,Z1015⟩,⟨Z1648,Z5201,Z1648,Z1648⟩,⟨Z2675,(R (R Z6914 u6 6) u54 54),Z2675,Z2675⟩⟩,⟨⟨Z570,Z3758,(R (R Z7821 u46 46) u110 110),Z570⟩,⟨Z1152,(R (R Z4797 u8 8) u72 72),Z1152,Z1152⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5746,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2932 121),(R (R Z7047 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z714,(R (R Z4016 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1365 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2258,(R (R Z6146 u46 46) u110 110),Z2258,Z2258⟩,⟨Z3105,(R (R (R Z7266 u40 40) u46 46) u110 110),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3309,Z7472,(R u65 Z66 65)⟩,⟨Z878,Z4460,Z878,Z878⟩,⟨Z1542,Z5115,Z1542,Z1542⟩,⟨(R Z2588 u98 98),Z6786,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z455,Z3545,(R Z7670 u54 54),Z455⟩,⟨Z1035,(R (R Z4740 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨(R u101 Z2732 101),(R (R Z6951 u6 6) u40 40),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z604,Z3822,Z7845,Z604⟩,⟨Z1190,(R (R Z4830 u8 8) u72 72),Z1190,Z1190⟩,⟨(R (R Z2165 u98 98) u110 110),Z5799,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨(R u57 Z2948 57),Z7086,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z737,Z4050,Z737,Z737⟩,⟨(R u91 Z1392 91),Z4914,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z6392 u54 54),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3171,Z7295,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R (R (R Z7540 u40 40) u46 46) u110 110),(R u65 Z127 65)⟩,⟨Z924,Z4544,Z924,Z924⟩,⟨(R u91 Z1580 91),Z5152,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z6822,Z2632,Z2632⟩⟩,⟨⟨Z491,Z3591,(R (R Z7721 u46 46) u110 110),Z491⟩,⟨(R u86 Z1073 86),(R (R Z4760 u8 8) u72 72),(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨(R u34 Z1822 34),Z5392,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2813,(R Z7004 u6 6),Z2813,Z2813⟩⟩,⟨⟨(R Z639 u5 5),Z3863,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4848 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2217,(R Z5853 u120 120),Z2217,Z2217⟩,⟨(R u121 Z2980 121),(R (R (R Z7146 u40 40) u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,⟨(R u91 Z1424 91),Z5003,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z6640,Z2412,Z2412⟩,⟨Z3219,(R Z7367 u54 54),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3266,Z7406,(R u1 Z10 1)⟩,⟨(R Z799 u8 8),Z4184,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1495,(R Z5047 u120 120),Z1495,Z1495⟩,⟨Z2466,(R Z6713 u6 6),Z2466,Z2466⟩⟩,⟨⟨(R Z189 u72 72),Z3439,(R Z7585 u54 54),(R Z189 u72 72)⟩,⟨Z985,Z4638,Z985,Z985⟩,⟨Z1629,Z5182,Z1629,Z1629⟩,⟨Z2660,(R (R Z6869 u46 46) u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u27 Z531 27),Z3649,(R (R (R Z7803 u40 40) u46 46) u110 110),(R u27 Z531 27)⟩,⟨(R u86 Z1138 86),(R (R Z4783 u8 8) u72 72),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z1867 u98 98),Z5599,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R (R Z7025 u6 6) u46 46) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z677,(R (R Z3984 u8 8) u72 72),Z677,Z677⟩,⟨Z1348,(R (R Z4873 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2242,(R Z6066 u6 6),Z2242,Z2242⟩,⟨Z3090,(R (R Z7209 u46 46) u110 110),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3282,Z7454,(R u65 Z32 65)⟩,⟨(R Z825 u72 72),Z4308,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1526 u22 22),Z5077,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2529 121),Z6744,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3493,(R Z7624 u54 54),(R (R Z348 u72 72) u103 103)⟩,⟨Z1021,Z4704,Z1021,Z1021⟩,⟨Z1652,Z5282,Z1652,Z1652⟩,⟨Z2682,(R (R (R Z6926 u6 6) u46 46) u110 110),Z2682,Z2682⟩⟩,⟨⟨Z580,Z3775,(R Z7830 u54 54),Z580⟩,⟨Z1175,(R (R Z4815 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u121 Z2096 121),Z5753,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),Z7056,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4026 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1379 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2262,(R Z6222 u54 54),Z2262,Z2262⟩,⟨(R u121 Z3132 121),(R (R Z7272 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3314 u120 120),(R (R Z7477 u46 46) u110 110),Z88⟩,⟨(R Z905 u22 22),Z4478,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u86 Z1546 86),Z5127,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2592 u98 98),Z6792,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z471,Z3563,(R (R Z7676 u46 46) u110 110),Z471⟩,⟨Z1039,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1039,Z1039⟩,⟨(R (R Z1788 u33 33) u39 39),Z5373,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2740 101),(R Z6966 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z608,Z3826,Z608,Z608⟩,⟨Z1196,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1196,Z1196⟩,⟨(R (R Z2169 u98 98) u110 110),(R Z5811 u120 120),(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨(R u57 Z2952 57),Z7096,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,⟨(R u27 Z1396 27),Z4943,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2325 u110 110),(R (R Z6510 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3186,(R (R Z7314 u46 46) u110 110),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z141,Z3359,(R Z7545 u40 40),Z141⟩,⟨(R u86 Z928 86),Z4572,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u91 Z1590 91),Z5159,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,Z6832,Z2644,Z2644⟩⟩,⟨⟨Z497,Z3603,(R Z7772 u40 40),Z497⟩,⟨(R u86 Z1122 86),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u34 Z1832 34),Z5403,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7008 u6 6),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3873,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u86 Z1238 86),(R (R Z4852 u8 8) u72 72),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2222,(R Z5865 u120 120),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7152 u46 46) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,Z4146,Z773,Z773⟩,⟨(R u91 Z1428 91),Z5022,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,(R (R Z6658 u46 46) u110 110),Z2420,Z2420⟩,⟨Z3236,(R (R Z7377 u46 46) u110 110),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3270,Z7416,(R u65 Z20 65)⟩,⟨(R Z803 u8 8),(R Z4240 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1500,Z5056,Z1500,Z1500⟩,⟨Z2470,(R Z6726 u6 6),Z2470,Z2470⟩⟩,⟨⟨(R Z193 u72 72),Z3446,(R Z7608 u40 40),(R Z193 u72 72)⟩,⟨Z1001,Z4652,Z1001,Z1001⟩,⟨Z1635,(R Z5188 u120 120),Z1635,Z1635⟩,⟨Z2664,(R (R Z6873 u46 46) u110 110),Z2664,Z2664⟩⟩,⟨⟨(R u91 Z548 91),Z3718,(R (R (R Z7807 u40 40) u46 46) u110 110),(R u91 Z548 91)⟩,⟨(R u86 Z1142 86),(R (R Z4788 u8 8) u72 72),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u101 Z1899 101),Z5674,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7029 u6 6),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z699,(R (R Z3998 u8 8) u72 72),Z699,Z699⟩,⟨Z1353,(R (R Z4880 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2248,(R Z6082 u6 6),Z2248,Z2248⟩,⟨Z3094,(R Z7230 u40 40),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3293,Z7460,(R u1 Z38 1)⟩,⟨(R Z829 u72 72),(R Z4408 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u86 Z1534 86),Z5082,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u34 Z2557 34),Z6760,(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨Z406,Z3512,(R Z7652 u40 40),Z406⟩,⟨Z1027,(R Z4720 u120 120),Z1027,Z1027⟩,⟨Z1656,(R Z5348 u120 120),Z1656,Z1656⟩,⟨Z2689,(R Z6931 u6 6),Z2689,Z2689⟩⟩,⟨⟨Z592,Z3786,(R (R Z7836 u46 46) u110 110),Z592⟩,⟨Z1181,(R (R Z4819 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2109 121),Z5774,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),Z7068,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z725,(R (R (R Z4034 u8 8) u72 72) u120 120),Z725,Z725⟩,⟨(R u91 Z1383 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2267,(R (R Z6328 u46 46) u110 110),Z2267,Z2267⟩,⟨(R u121 Z3142 121),(R (R Z7278 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,Z7485,(R u1 Z92 1)⟩,⟨Z911,Z4508,Z911,Z911⟩,⟨(R u27 Z1558 27),(R Z5134 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2606,(R (R Z6800 u46 46) u110 110),Z2606,Z2606⟩⟩,⟨⟨Z480,Z3569,Z7683,Z480⟩,⟨(R (R Z1063 u5 5) u22 22),(R (R Z4751 u8 8) u72 72),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z1811,(R Z5378 u120 120),Z1811,Z1811⟩,⟨Z2748,(R (R Z6974 u6 6) u40 40),Z2748,Z2748⟩⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,⟨Z1201,(R (R Z4838 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2193,Z5820,Z2193,Z2193⟩,⟨(R u57 Z2956 57),Z7103,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,⟨(R u27 Z1400 27),Z4947,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z6596,Z2392,Z2392⟩,⟨Z3199,(R Z7335 u40 40),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3386,(R (R Z7552 u46 46) u110 110),(R Z163 u8 8)⟩,⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5164,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,(R Z6848 u40 40),Z2648,Z2648⟩⟩,⟨⟨Z502,Z3616,(R Z7779 u54 54),Z502⟩,⟨(R u86 Z1126 86),(R (R Z4768 u8 8) u72 72),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1849,Z5409,Z1849,Z1849⟩,⟨Z2845,(R (R (R Z7013 u6 6) u40 40) u54 54),Z2845,Z2845⟩⟩,⟨⟨Z651,Z3879,Z651,Z651⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,(R Z5871 u120 120),Z2227,Z2227⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7160 u46 46) u54 54) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,⟨Z1447,Z5026,Z1447,Z1447⟩,⟨(R Z2430 u103 103),(R (R (R Z6663 u46 46) u54 54) u110 110),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3246,(R (R Z7384 u46 46) u110 110),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3274,Z7425,(R u65 Z24 65)⟩,⟨Z809,Z4280,Z809,Z809⟩,⟨Z1506,Z5064,Z1506,Z1506⟩,⟨Z2480,Z6734,Z2480,Z2480⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3458,Z7613,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1011,Z4668,Z1011,Z1011⟩,⟨Z1642,Z5192,Z1642,Z1642⟩,⟨Z2668,(R (R (R Z6895 u6 6) u46 46) u110 110),Z2668,Z2668⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R (R Z7816 u40 40) u54 54),(R u91 Z557 91)⟩,⟨(R u86 Z1146 86),(R (R Z4793 u8 8) u72 72),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5718,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2923 57),(R Z7033 u6 6),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z705,(R (R Z4006 u8 8) u72 72),Z705,Z705⟩,⟨Z1357,(R (R Z4886 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2254,(R (R Z6090 u6 6) u54 54),Z2254,Z2254⟩,⟨Z3100,(R Z7235 u54 54),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3300,(R (R Z7468 u46 46) u110 110),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u65 Z866 65),Z4436,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z5086,Z1538,Z1538⟩,⟨Z2574,Z6774,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3522,(R Z7662 u40 40),(R u65 Z434 65)⟩,⟨Z1031,(R (R Z4733 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5358,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u120 120),(R Z6941 u6 6),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z598,Z3799,(R (R (R Z7840 u46 46) u54 54) u110 110),Z598⟩,⟨Z1186,(R (R Z4826 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z2140 u46 46),Z5780,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u121 Z2944 121),Z7081,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,(R (R Z4042 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1388 91),Z4908,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2272,(R Z6340 u54 54),Z2272,Z2272⟩,⟨(R u121 Z3150 121),(R (R Z7282 u46 46) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R (R Z7506 u46 46) u110 110),(R u65 Z117 65)⟩,⟨Z918,Z4528,Z918,Z918⟩,⟨(R u27 Z1565 27),Z5139,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,(R Z6815 u54 54),Z2623,Z2623⟩⟩,⟨⟨Z485,Z3575,Z7714,Z485⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4756 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1817 u103 103),Z5384,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u86 Z2797 86),(R (R Z6979 u6 6) u54 54),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z616,Z3859,Z616,Z616⟩,⟨Z1219,(R (R Z4844 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2201,Z5831,Z2201,Z2201⟩,⟨(R u121 Z2976 121),Z7119,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,Z4124,Z761,Z761⟩,⟨(R u27 Z1404 27),(R Z4987 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6622 u40 40),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R Z3208 u110 110),(R (R Z7347 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3413,(R (R Z7556 u46 46) u110 110),(R Z167 u8 8)⟩,⟨(R u91 Z967 91),(R Z4608 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z5172,Z1614,Z1614⟩,⟨Z2652,Z6854,Z2652,Z2652⟩⟩,⟨⟨Z507,Z3633,(R (R Z7785 u46 46) u110 110),Z507⟩,⟨(R u86 Z1130 86),(R (R Z4774 u8 8) u72 72),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1853,(R Z5414 u120 120),Z1853,Z1853⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7017 u6 6),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z665,Z3883,Z665,Z665⟩,⟨Z1307,(R (R Z4863 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2232,(R Z6018 u54 54),Z2232,Z2232⟩,⟨Z3052,(R (R Z7182 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z783,Z4164,Z783,Z783⟩,⟨Z1470,(R Z5032 u120 120),Z1470,Z1470⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3257,Z7388,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,(R Z7403 u40 40),(R u1 Z5 1)⟩,⟨Z793,Z4178,Z793,Z793⟩,⟨Z1487,Z5042,Z1487,Z1487⟩,⟨(R Z2458 u46 46),Z6696,(R Z2458 u46 46),(R Z2458 u46 46)⟩⟩,⟨⟨Z183,Z3433,(R (R Z7572 u46 46) u110 110),Z183⟩,⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1626,(R Z5179 u120 120),Z1626,Z1626⟩,⟨Z2657,(R (R Z6863 u46 46) u110 110),Z2657,Z2657⟩⟩,⟨⟨Z512,Z3644,(R (R (R Z7797 u40 40) u46 46) u110 110),Z512⟩,⟨(R u86 Z1135 86),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1864,(R Z5555 u120 120),Z1864,Z1864⟩,⟨Z2866,(R (R (R Z7022 u6 6) u46 46) u110 110),Z2866,Z2866⟩⟩,⟨⟨Z671,(R (R Z3978 u8 8) u72 72),Z671,Z671⟩,⟨Z1331,(R (R Z4868 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2237,(R Z6050 u6 6),Z2237,Z2237⟩,⟨Z3076,Z7200,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3279,Z7430,(R u65 Z29 65)⟩,⟨Z819,(R Z4300 u120 120),Z819,Z819⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z6741,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3488,(R (R (R Z7620 u46 46) u54 54) u110 110),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨Z1649,(R Z5204 u120 120),Z1649,Z1649⟩,⟨Z2676,(R Z6920 u6 6),Z2676,Z2676⟩⟩,⟨⟨Z574,Z3760,(R (R Z7822 u46 46) u110 110),Z574⟩,⟨Z1158,(R (R Z4798 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z5747 u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z2933 121),Z7049,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z718,(R (R Z4020 u8 8) u72 72),Z718,Z718⟩,⟨(R u27 Z1371 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2259,(R Z6158 u54 54),Z2259,Z2259⟩,⟨(R u57 Z3106 57),(R Z7268 u40 40),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3311 u120 120),(R (R Z7474 u46 46) u110 110),(R u65 Z67 65)⟩,⟨Z883,Z4464,Z883,Z883⟩,⟨(R u86 Z1543 86),Z5116,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2589,(R (R Z6787 u46 46) u110 110),Z2589,Z2589⟩⟩,⟨⟨Z459,Z3546,(R (R Z7673 u46 46) u110 110),Z459⟩,⟨Z1036,(R (R Z4741 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1773,Z5367,Z1773,Z1773⟩,⟨(R u101 Z2734 101),(R (R (R Z6953 u6 6) u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z605,Z3823,(R Z7849 u54 54),Z605⟩,⟨Z1193,(R (R Z4831 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2166 u110 110),(R Z5803 u120 120),(R Z2166 u110 110),(R Z2166 u110 110)⟩,⟨(R u57 Z2949 57),Z7088,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,⟨(R u91 Z1393 91),Z4930,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z6470 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3179 u46 46) u54 54),Z7300,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R Z7541 u40 40),(R u65 Z129 65)⟩,⟨Z925,Z4548,Z925,Z925⟩,⟨(R u91 Z1584 91),(R Z5153 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R (R Z6823 u46 46) u110 110),Z2639,Z2639⟩⟩,⟨⟨Z492,Z3593,(R (R Z7722 u46 46) u110 110),Z492⟩,⟨Z1081,(R (R Z4761 u8 8) u72 72),Z1081,Z1081⟩,⟨Z1826,Z5394,Z1826,Z1826⟩,⟨Z2815,(R Z7005 u6 6),Z2815,Z2815⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3864,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u86 Z1228 86),(R (R Z4849 u8 8) u72 72),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2219,Z5854,Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z7148 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4138,Z770,Z770⟩,⟨(R u91 Z1425 91),Z5005,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,(R Z6642 u54 54),Z2414,Z2414⟩,⟨Z3220,(R (R (R Z7371 u40 40) u46 46) u110 110),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3267,(R Z7408 u54 54),(R u1 Z15 1)⟩,⟨Z800,Z4192,Z800,Z800⟩,⟨Z1496,(R Z5051 u120 120),Z1496,Z1496⟩,⟨Z2467,(R Z6722 u6 6),Z2467,Z2467⟩⟩,⟨⟨(R Z190 u72 72),Z3441,(R Z7597 u40 40),(R Z190 u72 72)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z1630,(R Z5183 u120 120),Z1630,Z1630⟩,⟨Z2661,(R (R Z6870 u46 46) u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z541 91),Z3651,(R (R (R Z7804 u40 40) u46 46) u110 110),(R u91 Z541 91)⟩,⟨(R u86 Z1139 86),(R (R Z4785 u8 8) u72 72),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z1868 u98 98),Z5654,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2881 u54 54),(R (R (R Z7026 u6 6) u46 46) u110 110),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z683,(R (R Z3986 u8 8) u72 72),Z683,Z683⟩,⟨Z1349,(R (R Z4874 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2243,(R (R Z6070 u6 6) u40 40),Z2243,Z2243⟩,⟨Z3091,(R Z7212 u54 54),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3283,(R (R Z7455 u46 46) u110 110),(R u65 Z33 65)⟩,⟨Z826,Z4312,Z826,Z826⟩,⟨Z1527,Z5078,Z1527,Z1527⟩,⟨(R u121 Z2532 121),Z6750,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3495,Z7628,(R (R Z349 u72 72) u103 103)⟩,⟨Z1022,Z4708,Z1022,Z1022⟩,⟨Z1653,Z5286,Z1653,Z1653⟩,⟨Z2683,(R Z6927 u6 6),Z2683,Z2683⟩⟩,⟨⟨Z583,Z3776,(R (R Z7833 u46 46) u110 110),Z583⟩,⟨Z1177,(R (R Z4816 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u121 Z2100 121),Z5760,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),Z7057,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4028 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1380 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2263,(R Z6224 u54 54),Z2263,Z2263⟩,⟨(R u121 Z3136 121),Z7273,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3315 u120 120),(R (R Z7478 u46 46) u110 110),(R u1 Z89 1)⟩,⟨(R Z906 u22 22),Z4480,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1549,Z5129,Z1549,Z1549⟩,⟨(R Z2593 u98 98),Z6795,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z472,Z3564,(R (R Z7677 u46 46) u110 110),Z472⟩,⟨Z1040,(R (R Z4748 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1799,Z5375,Z1799,Z1799⟩,⟨(R u101 Z2742 101),(R Z6967 u6 6),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,⟨Z1197,(R (R Z4835 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2170,(R Z5812 u120 120),Z2170,Z2170⟩,⟨(R u57 Z2953 57),Z7098,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z752,Z4096,Z752,Z752⟩,⟨(R u27 Z1397 27),Z4944,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R Z6570 u40 40),Z2382,Z2382⟩,⟨Z3188,Z7325,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z149,Z3382,(R (R Z7546 u46 46) u110 110),Z149⟩,⟨Z929,(R Z4576 u120 120),Z929,Z929⟩,⟨(R u91 Z1591 91),(R Z5161 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,(R (R Z6833 u46 46) u110 110),Z2645,Z2645⟩⟩,⟨⟨Z498,Z3613,(R Z7774 u40 40),Z498⟩,⟨(R u86 Z1123 86),(R (R Z4765 u8 8) u72 72),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u34 Z1833 34),(R Z5404 u120 120),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R (R (R Z7010 u6 6) u40 40) u46 46) u110 110),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z645,Z3874,Z645,Z645⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4853 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2223,Z5867,Z2223,Z2223⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7153,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z774,Z4150,Z774,Z774⟩,⟨(R u91 Z1429 91),Z5023,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R (R Z6660 u46 46) u110 110),Z2421,Z2421⟩,⟨Z3239,Z7378,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,(R (R Z7417 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z804,Z4242,Z804,Z804⟩,⟨Z1501,Z5060,Z1501,Z1501⟩,⟨Z2471,(R Z6729 u6 6),Z2471,Z2471⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3447,(R Z7610 u40 40),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1002,(R Z4660 u120 120),Z1002,Z1002⟩,⟨Z1636,(R Z5189 u120 120),Z1636,Z1636⟩,⟨Z2665,(R Z6875 u54 54),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z550 91),Z3722,(R Z7808 u40 40),(R u91 Z550 91)⟩,⟨(R u86 Z1143 86),(R (R Z4789 u8 8) u72 72),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u101 Z1901 101),Z5675,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),(R Z7030 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z700,(R (R Z4000 u8 8) u72 72),Z700,Z700⟩,⟨Z1354,(R (R Z4881 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2250,(R Z6084 u6 6),Z2250,Z2250⟩,⟨Z3095,Z7231,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3294,(R (R (R Z7462 u40 40) u46 46) u110 110),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u1 Z836 1),Z4412,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u86 Z1535 86),Z5083,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2563 u54 54),Z6762,(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R u1 Z411 1),Z3517,Z7653,(R u1 Z411 1)⟩,⟨Z1028,Z4724,Z1028,Z1028⟩,⟨Z1657,Z5352,Z1657,Z1657⟩,⟨Z2693,(R Z6934 u6 6),Z2693,Z2693⟩⟩,⟨⟨Z593,Z3787,(R (R (R Z7837 u46 46) u54 54) u110 110),Z593⟩,⟨Z1182,(R (R Z4820 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2112,(R Z5775 u120 120),Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7069,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,(R (R (R Z4036 u8 8) u72 72) u120 120),Z726,Z726⟩,⟨(R u91 Z1384 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2268,Z6332,Z2268,Z2268⟩,⟨(R u121 Z3143 121),(R (R Z7279 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R Z7487 u54 54),(R u1 Z101 1)⟩,⟨Z913,Z4512,Z913,Z913⟩,⟨(R u27 Z1559 27),Z5135,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2613,(R Z6803 u54 54),Z2613,Z2613⟩⟩,⟨⟨Z481,Z3570,(R (R Z7699 u46 46) u110 110),Z481⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R Z4752 u8 8) u72 72),(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R Z1812 u103 103),Z5379,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2784,(R (R (R Z6976 u6 6) u46 46) u110 110),Z2784,Z2784⟩⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,⟨Z1206,(R (R Z4840 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2194,Z5822,Z2194,Z2194⟩,⟨(R u121 Z2973 121),(R Z7110 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4116,Z758,Z758⟩,⟨(R u27 Z1401 27),(R Z4948 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R (R (R Z6606 u40 40) u46 46) u110 110),Z2401,Z2401⟩,⟨Z3202,(R (R Z7337 u46 46) u110 110),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3388,(R (R Z7553 u46 46) u110 110),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),Z4592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5165,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z6849,Z2649,Z2649⟩⟩,⟨⟨Z503,Z3619,(R (R Z7782 u46 46) u110 110),Z503⟩,⟨(R u86 Z1127 86),(R (R Z4770 u8 8) u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1850,Z5411,Z1850,Z1850⟩,⟨Z2847,(R (R Z7014 u6 6) u40 40),Z2847,Z2847⟩⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2229,(R Z5954 u6 6),Z2229,Z2229⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7161 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,⟨Z1455,Z5027,Z1455,Z1455⟩,⟨(R Z2432 u103 103),(R (R (R Z6664 u46 46) u54 54) u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3247,(R (R (R Z7385 u46 46) u54 54) u110 110),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3275,(R Z7426 u40 40),(R u65 Z25 65)⟩,⟨Z810,Z4284,Z810,Z810⟩,⟨Z1507,Z5065,Z1507,Z1507⟩,⟨Z2481,Z6735,Z2481,Z2481⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3460,Z7614,(R (R Z295 u72 72) u102 102)⟩,⟨Z1012,Z4676,Z1012,Z1012⟩,⟨Z1643,Z5197,Z1643,Z1643⟩,⟨Z2670,(R Z6897 u6 6),Z2670,Z2670⟩⟩,⟨⟨(R u91 Z558 91),Z3753,(R (R Z7818 u46 46) u110 110),(R u91 Z558 91)⟩,⟨(R u86 Z1147 86),(R (R Z4794 u8 8) u72 72),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5721 u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z7034 u6 6) u54 54),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z708,(R (R Z4008 u8 8) u72 72),Z708,Z708⟩,⟨Z1358,(R (R Z4887 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2255,(R (R Z6092 u6 6) u54 54),Z2255,Z2255⟩,⟨Z3101,(R (R Z7242 u46 46) u110 110),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3302,Z7469,(R u65 Z62 65)⟩,⟨(R u65 Z868 65),Z4448,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1539,Z5106,Z1539,Z1539⟩,⟨Z2578,(R Z6776 u54 54),Z2578,Z2578⟩⟩,⟨⟨(R u65 Z437 65),Z3524,(R Z7663 u40 40),(R u65 Z437 65)⟩,⟨Z1032,(R (R Z4735 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5359 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2698 u120 120),(R Z6942 u6 6),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z600,Z3800,(R (R (R Z7841 u46 46) u54 54) u110 110),Z600⟩,⟨Z1187,(R (R Z4827 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2147,(R Z5783 u120 120),Z2147,Z2147⟩,⟨(R u121 Z2945 121),Z7082,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z731,(R (R Z4044 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1389 91),Z4909,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2274,Z6375,Z2274,Z2274⟩,⟨Z3155,(R Z7284 u54 54),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R Z7509 u54 54),(R u65 Z118 65)⟩,⟨(R u86 Z920 86),Z4532,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u27 Z1566 27),Z5141,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,Z6816,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3578,(R (R Z7718 u46 46) u110 110),Z486⟩,⟨(R u86 Z1069 86),(R (R Z4757 u8 8) u72 72),(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨Z1818,(R Z5386 u120 120),Z1818,Z1818⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z6986 u6 6) u46 46) u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z617,Z3860,Z617,Z617⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2203,(R Z5832 u120 120),Z2203,Z2203⟩,⟨(R u121 Z2977 121),(R (R Z7122 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,Z4126,Z764,Z764⟩,⟨(R u91 Z1421 91),Z4991,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u39 39),(R Z6624 u40 40),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R Z3209 u110 110),(R Z7362 u40 40),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z175,Z3415,(R Z7558 u54 54),Z175⟩,⟨(R u91 Z970 91),Z4610,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,(R Z5174 u120 120),Z1620,Z1620⟩,⟨Z2653,(R Z6856 u40 40),Z2653,Z2653⟩⟩,⟨⟨Z508,Z3637,(R (R Z7786 u46 46) u110 110),Z508⟩,⟨(R u86 Z1131 86),(R (R Z4775 u8 8) u72 72),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1854,Z5523,Z1854,Z1854⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7018 u6 6),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z666,Z3884,Z666,Z666⟩,⟨Z1324,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1324,Z1324⟩,⟨Z2233,(R Z6030 u6 6),Z2233,Z2233⟩,⟨Z3069,Z7190,Z3069,Z3069⟩⟩,⟨⟨Z784,Z4168,Z784,Z784⟩,⟨Z1473,Z5033,Z1473,Z1473⟩,⟨Z2441,(R Z6678 u54 54),Z2441,Z2441⟩,⟨Z3258,(R Z7389 u54 54),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3264,Z7404,(R u1 Z6 1)⟩,⟨Z796,Z4180,Z796,Z796⟩,⟨Z1493,(R Z5043 u120 120),Z1493,Z1493⟩,⟨(R Z2460 u40 40),Z6698,(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨Z187,Z3434,(R (R Z7582 u46 46) u110 110),Z187⟩,⟨(R u91 Z980 91),Z4632,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1627,Z5180,Z1627,Z1627⟩,⟨Z2658,Z6865,Z2658,Z2658⟩⟩,⟨⟨(R u27 Z518 27),Z3645,(R Z7799 u40 40),(R u27 Z518 27)⟩,⟨(R u86 Z1136 86),(R (R Z4781 u8 8) u72 72),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R Z1865 u98 98),(R Z5577 u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2868,(R (R (R Z7023 u6 6) u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨Z672,(R (R Z3980 u8 8) u72 72),Z672,Z672⟩,⟨Z1345,(R (R Z4869 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2239,(R Z6052 u6 6),Z2239,Z2239⟩,⟨Z3077,Z7201,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3280,Z7437,(R u65 Z30 65)⟩,⟨Z822,Z4302,Z822,Z822⟩,⟨(R Z1521 u22 22),Z5072,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2516 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3489,(R (R Z7621 u46 46) u110 110),(R (R Z326 u5 5) u39 39)⟩,⟨Z1018,(R Z4696 u120 120),Z1018,Z1018⟩,⟨Z1650,Z5258,Z1650,Z1650⟩,⟨Z2677,(R Z6923 u6 6),Z2677,Z2677⟩⟩,⟨⟨Z576,Z3762,(R Z7824 u54 54),Z576⟩,⟨Z1164,(R (R Z4813 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u57 Z2067 57),(R Z5749 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),Z7054,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4022 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u27 Z1377 27),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2260,Z6174,Z2260,Z2260⟩,⟨(R u57 Z3112 57),(R Z7270 u40 40),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3312 u120 120),(R (R Z7475 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z898,Z4468,Z898,Z898⟩,⟨(R u86 Z1544 86),Z5120,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2590 u98 98),Z6788,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z460,Z3547,(R (R Z7674 u46 46) u110 110),Z460⟩,⟨Z1037,(R (R Z4742 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5369 u120 120),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2736 101),(R (R Z6956 u6 6) u54 54),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z606,Z3824,(R Z7850 u54 54),Z606⟩,⟨Z1194,(R (R Z4832 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2167 u98 98),Z5804,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2950 57),(R (R Z7089 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z742,Z4072,Z742,Z742⟩,⟨Z1394,Z4941,Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6472 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3180 u54 54),(R (R Z7301 u46 46) u110 110),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,(R (R Z7543 u40 40) u54 54),(R u65 Z130 65)⟩,⟨(R u86 Z926 86),Z4552,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u91 Z1585 91),Z5155,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2641,(R Z6826 u54 54),Z2641,Z2641⟩⟩,⟨⟨Z495,Z3596,(R Z7769 u40 40),Z495⟩,⟨Z1083,(R (R Z4762 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1827,(R Z5399 u120 120),Z1827,Z1827⟩,⟨Z2824,(R (R Z7006 u6 6) u54 54),Z2824,Z2824⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3866,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u86 Z1229 86),(R (R Z4850 u8 8) u72 72),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2220,(R Z5857 u120 120),Z2220,Z2220⟩,⟨(R u121 Z2982 121),(R (R Z7149 u40 40) u54 54),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,⟨(R u91 Z1426 91),(R Z5008 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R Z6644 u54 54),Z2415,Z2415⟩,⟨Z3233,(R Z7375 u40 40),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3268,Z7410,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z801 u8 8),Z4204,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1498,(R Z5053 u120 120),Z1498,Z1498⟩,⟨Z2468,(R Z6724 u6 6),Z2468,Z2468⟩⟩,⟨⟨Z191,Z3443,(R (R (R Z7606 u40 40) u46 46) u110 110),Z191⟩,⟨Z992,Z4644,Z992,Z992⟩,⟨Z1631,Z5184,Z1631,Z1631⟩,⟨Z2662,(R (R (R Z6871 u46 46) u54 54) u110 110),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z544 91),Z3708,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u110 110),(R u91 Z544 91)⟩,⟨(R u86 Z1140 86),(R (R Z4786 u8 8) u72 72),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z1870 u98 98),Z5657,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z7027 u6 6),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z3988 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1350,(R (R Z4875 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2244,(R (R (R Z6078 u6 6) u46 46) u110 110),Z2244,Z2244⟩,⟨Z3092,Z7213,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3284,Z7456,(R u65 Z34 65)⟩,⟨(R Z827 u72 72),Z4388,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u86 Z1528 86),Z5079,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2537,Z6752,Z2537,Z2537⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3509,Z7629,(R (R Z350 u72 72) u103 103)⟩,⟨Z1025,(R Z4712 u120 120),Z1025,Z1025⟩,⟨Z1654,Z5292,Z1654,Z1654⟩,⟨Z2687,(R Z6928 u6 6),Z2687,Z2687⟩⟩,⟨⟨Z588,Z3780,(R (R (R Z7834 u46 46) u54 54) u110 110),Z588⟩,⟨Z1178,(R (R Z4817 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u121 Z2102 121),Z5763,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),Z7061,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4030 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1381 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2264,Z6230,Z2264,Z2264⟩,⟨(R u121 Z3137 121),(R Z7275 u54 54),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3316 u120 120),(R Z7480 u54 54),(R u1 Z90 1)⟩,⟨(R Z909 u22 22),(R Z4500 u120 120),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1553,Z5131,Z1553,Z1553⟩,⟨Z2594,(R Z6798 u40 40),Z2594,Z2594⟩⟩,⟨⟨Z475,Z3566,(R Z7679 u54 54),Z475⟩,⟨Z1041,(R (R Z4749 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1800,Z5376,Z1800,Z1800⟩,⟨(R u101 Z2745 101),(R Z6970 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,⟨Z1198,(R (R Z4836 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2175,(R Z5813 u120 120),Z2175,Z2175⟩,⟨(R u57 Z2954 57),(R Z7099 u40 40),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z753,Z4104,Z753,Z753⟩,⟨(R u27 Z1398 27),Z4945,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R Z6578 u46 46) u110 110),Z2388,Z2388⟩,⟨Z3195,(R (R Z7326 u46 46) u110 110),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z161,Z3384,(R Z7549 u54 54),Z161⟩,⟨Z933,Z4578,Z933,Z933⟩,⟨(R u91 Z1592 91),Z5162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z6835,Z2646,Z2646⟩⟩,⟨⟨Z499,Z3614,(R (R Z7776 u46 46) u110 110),Z499⟩,⟨(R u86 Z1124 86),(R (R Z4766 u8 8) u72 72),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u34 Z1834 34),Z5405,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2831 u39 39),(R (R Z7011 u6 6) u40 40),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4854 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,(R Z5869 u120 120),Z2224,Z2224⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7158 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,⟨(R u91 Z1430 91),Z5024,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R (R (R Z6661 u46 46) u54 54) u110 110),Z2427,Z2427⟩,⟨Z3240,(R Z7380 u54 54),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3272,Z7419,(R u65 Z22 65)⟩,⟨Z806,Z4244,Z806,Z806⟩,⟨Z1503,Z5061,Z1503,Z1503⟩,⟨Z2478,Z6732,Z2478,Z2478⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3449,(R Z7611 u40 40),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1005,Z4662,Z1005,Z1005⟩,⟨Z1640,Z5190,Z1640,Z1640⟩,⟨Z2666,(R Z6878 u54 54),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z554 91),Z3729,(R Z7810 u40 40),(R u91 Z554 91)⟩,⟨(R u86 Z1144 86),(R (R Z4790 u8 8) u72 72),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u101 Z1902 101),Z5677,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2916 57),(R (R Z7031 u6 6) u54 54),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z702,(R (R Z4002 u8 8) u72 72),Z702,Z702⟩,⟨Z1355,(R (R Z4882 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2251,(R Z6086 u6 6),Z2251,Z2251⟩,⟨Z3096,(R (R Z7232 u46 46) u110 110),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3296,(R (R Z7465 u40 40) u54 54),(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z4424,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1536,(R Z5084 u120 120),Z1536,Z1536⟩,⟨Z2568,Z6772,Z2568,Z2568⟩⟩,⟨⟨(R u1 Z417 1),Z3519,(R (R Z7654 u46 46) u110 110),(R u1 Z417 1)⟩,⟨Z1029,Z4728,Z1029,Z1029⟩,⟨Z1658,Z5354,Z1658,Z1658⟩,⟨(R Z2694 u120 120),(R Z6939 u6 6),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z595,Z3793,(R (R Z7838 u46 46) u110 110),Z595⟩,⟨Z1183,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1183,Z1183⟩,⟨Z2117,Z5776,Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z7075,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z727,(R (R Z4038 u8 8) u72 72),Z727,Z727⟩,⟨(R u91 Z1385 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2269,Z6334,Z2269,Z2269⟩,⟨(R u121 Z3144 121),(R (R (R Z7280 u46 46) u54 54) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,(R (R Z7495 u46 46) u110 110),(R u65 Z115 65)⟩,⟨(R u86 Z914 86),Z4520,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u27 Z1560 27),Z5136,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,Z6811,Z2616,Z2616⟩⟩,⟨⟨Z482,Z3572,(R (R (R Z7706 u40 40) u46 46) u110 110),Z482⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R Z4754 u8 8) u72 72),(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R Z1813 u103 103),Z5382,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u86 Z2786 86),(R Z6977 u6 6),(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨Z614,Z3854,Z614,Z614⟩,⟨Z1208,(R (R Z4842 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2197,(R Z5828 u120 120),Z2197,Z2197⟩,⟨(R u121 Z2974 121),(R (R Z7112 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z759,Z4120,Z759,Z759⟩,⟨(R u27 Z1402 27),Z4980,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R (R Z6608 u40 40) u46 46) u110 110),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R Z3205 u110 110),Z7338,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z165,Z3390,(R (R (R Z7554 u46 46) u54 54) u110 110),Z165⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1603,Z5169,Z1603,Z1603⟩,⟨Z2650,(R (R Z6850 u46 46) u110 110),Z2650,Z2650⟩⟩,⟨⟨Z504,Z3620,(R (R Z7783 u46 46) u110 110),Z504⟩,⟨(R u86 Z1128 86),(R (R Z4771 u8 8) u72 72),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1851,(R Z5412 u120 120),Z1851,Z1851⟩,⟨Z2850,(R (R Z7015 u6 6) u40 40),Z2850,Z2850⟩⟩,⟨⟨Z657,Z3881,Z657,Z657⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4858 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2230,(R (R Z6006 u46 46) u110 110),Z2230,Z2230⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7162 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,⟨Z1468,Z5028,Z1468,Z1468⟩,⟨(R Z2433 u103 103),(R (R Z6670 u46 46) u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3251,(R (R Z7386 u46 46) u110 110),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3276,Z7427,(R u65 Z26 65)⟩,⟨Z813,Z4286,Z813,Z813⟩,⟨Z1510,Z5066,Z1510,Z1510⟩,⟨(R Z2483 u110 110),Z6736,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z300,Z3469,(R Z7615 u54 54),Z300⟩,⟨Z1013,(R Z4680 u120 120),Z1013,Z1013⟩,⟨Z1646,Z5198,Z1646,Z1646⟩,⟨Z2672,(R Z6910 u6 6),Z2672,Z2672⟩⟩,⟨⟨Z560,Z3754,(R (R Z7819 u46 46) u110 110),Z560⟩,⟨Z1148,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1148,Z1148⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5723,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2930 121),(R (R Z7035 u6 6) u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z709,(R (R Z4012 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1363 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2256,(R Z6094 u6 6),Z2256,Z2256⟩,⟨Z3102,(R (R Z7259 u46 46) u110 110),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3303,Z7470,(R u65 Z63 65)⟩,⟨(R u65 Z872 65),Z4452,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u86 Z1540 86),Z5108,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2580,Z6777,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z441 65),Z3525,(R Z7665 u40 40),(R u65 Z441 65)⟩,⟨Z1033,(R (R Z4738 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u34 Z1726 34),Z5363,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2699 u120 120),(R (R Z6943 u6 6) u54 54),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z602,Z3820,(R (R Z7842 u46 46) u110 110),Z602⟩,⟨Z1188,(R (R Z4828 u8 8) u72 72),Z1188,Z1188⟩,⟨Z2159,Z5789,Z2159,Z2159⟩,⟨Z2946,Z7083,Z2946,Z2946⟩⟩,⟨⟨Z732,(R (R Z4046 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1390 91),Z4910,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2275,(R (R Z6378 u46 46) u110 110),Z2275,Z2275⟩,⟨Z3158,(R Z7287 u54 54),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R (R Z7516 u46 46) u110 110),(R u65 Z125 65)⟩,⟨(R u86 Z921 86),Z4536,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u27 Z1571 27),Z5146,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2627,Z6820,Z2627,Z2627⟩⟩,⟨⟨Z488,Z3579,(R (R Z7719 u46 46) u110 110),Z488⟩,⟨(R u86 Z1070 86),(R (R Z4758 u8 8) u72 72),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨(R u34 Z1820 34),Z5387,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2806,(R Z6988 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4846 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2205,(R Z5834 u120 120),Z2205,Z2205⟩,⟨(R u121 Z2978 121),Z7124,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z765,Z4128,Z765,Z765⟩,⟨(R u91 Z1422 91),Z4993,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,(R (R Z6630 u46 46) u110 110),Z2409,Z2409⟩,⟨(R Z3210 u110 110),(R (R Z7364 u46 46) u110 110),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨Z176,Z3417,(R Z7564 u54 54),Z176⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5175,Z1621,Z1621⟩,⟨Z2654,(R (R (R Z6857 u40 40) u46 46) u110 110),Z2654,Z2654⟩⟩,⟨⟨Z509,Z3639,(R Z7788 u54 54),Z509⟩,⟨(R u86 Z1132 86),(R (R Z4776 u8 8) u72 72),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1861,Z5532,Z1861,Z1861⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7019 u6 6) u54 54),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z668,Z3885,Z668,Z668⟩,⟨Z1328,(R (R Z4865 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2234,(R Z6042 u6 6),Z2234,Z2234⟩,⟨Z3073,(R (R Z7196 u46 46) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z787,Z4172,Z787,Z787⟩,⟨Z1476,Z5035,Z1476,Z1476⟩,⟨Z2442,(R Z6680 u54 54),Z2442,Z2442⟩,⟨Z3259,(R Z7392 u54 54),Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3265,(R (R Z7405 u46 46) u110 110),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z4182,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1494,Z5046,Z1494,Z1494⟩,⟨(R (R Z2461 u40 40) u46 46),Z6700,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩⟩,⟨⟨(R Z188 u72 72),Z3437,Z7584,(R Z188 u72 72)⟩,⟨(R u91 Z982 91),(R Z4636 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,Z5181,Z1628,Z1628⟩,⟨Z2659,(R Z6866 u54 54),Z2659,Z2659⟩⟩,⟨⟨(R u27 Z522 27),Z3647,(R (R Z7800 u40 40) u54 54),(R u27 Z522 27)⟩,⟨(R u86 Z1137 86),(R (R Z4782 u8 8) u72 72),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z1866 u98 98),(R Z5583 u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2877,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u110 110),Z2877,Z2877⟩⟩,⟨⟨Z674,(R (R Z3982 u8 8) u72 72),Z674,Z674⟩,⟨Z1347,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1347,Z1347⟩,⟨Z2241,(R Z6056 u6 6),Z2241,Z2241⟩,⟨Z3089,Z7208,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3281,(R (R Z7438 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R Z824 u72 72),Z4304,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1524 u22 22),Z5076,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2525 121),Z6743,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z343,Z3491,Z7623,Z343⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨Z1651,Z5261,Z1651,Z1651⟩,⟨Z2681,(R Z6925 u6 6),Z2681,Z2681⟩⟩,⟨⟨Z578,Z3763,(R Z7827 u54 54),Z578⟩,⟨Z1173,(R (R Z4814 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u121 Z2093 121),Z5750,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7055,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4024 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1378 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,(R (R Z6210 u46 46) u110 110),Z2261,Z2261⟩,⟨(R u57 Z3118 57),(R Z7271 u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3313,(R (R (R Z7476 u46 46) u54 54) u110 110),(R Z87 u98 98)⟩,⟨(R Z904 u22 22),Z4472,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1545,Z5125,Z1545,Z1545⟩,⟨(R Z2591 u98 98),(R Z6790 u54 54),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z462,Z3550,(R (R (R Z7675 u46 46) u54 54) u110 110),Z462⟩,⟨Z1038,(R (R Z4743 u8 8) u72 72),Z1038,Z1038⟩,⟨(R (R Z1787 u33 33) u39 39),Z5370,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2738 101),(R (R (R Z6965 u6 6) u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z607,Z3825,Z7851,Z607⟩,⟨Z1195,(R (R Z4833 u8 8) u72 72),Z1195,Z1195⟩,⟨(R (R Z2168 u98 98) u110 110),Z5806,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z2951 57),Z7090,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,Z4080,Z749,Z749⟩,⟨(R u27 Z1395 27),Z4942,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6488,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3181 u46 46),Z7306,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨Z139,Z3357,(R Z7544 u40 40),Z139⟩,⟨(R u86 Z927 86),Z4568,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u91 Z1586 91),Z5158,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2642,Z6827,Z2642,Z2642⟩⟩,⟨⟨Z496,Z3598,(R (R (R Z7770 u40 40) u46 46) u110 110),Z496⟩,⟨Z1094,(R (R Z4763 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1828,Z5400,Z1828,Z1828⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7007 u6 6),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3868,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1232,(R (R Z4851 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2221,(R Z5863 u120 120),Z2221,Z2221⟩,⟨Z2998,(R Z7150 u40 40),Z2998,Z2998⟩⟩,⟨⟨Z772,Z4142,Z772,Z772⟩,⟨(R u91 Z1427 91),Z5021,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z6656 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3234,(R Z7376 u40 40),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3269,(R Z7415 u40 40),(R u65 Z19 65)⟩,⟨(R Z802 u8 8),(R Z4238 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1499,Z5055,Z1499,Z1499⟩,⟨Z2469,(R (R (R Z6725 u6 6) u46 46) u110 110),Z2469,Z2469⟩⟩,⟨⟨(R Z192 u72 72),Z3445,(R Z7607 u40 40),(R Z192 u72 72)⟩,⟨Z995,Z4648,Z995,Z995⟩,⟨Z1632,(R Z5187 u120 120),Z1632,Z1632⟩,⟨Z2663,(R (R Z6872 u46 46) u110 110),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z546 91),Z3716,(R (R (R Z7806 u40 40) u46 46) u110 110),(R u91 Z546 91)⟩,⟨(R u86 Z1141 86),(R (R Z4787 u8 8) u72 72),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1898 101),Z5660,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2884 u40 40),(R (R Z7028 u6 6) u54 54),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z698,(R (R Z3996 u8 8) u72 72),Z698,Z698⟩,⟨Z1352,(R (R Z4876 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2245,(R (R (R Z6080 u6 6) u46 46) u110 110),Z2245,Z2245⟩,⟨Z3093,(R (R Z7221 u46 46) u110 110),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3291,(R Z7458 u54 54),(R u1 Z37 1)⟩,⟨(R Z828 u72 72),Z4392,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u86 Z1531 86),Z5081,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2541,(R (R Z6758 u46 46) u110 110),Z2541,Z2541⟩⟩,⟨⟨(R Z352 u103 103),Z3510,(R (R Z7637 u46 46) u110 110),(R Z352 u103 103)⟩,⟨Z1026,(R Z4716 u120 120),Z1026,Z1026⟩,⟨Z1655,Z5342,Z1655,Z1655⟩,⟨Z2688,(R (R Z6929 u6 6) u54 54),Z2688,Z2688⟩⟩,⟨⟨Z589,Z3784,(R (R Z7835 u46 46) u110 110),Z589⟩,⟨Z1180,(R (R Z4818 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2106 121),(R Z5764 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z7062 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,(R (R Z4032 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1382 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2266,(R Z6318 u40 40),Z2266,Z2266⟩,⟨(R u121 Z3138 121),Z7276,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R Z7483 u54 54),(R u1 Z91 1)⟩,⟨(R u86 Z910 86),Z4504,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u27 Z1554 27),Z5132,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z6799,Z2600,Z2600⟩⟩,⟨⟨Z478,Z3568,(R Z7682 u54 54),Z478⟩,⟨Z1042,(R (R Z4750 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1801,Z5377,Z1801,Z1801⟩,⟨(R u101 Z2746 101),(R Z6973 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z611,Z3830,Z611,Z611⟩,⟨Z1199,(R (R Z4837 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2179,Z5816,Z2179,Z2179⟩,⟨(R u57 Z2955 57),(R (R Z7101 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z754,(R Z4108 u120 120),Z754,Z754⟩,⟨(R u27 Z1399 27),Z4946,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R Z6590 u54 54),Z2389,Z2389⟩,⟨Z3197,Z7328,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3385,Z7550,(R Z162 u8 8)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u91 Z1596 91),Z5163,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,Z6837,Z2647,Z2647⟩⟩,⟨⟨Z501,Z3615,Z7778,Z501⟩,⟨(R u86 Z1125 86),(R (R Z4767 u8 8) u72 72),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1838,(R Z5408 u120 120),Z1838,Z1838⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z7012 u6 6) u40 40),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z648,Z3876,Z648,Z648⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2226,(R Z5870 u120 120),Z2226,Z2226⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7159 u46 46) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,Z4154,Z776,Z776⟩,⟨Z1446,(R Z5025 u120 120),Z1446,Z1446⟩,⟨(R Z2429 u103 103),(R (R (R Z6662 u46 46) u54 54) u110 110),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3245,(R (R Z7383 u46 46) u110 110),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3273,Z7422,(R u65 Z23 65)⟩,⟨Z807,Z4278,Z807,Z807⟩,⟨Z1504,Z5062,Z1504,Z1504⟩,⟨Z2479,Z6733,Z2479,Z2479⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3456,(R (R Z7612 u46 46) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1008,Z4664,Z1008,Z1008⟩,⟨Z1641,Z5191,Z1641,Z1641⟩,⟨Z2667,(R Z6889 u6 6),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R (R Z7812 u40 40) u54 54),(R u91 Z555 91)⟩,⟨(R u86 Z1145 86),(R (R Z4791 u8 8) u72 72),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u101 Z1903 101),(R Z5713 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),(R Z7032 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z703,(R (R Z4004 u8 8) u72 72),Z703,Z703⟩,⟨Z1356,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1356,Z1356⟩,⟨Z2253,(R Z6088 u6 6),Z2253,Z2253⟩,⟨Z3099,Z7234,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3297,(R Z7467 u40 40),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u65 Z862 65),Z4428,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u86 Z1537 86),Z5085,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2571,(R (R Z6773 u46 46) u110 110),Z2571,Z2571⟩⟩,⟨⟨(R u1 Z424 1),Z3521,(R (R (R Z7661 u40 40) u46 46) u110 110),(R u1 Z424 1)⟩,⟨Z1030,Z4732,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5357,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2695 u120 120),(R (R (R Z6940 u6 6) u46 46) u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z596,Z3794,(R (R Z7839 u46 46) u110 110),Z596⟩,⟨Z1184,(R (R Z4824 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u34 Z2132 34),(R Z5779 u120 120),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2943 121),(R (R Z7076 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,(R (R Z4040 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1387 91),Z4904,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2270,(R Z6338 u54 54),Z2270,Z2270⟩,⟨(R u121 Z3149 121),(R (R Z7281 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3331,(R Z7504 u40 40),(R u65 Z116 65)⟩,⟨(R u86 Z916 86),Z4524,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u27 Z1564 27),Z5137,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2621,(R (R Z6812 u46 46) u110 110),Z2621,Z2621⟩⟩,⟨⟨Z484,Z3574,(R (R Z7712 u46 46) u110 110),Z484⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R Z4755 u8 8) u72 72),(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R Z1814 u103 103),Z5383,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u86 Z2788 86),(R Z6978 u6 6),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z615,Z3858,Z615,Z615⟩,⟨Z1210,(R (R Z4843 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2198,Z5829,Z2198,Z2198⟩,⟨(R u121 Z2975 121),Z7114,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,Z4122,Z760,Z760⟩,⟨(R u27 Z1403 27),Z4982,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6618 u40 40) u54 54),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3207 u110 110),Z7346,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3412,(R (R Z7555 u46 46) u110 110),(R Z166 u8 8)⟩,⟨(R u91 Z964 91),Z4604,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,Z5171,Z1606,Z1606⟩,⟨Z2651,Z6852,Z2651,Z2651⟩⟩,⟨⟨Z506,Z3632,(R (R (R Z7784 u46 46) u54 54) u110 110),Z506⟩,⟨(R u86 Z1129 86),(R (R Z4773 u8 8) u72 72),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1852,(R Z5413 u120 120),Z1852,Z1852⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R (R Z7016 u6 6) u46 46) u110 110),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4859 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2231,(R (R Z6008 u46 46) u110 110),Z2231,Z2231⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7168,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z781,Z4162,Z781,Z781⟩,⟨Z1469,Z5029,Z1469,Z1469⟩,⟨(R Z2434 u103 103),(R (R Z6672 u46 46) u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3252,(R (R Z7387 u46 46) u110 110),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3277,(R (R Z7428 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z815,Z4292,Z815,Z815⟩,⟨Z1512,Z5067,Z1512,Z1512⟩,⟨(R Z2484 u110 110),Z6737,(R Z2484 u110 110),(R Z2484 u110 110)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3470,(R (R Z7618 u46 46) u110 110),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1014,Z4684,Z1014,Z1014⟩,⟨Z1647,Z5199,Z1647,Z1647⟩,⟨Z2673,(R (R (R Z6911 u6 6) u46 46) u110 110),Z2673,Z2673⟩⟩,⟨⟨Z565,Z3756,(R (R (R Z7820 u46 46) u54 54) u110 110),Z565⟩,⟨Z1151,(R (R Z4796 u8 8) u72 72),Z1151,Z1151⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5724,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2931 121),(R Z7036 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,(R (R Z4014 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1364 27),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2257,(R Z6098 u6 6),Z2257,Z2257⟩,⟨Z3103,(R Z7265 u40 40),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3306,(R Z7471 u54 54),(R u65 Z64 65)⟩,⟨(R u65 Z875 65),(R Z4456 u120 120),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u86 Z1541 86),Z5113,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2585,(R Z6785 u40 40),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z450 65),Z3539,(R (R Z7667 u46 46) u110 110),(R u65 Z450 65)⟩,⟨Z1034,(R (R Z4739 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5364,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u101 Z2729 101),(R Z6945 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z603,Z3821,(R Z7843 u54 54),Z603⟩,⟨Z1189,(R (R Z4829 u8 8) u72 72),Z1189,Z1189⟩,⟨(R (R Z2164 u98 98) u110 110),Z5793,(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨(R u57 Z2947 57),Z7084,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z733,(R (R Z4048 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1391 91),Z4912,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R Z6390 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3162,(R Z7291 u54 54),Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R (R Z7533 u46 46) u110 110),(R u65 Z126 65)⟩,⟨(R u86 Z922 86),(R Z4540 u120 120),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u27 Z1572 27),Z5151,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2630,(R Z6821 u40 40),Z2630,Z2630⟩⟩,⟨⟨Z489,Z3589,(R (R (R Z7720 u46 46) u54 54) u110 110),Z489⟩,⟨(R u86 Z1072 86),(R (R Z4759 u8 8) u72 72),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨(R u34 Z1821 34),Z5390,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2811,(R (R (R Z7003 u6 6) u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4847 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2211,Z5846,Z2211,Z2211⟩,⟨(R u121 Z2979 121),(R (R Z7139 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4134,Z766,Z766⟩,⟨(R u91 Z1423 91),(R Z4998 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,Z6636,Z2411,Z2411⟩,⟨Z3211,Z7366,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z181,Z3418,(R Z7565 u54 54),Z181⟩,⟨(R u91 Z973 91),Z4616,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z5176,Z1622,Z1622⟩,⟨Z2655,(R Z6859 u40 40),Z2655,Z2655⟩⟩,⟨⟨Z510,Z3641,(R Z7791 u54 54),Z510⟩,⟨(R u86 Z1133 86),(R (R Z4777 u8 8) u72 72),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1862,(R Z5538 u120 120),Z1862,Z1862⟩,⟨(R Z2858 u103 103),(R Z7020 u6 6),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z669,Z3886,Z669,Z669⟩,⟨Z1329,(R (R Z4866 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2235,(R Z6046 u6 6),Z2235,Z2235⟩,⟨Z3074,Z7198,Z3074,Z3074⟩⟩,⟨⟨Z789,(R Z4174 u120 120),Z789,Z789⟩,⟨Z1481,Z5039,Z1481,Z1481⟩,⟨Z2445,Z6684,Z2445,Z2445⟩,⟨Z3260,Z7394,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34985 ok34985)
