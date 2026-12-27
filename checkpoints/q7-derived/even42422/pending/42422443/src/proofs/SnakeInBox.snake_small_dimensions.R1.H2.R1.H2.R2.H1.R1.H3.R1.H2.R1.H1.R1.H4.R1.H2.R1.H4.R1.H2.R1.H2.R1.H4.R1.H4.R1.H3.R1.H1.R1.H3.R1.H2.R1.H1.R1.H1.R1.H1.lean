import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19355 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 9150539916047970631720) (lf 3959808045) (lf 3959808045)) (lf 7315628109) (lf 70926084186161)) (node (node (lf 10403111059) (lf 1135001673426501676) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 8265096210403906191418) (lf 33538661720085) (lf 33538661720085)) (lf 118211594469526) (lf 17114816731)) (node (node (lf 51129505521691) (lf 8264898035527627112476) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 9371954913417183887446) (lf 35738221977629) (lf 35738221977629)) (lf 69825364418591) (lf 70926084087873)) (node (node (lf 123708011454623) (lf 8486511165991677591580) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 114361021104176) (lf 106115557171377) (lf 106115557171377)) (lf 1099008066820260004) (lf 3440955))) (node (node (node (lf 2483200005) (lf 963853892469833752) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 9297969755648862617644) (lf 103915728511141) (lf 103915728511141)) (lf 909391) (lf 1153054011731607728)) (node (node (lf 117108257235077) (lf 1135009370007896122) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 9372080998813587701818) (lf 516153) (lf 516153)) (lf 8120967241) (lf 139105067180253)) (node (node (lf 121506840682645) (lf 8855211860285916020764) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 96766150443016) (lf 139100906021021) (lf 139100906021021)) (lf 9371950412022486253726) (lf 141303956250817)) (node (node (lf 55528894341157) (lf 9372080982320913285148) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609417) (lf 120959567364166) (lf 15369609417) (lf 15369609417)) (lf 1007723) (lf 3162443))) (node (node (node (lf 891803995751907463) (lf 1080949681804935196) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 130854635831471) (lf 9371909854331165917228) (lf 130854635831471) (lf 130854635831471)) (lf 132506252353741) (lf 8121131061)) (node (node (lf 10671546503) (lf 1144031962425442390) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 9372081002112122585152) (lf 12416622761) (lf 12416622761)) (lf 14967070931) (lf 70927023726687)) (node (node (lf 88521357615255) (lf 7379508363183486566428) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 120956211920916) (lf 4362592315) (lf 4362592315)) (lf 6510223393) (lf 3326217)) (node (node (lf 8412526040113757855876) (lf 8855392005370522796062) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520135) (lf 140753327095916) (lf 127007083520135) (lf 127007083520135)) (lf 110016824881924623227781164) (lf 3211615))) (node (node (node (lf 1269899) (lf 1134993976845107230) (lf 1269899) (lf 1269899)) (node (lf 4362477609) (lf 9298239972726016966702) (lf 4362477609) (lf 4362477609)) (lf 6241820693) (lf 2039929)) (node (node (lf 1269787) (lf 9150548914451132366872) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 9372081006510169096264) (lf 137451705696443) (lf 137451705696443)) (lf 139103322218715) (lf 70927023841377)) (node (node (lf 53328528793625) (lf 8412616103305648078876) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 96767761055776) (lf 17114325167) (lf 17114325167)) (lf 1153045214564843680) (lf 3227941)) (node (node (lf 10920724715757726105608) (lf 6862972514117985091624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 8191345275000580702288) (lf 876635) (lf 876635)) (lf 110621361578709332567638062) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 1342130966965354530) (lf 9150548923247225389096) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1810637) (lf 141303419363565)) (node (node (lf 1220629) (lf 1008901983371526190) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9371900854828492554298) (lf 103916265447589) (lf 103916265447589)) (lf 8120885333) (lf 2072701)) (node (node (lf 33537319477269) (lf 9150341751067296202780) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 9298185957018279116896) (lf 68723839311901) (lf 68723839311901)) (lf 105785658228184424395685918) (lf 141304358969569)) (node (node (lf 123708011454617) (lf 9371954881531346681884) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 129754184122416) (lf 141300197728417) (lf 141300197728417)) (lf 1612345298024710182) (lf 3375425))) (node (node (node (lf 11074183301) (lf 1143997877564981272) (lf 11074183301) (lf 11074183301)) (node (lf 129754989985965) (lf 9150422824656682041388) (lf 129754989985965) (lf 129754989985965)) (lf 14966972615) (lf 1666398940121808978)) (node (node (lf 7822122132367603810436) (lf 963875882702389312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 9371846814931498893376) (lf 1515671) (lf 1515671)) (lf 12691792315561036808216) (lf 141304224653501)) (node (node (lf 990879889489084564) (lf 6862972507520915324956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115557073053) (lf 120955406614536) (lf 106115557073053) (lf 106115557073053)) (lf 70925010329693) (lf 9482770506747171700928)) (node (node (lf 99517413499043) (lf 9150341752166807830558) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369674957) (lf 140750776959046) (lf 15369674957) (lf 15369674957)) (lf 16040943843) (lf 3293515))) (node (node (node (lf 79791760605869319544422404) (lf 756691608145297438) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719405) (lf 9298276000423524368428) (lf 3288719405) (lf 3288719405)) (lf 1080987069898670284) (lf 7852564565)) (node (node (lf 1253401) (lf 1144037459983581280) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 9371900862525073948744) (lf 12953526425) (lf 12953526425)) (lf 16846119067) (lf 141304358887647)) (node (node (lf 122608365609119) (lf 7084387479601361141788) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 90170288537626) (lf 4228341791) (lf 4228341791)) (lf 141302345490653) (lf 3326223)) (node (node (lf 11342766243) (lf 8412724190796216795166) (lf 11342766243) (lf 11342766243)) (node (lf 1035941177416278150) (lf 114359544709146) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9298240007368016167116) (lf 3490145))) (node (node (node (lf 401417) (lf 954855489308098600) (lf 401417) (lf 401417)) (node (lf 106114751783085) (lf 8855274923874838855732) (lf 106114751783085) (lf 106114751783085)) (lf 16443482325) (lf 140754200461496)) (node (node (lf 10404369013426501156891) (lf 7822131141761518780444) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 9150593983432754987092) (lf 1548349) (lf 1548349)) (lf 139103322218653) (lf 70927023808577)) (node (node (lf 2214830105) (lf 9371846795140289593372) (lf 2214830105) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 129753110380576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15772459235) (lf 3162411)) (node (node (lf 92919941079177) (lf 9150368779262130241576) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925325) (lf 9445732879214366670928) (lf 1925325) (lf 1925325)) (lf 9372026984762366017710) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 7315267629) (lf 9298239969427482083368) (lf 7315267629) (lf 7315267629)) (lf 6376005711) (lf 141303419363505)) (node (node (lf 46732801155093) (lf 1144009972192886830) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 8486511182484352008250) (lf 103915996881045) (lf 103915996881045)) (lf 8120885321) (lf 68726792364093)) (node (node (lf 10478020867438799962132) (lf 6641602571436743295004) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 9372081019704308629600) (lf 68723570745373) (lf 68723570745373)) (lf 140202833862863) (lf 141304358772929)) (node (node (lf 1008911880453062808) (lf 9150620974244193681436) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 114361826410556) (lf 141300197630113) (lf 141300197630113)) (lf 130857387704518) (lf 3522881))) (node (node (node (lf 73735) (lf 783712106397941788) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 9371810775139363586092) (lf 7449485359) (lf 7449485359)) (lf 1712209) (lf 2056419)) (node (node (lf 7822230220957885309060) (lf 1135012668542779456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954029718) (lf 9150593972437638709312) (lf 104465954029718) (lf 104465954029718)) (lf 6241869851) (lf 139104127525053)) (node (node (lf 1302559) (lf 8412499009715336232988) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8781442887394336833544) (lf 139100905971885) (lf 139100905971885)) (lf 6510338081) (lf 9482761497348356702400)) (node (node (lf 99517145063557) (lf 9150359766565317345310) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358017413252) (lf 1802332) (lf 125358017413252) (lf 125358017413252)) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 110511187370117) (lf 837756401438113822) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688745) (lf 8264979110216524578862) (lf 62125695688745) (lf 62125695688745)) (lf 14698586323) (lf 16712114389)) (node (node (lf 88520954929289) (lf 1144050654123114616) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405299277976) (lf 8855446071655795523656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 999903581619609754) (lf 8412553052910864777244) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12953575611) (lf 114359544709146) (lf 12953575611) (lf 12953575611)) (lf 141302345490593) (lf 3195163)) (node (node (lf 11745419427) (lf 9150666011339979096094) (lf 11745419427) (lf 11745419427)) (node (lf 4899528713) (lf 96767761055776) (lf 4899528713) (lf 4899528713)) (lf 9298226494919463764140) (lf 3178861))) (node (node (node (lf 663601) (lf 783720902490964012) (lf 663601) (lf 663601)) (node (lf 132503030833321) (lf 9371846808334429126708) (lf 132503030833321) (lf 132503030833321)) (lf 1098999269653364884) (lf 8523849851)) (node (node (lf 6862900449933387776138) (lf 8855148809891132719132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 9150666041026793046100) (lf 68723839311931) (lf 68723839311931)) (lf 9298167940976811344028) (lf 70926889590881)) (node (node (lf 4362346521) (lf 9150539909450900865052) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 108862657576996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1876069) (lf 3309867)) (node (node (lf 101716168319113) (lf 8264979106917989695528) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 9445732885811436437596) (lf 1695883) (lf 1695883)) (lf 9372022478413690945710) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 6862999537914772619308) (lf 59926672416805) (lf 59926672416805)) (lf 7449731143) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 864793392365174842) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675520925860) (lf 9371954898024021098554) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8120967253) (lf 114852675792889672121417788)) (node (node (lf 121506840682651) (lf 7822194192156302082076) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399665309) (lf 9372081028500401651824) (lf 103916399665309) (lf 103916399665309)) (lf 8265145767599913156766) (lf 141304224686305)) (node (node (lf 15235080355) (lf 9298239962830412316700) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595480224) (lf 129754989428796) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7315742819) (lf 3227975))) (node (node (node (lf 11208302727) (lf 900805696709787676) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 9150539918246993887276) (lf 131404458762415) (lf 131404458762415)) (lf 101553901350691461298487368) (lf 2007157)) (node (node (lf 10268893319) (lf 1008922874092453972) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 9298239982621621616704) (lf 4362543129) (lf 4362543129)) (lf 14967087323) (lf 9445872513899808129212)) (node (node (lf 6375612447) (lf 9297942725255005323292) (lf 6375612447) (lf 6375612447)) (node (lf 9298023808194401697948) (lf 87970862596116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510321697) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 7822257243650597011486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 140752387571806) (lf 56630687899719) (lf 56630687899719)) (lf 110016824881924623630630988) (lf 3244381))) (node (node (node (lf 900812293645844612) (lf 963857191004717086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703017) (lf 9371846805035894243374) (lf 3288703017) (lf 3288703017)) (lf 981902380739747986) (lf 16980549813)) (node (node (lf 6789122479188201341064) (lf 8265042148516679974936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559963) (lf 9371972920119112007752) (lf 105016045559963) (lf 105016045559963)) (lf 105180088500219139439820828) (lf 1148555359906676926)) (node (node (lf 2214846493) (lf 9371783744745506291740) (lf 2214846493) (lf 2214846493)) (node (lf 12819325103) (lf 129752707727386) (lf 12819325103) (lf 12819325103)) (lf 141302345375905) (lf 3326235)) (node (node (lf 15503515783) (lf 9372080983420424912926) (lf 15503515783) (lf 15503515783)) (node (lf 14027399305) (lf 8191291214212866113584) (lf 14027399305) (lf 14027399305)) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 1812111379) (lf 954857688331354156) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 8855301948771138011194) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 122609976631447) (lf 16980599019)) (node (node (lf 8043618172539877081226) (lf 6346436651858344083484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 9372062998708729348180) (lf 33539064438813) (lf 33539064438813)) (lf 1826911) (lf 70926889394241)) (node (node (lf 106113677910173) (lf 9150548916650155622428) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744829) (lf 129753378816036) (lf 141300197744829) (lf 141300197744829)) (lf 16443613413) (lf 3424565)) (node (node (lf 792726454291169416) (lf 7896161319033439420456) (lf 792726454291169416) (lf 792726454291169416)) (lf 1053962173398220938) (lf 62129856946225) (lf 3473785))))) (node (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 1342104577880981538) (lf 9298113868637915480104) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1712333) (lf 13577380161132323242032)) (node (node (lf 14161207443) (lf 1144008872681259052) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136868) (lf 8855392020763685584954) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 122060220711062) (lf 17114816699)) (node (node (lf 33537051025429) (lf 8412471988117571960860) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 9372026971011221946454) (lf 68723839311925) (lf 68723839311925)) (lf 105785658228184424664186958) (lf 141304359002353)) (node (node (lf 106113677893785) (lf 8855446047466539712540) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 120958090969136) (lf 106115557171361) (lf 106115557171361)) (lf 1892455) (lf 3506491))) (node (node (node (lf 10000343173) (lf 1008889888743620632) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 7084387488397454164012) (lf 130304007577765) (lf 130304007577765)) (lf 14027448519) (lf 1153054011597390000)) (node (node (lf 117110136316053) (lf 1144016569262653498) (lf 117110136316053) (lf 117110136316053)) (node (lf 1396149973103722518) (lf 7896107289032050409536) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510157849) (lf 139105067180221)) (node (node (lf 121508719763613) (lf 9150359765465805717532) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 103363220307976) (lf 106115557138605) (lf 106115557138605)) (lf 1843297) (lf 141303956119745)) (node (node (lf 88255274378863047984037892) (lf 6420223629252828135454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758963845) (lf 122059079008326) (lf 13758963845) (lf 13758963845)) (lf 16040960235) (lf 3195211))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 130854635823270) (lf 9298167914032467279916) (lf 130854635823270) (lf 130854635823270)) (lf 132506252353737) (lf 8389566565)) (node (node (lf 14429708439) (lf 1080987065200279648) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 7896161336625625464904) (lf 12416622745) (lf 12416622745)) (lf 16846151899) (lf 14093889002893577404478)) (node (node (lf 105014166282395) (lf 7896017197248293535772) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 122055723565076) (lf 4362592303) (lf 4362592303)) (lf 8657838113) (lf 3162383)) (node (node (lf 1368103) (lf 9150539910550412492830) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 6493974574551758274586) (lf 127008023044231) (lf 127008023044231)) (lf 139104396091621) (lf 3277151))) (node (node (node (lf 385055) (lf 1144001176099864606) (lf 385055) (lf 385055)) (node (lf 7583703081) (lf 9298276001523035996206) (lf 7583703081) (lf 7583703081)) (lf 14832804051) (lf 1693423836756607032)) (node (node (lf 32437673631771) (lf 9150593950447406153752) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 8265105231896812109908) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 139103322218709) (lf 70927023841345)) (node (node (lf 4362346527) (lf 8855337961075482624028) (lf 4362346527) (lf 4362346527)) (node (lf 17114325151) (lf 103364830920736) (lf 17114325151) (lf 17114325151)) (lf 1153045214430625952) (lf 3326245)) (node (node (lf 10920724719606218145800) (lf 7822203205952626606120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12175328519692063703106) (lf 120960238452816) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 132507192058031) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1342130966965370914) (lf 9150593959243499175976) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1941709) (lf 132507192107217)) (node (node (lf 15944596496403) (lf 1080959577409585198) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 8265105217603160948794) (lf 103916265447573) (lf 103916265447573)) (lf 6510272585) (lf 70926889492573)) (node (node (lf 51129505521685) (lf 9297915703657241051164) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 9298194964217533874272) (lf 33538661785629) (lf 33538661785629)) (lf 140202833862875) (lf 141304358969537)) (node (node (lf 864779649745649816) (lf 9150611967044938924060) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 130853695766576) (lf 106115288670369) (lf 106115288670369)) (lf 131407143526599) (lf 3408193))) (node (node (node (lf 1220741) (lf 711654512359882780) (lf 1220741) (lf 1220741)) (node (lf 129754989961380) (lf 9297996777246626889772) (lf 129754989961380) (lf 129754989961380)) (lf 16040714439) (lf 2056437)) (node (node (lf 7822230220957885309074) (lf 1008911878976176192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 8265105220901695832128) (lf 1564839) (lf 1564839)) (lf 1794139) (lf 141304224522429)) (node (node (lf 990895282853224602) (lf 7822203199355556839452) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472877) (lf 122054918258696) (lf 139101174472877) (lf 139101174472877)) (lf 53332690051105) (lf 9482770506747171569856)) (node (node (lf 125906229436579) (lf 7822194193255813709854) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674885) (lf 120960238452816) (lf 15369674885) (lf 15369674885)) (lf 16846282987) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 774706006654812190) (lf 92919001325703) (lf 92919001325703)) (node (lf 62125695688749) (lf 9372062976718496792620) (lf 62125695688749) (lf 62125695688749)) (lf 1080987069898670280) (lf 7852564533)) (node (node (lf 1677893641) (lf 1117024658312331376) (lf 1677893641) (lf 1677893641)) (node (lf 12416524441) (lf 8265105225299742343240) (lf 12416524441) (lf 12416524441)) (lf 9224371956933029675162) (lf 141304358887615)) (node (node (lf 855771900802187414) (lf 7379535384781250838556) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341883) (lf 96767358402586) (lf 8523341883) (lf 8523341883)) (lf 123710025212065) (lf 3440913)) (node (node (lf 11745435815) (lf 9150593953745941037086) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575462789254) (lf 120956614574106) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9298240007368016167084) (lf 3514795))) (node (node (node (lf 663561) (lf 1008898684836642856) (lf 663561) (lf 663561)) (node (lf 106114751783081) (lf 9297996781644673400884) (lf 106114751783081) (lf 106114751783081)) (lf 14832803989) (lf 16712106168)) (node (node (lf 10404369013426366930962) (lf 7895918118056491204636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 9298167936022699835476) (lf 35738222026805) (lf 35738222026805)) (lf 139103053717661) (lf 70927023743041)) (node (node (lf 4362346525) (lf 8265096193911231774748) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241712) (lf 130852622024736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15369789603) (lf 3195179)) (node (node (lf 97318121824393) (lf 9297942731852075089960) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679499) (lf 129756331606096) (lf 1679499) (lf 1679499)) (lf 8855513644349823500462) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 4094009381) (lf 8264925065921484406828) (lf 4094009381) (lf 4094009381)) (lf 7449747535) (lf 132507191877809)) (node (node (lf 46732801187861) (lf 1008905281906409524) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 8855446063959214129210) (lf 134702859460773) (lf 134702859460773)) (lf 5839069209) (lf 114852675792889672658419804)) (node (node (lf 10478164998020239958036) (lf 6862963500321660567580) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 106115557187765) (lf 9298276032309361573990) (lf 106115557187765) (lf 106115557187765)) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 303139) (lf 9298194926834138529820) (lf 303139) (lf 303139)) (node (lf 7121298999747529801888) (lf 120958896275516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 130857387704486) (lf 3547567))) (node (node (node (lf 4764803079) (lf 810733704162213916) (lf 4764803079) (lf 4764803079)) (node (lf 7449485359) (lf 9371846803936382615596) (lf 7449485359) (lf 7449485359)) (lf 6510223437) (lf 2056403)) (node (node (lf 5838725143) (lf 1144019867797536832) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (lf 6376087579) (lf 9445872513900345131228)) (node (node (lf 2214846491) (lf 8486285986010308657180) (lf 2214846491) (lf 2214846491)) (node (lf 139100905971869) (lf 120955406614536) (lf 139100905971869) (lf 139100905971869)) (lf 53332689952801) (lf 3195139)) (node (node (lf 125906229469349) (lf 9371720695450234617886) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554284164) (lf 129757136912476) (lf 125358554284164) (lf 125358554284164)) (lf 62129722662957) (lf 3277145))) (node (node (node (lf 110512261243017) (lf 864777999202385950) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477615) (lf 9150422825756193669166) (lf 4362477615) (lf 4362477615)) (lf 14295916691) (lf 16712114357)) (node (node (lf 88520954912905) (lf 1144052853146370172) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (lf 68725987057693) (lf 1153061709118554334)) (node (node (lf 999903581619609750) (lf 8855274910680699322396) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575599) (lf 120956614574106) (lf 12953575599) (lf 12953575599)) (lf 141302345474257) (lf 3244315)) (node (node (lf 15503515811) (lf 9298239963929923944478) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 114359947362336) (lf 14027399367) (lf 14027399367)) (lf 9298240007367613317292) (lf 3195245))) (node (node (node (lf 1225023082331373576) (lf 810742500255236140) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 132504104607917) (lf 8265105214304626065460) (lf 132504104607917) (lf 132504104607917)) (lf 1761367) (lf 8389615675)) (node (node (lf 8043492070650799079562) (lf 9150296715071022415900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 9298239993616737894484) (lf 33539064504365) (lf 33539064504365)) (lf 9298167940976811278492) (lf 70926889590849)) (node (node (lf 6509830169) (lf 9298113862040845713436) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228420168508112928) (lf 120957285662756) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 15906676963) (lf 3326251)) (node (node (lf 101716705222793) (lf 9150422822457658785832) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 140752253354076) (lf 1925339) (lf 1925339)) (lf 1974385) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 711652313336627224) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 7084360466799689891884) (lf 59927477755949) (lf 59927477755949)) (lf 647239) (lf 141303419117745)) (node (node (lf 99516339658901) (lf 1008908580441292858) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675520925844) (lf 9298194943326812946490) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6510256153) (lf 114852675792886373586534460)) (node (node (lf 103914386186389) (lf 8264916049926136627228) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 9372081032898448162936) (lf 139100906021045) (lf 139100906021045)) (lf 9371954918371161194654) (lf 141304224686273)) (node (node (lf 124255955353763) (lf 9372026939125384740892) (lf 124255955353763) (lf 124255955353763)) (node (lf 9445602264933327044768) (lf 130854501072956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8255283307) (lf 3260743))) (node (node (node (lf 13355786375) (lf 954848892238331932) (lf 13355786375) (lf 13355786375)) (node (lf 104465417232550) (lf 9298113870836938735660) (lf 104465417232550) (lf 104465417232550)) (lf 132506252353743) (lf 8389599349)) (node (node (lf 14429659287) (lf 1135023663659057236) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 9372026958916594040896) (lf 8120705081) (lf 8120705081)) (lf 14832853203) (lf 9335178535360133824700)) (node (node (lf 52228882915351) (lf 9371729701549977747484) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401632412) (lf 96766955749396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 70925010313297) (lf 3326211)) (node (node (lf 8412526040113757855906) (lf 8264979101420431556638) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 1933420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110016382146554406048989228) (lf 3277149))) (node (node (node (lf 7379454317793297612932) (lf 1008893187278503966) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695672361) (lf 8855392014166615818286) (lf 62125695672361) (lf 62125695672361)) (lf 1744981) (lf 16443547861)) (node (node (lf 828750302635278484) (lf 9150485864056349065240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001394393243) (lf 9298239987019668127816) (lf 138001394393243) (lf 138001394393243)) (lf 105181121531399715726917660) (lf 2105473)) (node (node (lf 35736342749213) (lf 9298023790048298139676) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 130852219371546) (lf 12819325087) (lf 12819325087)) (lf 1153045214564942032) (lf 3391773)) (node (node (lf 8486285992611741450374) (lf 7822194198753371848744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792520) (lf 8781587024572645507120) (lf 114362699792520) (lf 114362699792520)) (lf 69826572574767) (lf 3162479))) (node (node (node (lf 10134659219) (lf 1008900883859898412) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 9298023806540972556346) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 122609976533143) (lf 16980599003)) (node (node (lf 1286173) (lf 6420223628153316507676) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9372081013107238862932) (lf 68723570860077) (lf 68723570860077)) (lf 69825498701911) (lf 70926621089889)) (node (node (lf 123705863954589) (lf 9298122869240100470812) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 140748495257636) (lf 106115691323553) (lf 106115691323553)) (lf 134706081079461) (lf 3359031)) (node (node (lf 828755251310133384) (lf 8265096200508301541416) (lf 828755251310133384) (lf 828755251310133384)) (lf 1679437) (lf 70926084202577) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 1342130966160048162) (lf 9371900844932887904296) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14832771277) (lf 13577380161132323012656)) (node (node (lf 14161240211) (lf 837765197531136046) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136852) (lf 9150539925943575281722) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 999917328870719638) (lf 16846250171)) (node (node (lf 51129237069845) (lf 8486258964412544385052) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221912093) (lf 9372062999808240975958) (lf 35738221912093) (lf 35738221912093)) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 123705863938201) (lf 9150593952646429409308) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 122057602613296) (lf 106115557105825) (lf 106115557105825)) (lf 61029808365639) (lf 3522875))) (node (node (node (lf 11074084997) (lf 1116976279800709144) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 7822257251347178405932) (lf 130304812916909) (lf 130304812916909)) (lf 14966989007) (lf 1007733)) (node (node (lf 117110136348821) (lf 900825487919087680) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 8265042170506912530496) (lf 1564857) (lf 1564857)) (lf 8120967193) (lf 139105067049149)) (node (node (lf 121508719730837) (lf 9297933718055750565916) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 108860778528776) (lf 106115557138589) (lf 106115557138589)) (lf 6510338141) (lf 141303419248833)) (node (node (lf 88255274414894044026257412) (lf 7822176178857304195102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674953) (lf 1622086) (lf 15369674953) (lf 15369674953)) (lf 15906726115) (lf 3244363))) (node (node (node (lf 2751668233) (lf 1134992877333479452) (lf 2751668233) (lf 2751668233)) (node (lf 1450033) (lf 9371954890327439704108) (lf 1450033) (lf 1450033)) (lf 1008921229322191048) (lf 8389566549)) (node (node (lf 14429642887) (lf 1117015862219309152) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (lf 14967070875) (lf 14093889002893577273406)) (node (node (lf 122606352326811) (lf 8486313007608072929308) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 1212436) (lf 4362592287) (lf 4362592287)) (lf 106390194929471084095471648) (lf 3211535)) (node (node (lf 3154452519) (lf 9298113863140357341214) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575865450695) (lf 8191147086930162090010) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 1216014783430770694) (lf 774711504212951080) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 7583834161) (lf 9372080992216517935150) (lf 7583834161) (lf 7583834161)) (lf 121510330785941) (lf 17181909236)) (node (node (lf 10404224882845128286226) (lf 6420178592157042720796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 137451571470490) (lf 9150548947436481200212) (lf 137451571470490) (lf 137451571470490)) (lf 123709890928797) (lf 70927023808625)) (node (node (lf 6509830175) (lf 9150485866255372320796) (lf 6509830175) (lf 6509830175)) (node (lf 1581121) (lf 120957017227296) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3375401)) (node (node (lf 10920724719606218129416) (lf 8264925063722461151272) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1695949) (lf 9445723872015111913552) (lf 1695949) (lf 1695949)) (lf 140203907735727) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (lf 15906611405) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 1116988374428614702) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 9150548933142830039098) (lf 101716973625493) (lf 101716973625493)) (lf 8120967255) (lf 70926889492541)) (node (node (lf 51131384602653) (lf 9371702679952213475356) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 9298276029010826690656) (lf 68723570810925) (lf 68723570810925)) (lf 140202833862871) (lf 141304358904033)) (node (node (lf 1008911880453079196) (lf 9298185919634883772444) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 140749300564016) (lf 141300197695665) (lf 141300197695665)) (lf 131407143526567) (lf 3440961))) (node (node (node (lf 1351813) (lf 756690508633669660) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 9150449846254446313516) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16040845519) (lf 2007267)) (node (node (lf 7822230218758660702340) (lf 1080969473014235200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 9150548936441364922432) (lf 1564823) (lf 1564823)) (lf 6376104027) (lf 139104664527069)) (node (node (lf 990895282651873428) (lf 7895990175650529263644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472861) (lf 1114120) (lf 139101174472861) (lf 139101174472861)) (lf 6510338129) (lf 9482770506746634698944)) (node (node (lf 99517413531813) (lf 7895981169550786134046) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554317000) (lf 1704016) (lf 125358554317000) (lf 125358554317000)) (lf 1126030764565946594) (lf 3178833))) (node (node (node (lf 110511187370119) (lf 783713205909569566) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 9372080991117006307372) (lf 35737416622121) (lf 35737416622121)) (lf 1080987069898653896) (lf 16980582645)) (node (node (lf 88520954929301) (lf 1135039056821846128) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622825) (lf 9150548940839411433544) (lf 16711622825) (lf 16711622825)) (lf 1810525) (lf 141304358756543)) (node (node (lf 999887088878043286) (lf 7822257242551085383708) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8523341871) (lf 103364428267546) (lf 8523341871) (lf 8523341871)) (lf 141302345490641) (lf 3326229)) (node (node (lf 11342766215) (lf 9298167906335885885470) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 122056126218266) (lf 1646665) (lf 1646665)) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 401441) (lf 1080956278874701864) (lf 401441) (lf 401441)) (node (lf 132503030849705) (lf 8855301945472603127860) (lf 132503030849705) (lf 132503030849705)) (lf 134705007206549) (lf 17181909176)) (node (node (lf 102815008792731) (lf 8264852999531353325596) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 9298185950421209350228) (lf 35738222026797) (lf 35738222026797)) (lf 9298167940976811344076) (lf 70927023611969)) (node (node (lf 6509830173) (lf 8412670146501176623132) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 96768029491236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15504007331) (lf 3244331)) (node (node (lf 101716705222821) (lf 9371729708147047514152) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 9445795929609149972560) (lf 1794255) (lf 1794255)) (lf 9372026984762365821102) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 7315234853) (lf 8855220876281263800364) (lf 7315234853) (lf 7315234853)) (lf 663631) (lf 141303419347153)) (node (node (lf 83418980732527781374738436) (lf 1080962875944468532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 9150593969139103825978) (lf 134702859460757) (lf 134702859460757)) (lf 8120885273) (lf 114852675792889672658419772)) (node (node (lf 88521223397525) (lf 7084324429206577840156) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472891) (lf 9298276037806919712880) (lf 139101174472891) (lf 139101174472891)) (lf 140202699579551) (lf 141304224751841)) (node (node (lf 11208532131) (lf 9371981903129110954012) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 122058407919676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 127008761233574) (lf 3162439))) (node (node (node (lf 581639) (lf 837755301926486044) (lf 581639) (lf 581639)) (node (lf 909359) (lf 8265096202707324796972) (lf 909359) (lf 909359)) (lf 7583965257) (lf 1859795)) (node (node (lf 10268893331) (lf 1008916277022687304) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 9371954901322555981888) (lf 4362543157) (lf 4362543157)) (lf 6107586587) (lf 9445872513900345131196)) (node (node (lf 52229017165851) (lf 8855220867485170778140) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 9445723832432693313544) (lf 139100905906333) (lf 139100905906333)) (lf 6510321745) (lf 3227907)) (node (node (lf 125906229502117) (lf 7379481342685233922078) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316932) (lf 140752253354076) (lf 125358554316932) (lf 125358554316932)) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 756688309476966532) (lf 900806796221415454) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (lf 14698602707) (lf 16980549861)) (node (node (lf 101715094446217) (lf 6346382606463792283672) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 9298167929425630068808) (lf 4094124059) (lf 4094124059)) (lf 68725718556701) (lf 1153061709118554302)) (node (node (lf 999903581552459926) (lf 9150422815860589019164) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 122056126218266) (lf 12953575583) (lf 12953575583)) (lf 123709890896033) (lf 3277083)) (node (node (lf 11745419399) (lf 9298275992726942973982) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 8191345248612301635616) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 3260781))) (node (node (node (lf 1204243) (lf 837764098019508268) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 8855446060660679245876) (lf 132504104607913) (lf 132504104607913)) (lf 6376054855) (lf 8523833403)) (node (node (lf 8043618172539944263818) (lf 9297870667660967264284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 9372026969911710318676) (lf 33539064504349) (lf 33539064504349)) (lf 9298154428528259072156) (lf 70926889525345)) (node (node (lf 53330676293657) (lf 9371900838335818137628) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421873) (lf 122056797306916) (lf 106115691421873) (lf 106115691421873)) (lf 130307497681061) (lf 3457325)) (node (node (lf 6789194545579406164104) (lf 9297996775047603634216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 129757271130206) (lf 1794187) (lf 1794187)) (lf 70926084202605) (lf 3424633)))) (node (node (node (node (lf 729663413244969092) (lf 837753102903230488) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59927477723173) (lf 7896017206044386557996) (lf 59927477723173) (lf 59927477723173)) (lf 7449862223) (lf 1153054011731837136)) (node (node (lf 117108525703317) (lf 1080966174479351866) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296204436) (lf 9298239979323086733370) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8120868937) (lf 141304224768237)) (node (node (lf 121508719730843) (lf 8412490002516081475612) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 81372987424776) (lf 103916399599773) (lf 103916399599773)) (lf 9371954918371161129118) (lf 141304224555201)) (node (node (lf 1351717) (lf 9298275991627431346204) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 140750105870396) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 893035) (lf 3293511))) (node (node (node (lf 13355901063) (lf 963856091493089308) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 9371900847131911159852) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 123709085556937) (lf 8121131109)) (node (node (lf 10671546515) (lf 1144030862913814612) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 9298276011418640646208) (lf 8120639529) (lf 8120639529)) (lf 16846135515) (lf 9445872510601273245884)) (node (node (lf 6375596059) (lf 6862999529118679597084) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 103364025614356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70925010313249) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 9371846796239801221150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1949806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110016824881924623630434348) (lf 3293533))) (node (node (node (lf 900812294652502150) (lf 1080950781316562974) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477613) (lf 9150539919346505515054) (lf 4362477613) (lf 4362477613)) (lf 6241820755) (lf 16443547829)) (node (node (lf 828746454143238280) (lf 9371846792941266337816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610971) (lf 9372026963314640552008) (lf 138001528610971) (lf 138001528610971)) (lf 105181121517887267174711324) (lf 70927023841401)) (node (node (lf 2214846489) (lf 7822320292945868685340) (lf 2214846489) (lf 2214846489)) (node (lf 17114325179) (lf 140747824168986) (lf 17114325179) (lf 17114325179)) (lf 1013431976714698912) (lf 3522845)) (node (node (lf 1384489) (lf 8264916056523206393896) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 8191345257408394657840) (lf 745539) (lf 745539)) (lf 110621361578709332567834702) (lf 3211631))) (node (node (node (lf 10403094675) (lf 1080958477897957420) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880040) (lf 9298059835337991585850) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 122060220809414) (lf 16980598971)) (node (node (lf 18143888236565) (lf 6862945485923151052828) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 9150593984532266614870) (lf 68723570860061) (lf 68723570860061)) (lf 53332690001951) (lf 70926621089857)) (node (node (lf 106113677910169) (lf 9371909845535072895004) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 103365904662576) (lf 141300197744817) (lf 141300197744817)) (lf 15906676901) (lf 3359035)) (node (node (lf 828759099802173576) (lf 8486457129393218813992) (lf 828759099802173576) (lf 828759099802173576)) (lf 6241787981) (lf 70926084202545) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966965370924) (lf 8265105207707556298792) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 15906513101) (lf 13577380161132188794928)) (node (node (lf 945840594210685075) (lf 864786795295408174) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363716797751741415444) (lf 9298113878533520130106) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6510272597) (lf 9372081034554964132026)) (node (node (lf 51131384569883) (lf 8855193845887406506012) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 9372081014206750490710) (lf 68723839311917) (lf 68723839311917)) (lf 105785658228184424664121374) (lf 141304359002305)) (node (node (lf 123708011454621) (lf 9298167905236374257692) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 1441840) (lf 141300197728433) (lf 141300197728433)) (lf 1612349146651181094) (lf 3350935))) (node (node (node (lf 1122437) (lf 1134990678310223896) (lf 1122437) (lf 1122437)) (node (lf 103365905588388) (lf 8264979109117012951084) (lf 103365905588388) (lf 103365905588388)) (lf 16040730831) (lf 958563)) (node (node (lf 6641530511650192507012) (lf 954868683447631936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 9150485886046581620800) (lf 1515687) (lf 1515687)) (lf 8120770585) (lf 141304224653533)) (node (node (lf 846764701413228692) (lf 9371720694350722990108) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472885) (lf 114358336749576) (lf 139101174472885) (lf 139101174472885)) (lf 53332690051153) (lf 9482770506747171700960)) (node (node (lf 99517145063587) (lf 8264898036627138740254) (lf 99517145063587) (lf 99517145063587)) (node (lf 14295834757) (lf 129755660517446) (lf 14295834757) (lf 14295834757)) (lf 16846266603) (lf 3260747))) (node (node (node (lf 4899282953) (lf 1144000076588236828) (lf 4899282953) (lf 4899282953)) (node (lf 26941189365801) (lf 9298239971626505338924) (lf 26941189365801) (lf 26941189365801)) (lf 1080978823360118984) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 1135030260728823904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 9150539933640156676168) (lf 12953526441) (lf 12953526441)) (lf 14698569883) (lf 141304358985919)) (node (node (lf 122606352326807) (lf 9297969746852769595420) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 87971265249306) (lf 8523358271) (lf 8523358271)) (lf 123710025212113) (lf 3244303)) (node (node (lf 6912548903) (lf 8265105202209998159902) (lf 6912548903) (lf 6912548903)) (node (lf 963883583378350214) (lf 8117414153830718210074) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104396091565) (lf 3342687))) (node (node (node (lf 270345) (lf 783718703467708456) (lf 270345) (lf 270345)) (node (lf 97318524526761) (lf 7084387492795500675124) (lf 97318524526761) (lf 97318524526761)) (lf 14295916693) (lf 140754200461496)) (node (node (lf 10404368998033204142098) (lf 6862900449926877265948) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705688218) (lf 8412724220483030745172) (lf 137451705688218) (lf 137451705688218)) (lf 139103322218701) (lf 70927023808609)) (node (node (lf 53330676293663) (lf 9298059818845317169180) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 1310752) (lf 70922862567457) (lf 70922862567457)) (lf 15504023779) (lf 3457321)) (node (node (lf 97318121824421) (lf 8412499016312405999656) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794253) (lf 122059750096976) (lf 1794253) (lf 1794253)) (lf 9372026984762366017742) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 3288703013) (lf 9298194933431208296488) (lf 3288703013) (lf 3288703013)) (lf 5436465223) (lf 141303419363537)) (node (node (lf 29139004497941) (lf 1135002772938129454) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 8412724206189379584058) (lf 134702591025301) (lf 134702591025301)) (lf 6510272537) (lf 70926889361469)) (node (node (lf 51131384569877) (lf 6420241642551826022428) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 9372063005305799114848) (lf 68723570810909) (lf 68723570810909)) (lf 123710025162911) (lf 141304358904001)) (node (node (lf 1008911880453079192) (lf 9371972895929856196636) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 108864268189756) (lf 141300197695649) (lf 141300197695649)) (lf 131407143297191) (lf 3473729))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298023798844391161900) (lf 1433647) (lf 1433647)) (lf 1071978771065200838) (lf 2007251)) (node (node (lf 7822230220957683957892) (lf 1116998270033264704) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 9371909865326282195008) (lf 1368215) (lf 1368215)) (lf 8255152219) (lf 139104664395965)) (node (node (lf 990895282853224596) (lf 8264925057125391384604) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103915996946589) (lf 140746616209416) (lf 103915996946589) (lf 103915996946589)) (lf 8657838175) (lf 9482770504547611443392)) (node (node (lf 125905692598437) (lf 8264916051025648255006) (lf 125905692598437) (lf 125905692598437)) (node (lf 116561924391044) (lf 122060555403356) (lf 116561924391044) (lf 116561924391044)) (lf 1941613) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 810734803673841694) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719401) (lf 9371756733043346669614) (lf 3288719401) (lf 3288719401)) (lf 14430150867) (lf 16712114405)) (node (node (lf 84122774184073) (lf 1135043454868357240) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 9371909869724328706120) (lf 16711622809) (lf 16711622809)) (lf 68725987057749) (lf 140204578824415)) (node (node (lf 8191210140627843104918) (lf 8264979100320919928860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 108861986488346) (lf 8523341855) (lf 8523341855)) (lf 123710025113761) (lf 3162395)) (node (node (lf 15503532199) (lf 9298194927933650157598) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 140747824168986) (lf 5436416071) (lf 5436416071)) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 663585) (lf 1116985075893731368) (lf 663585) (lf 663585)) (node (lf 132504104607919) (lf 9298023803242437673012) (lf 132504104607919) (lf 132504104607919)) (lf 16443416725) (lf 2056315)) (node (node (lf 120407060603027) (lf 8412426952121298173980) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026781) (lf 9150621005030519259220) (lf 35738222026781) (lf 35738222026781)) (lf 8265136760400524181660) (lf 70926889590897)) (node (node (lf 53330676293661) (lf 8855392004271011168284) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288176160) (lf 103365099356196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1053968771944571042) (lf 3260715)) (node (node (lf 97318121808009) (lf 7822257249148155150376) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 122060555403356) (lf 1925327) (lf 1925327)) (lf 9372026984762097385646) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 9297942734051098345516) (lf 7315365933) (lf 7315365933)) (lf 6375989319) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 1135006071473012788) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 9298167921729048674362) (lf 846777897163456660) (lf 846777897163456660)) (lf 6510256201) (lf 114852675792889672658288700)) (node (node (lf 103914654638235) (lf 7379472334386467536924) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665325) (lf 9372063014101892137072) (lf 103916399665325) (lf 103916399665325)) (lf 9371954918371161194702) (lf 141304224751809)) (node (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 1540156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449976939) (lf 3211591))) (node (node (node (lf 10134560903) (lf 864776899690758172) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 8855392013067104190508) (lf 131403519221927) (lf 131403519221927)) (lf 7584096337) (lf 137455329886418)) (node (node (lf 10671562903) (lf 1144024265844047944) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 9150666030031676768320) (lf 8120639541) (lf 8120639541)) (lf 8255135771) (lf 9445872513900345000124)) (node (node (lf 52229017165847) (lf 9150368772665060474908) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401697964) (lf 84672327663636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8657838173) (lf 3293443)) (node (node (lf 125906229436549) (lf 9297942726354516951070) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1818718) (lf 1630279) (lf 1630279)) (lf 68726792429613) (lf 3195229))) (node (node (node (lf 900803497552822404) (lf 954849991749959710) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416605737) (lf 7379562416274619760686) (lf 35737416605737) (lf 35737416605737)) (lf 14430134419) (lf 16980549845)) (node (node (lf 101715631349897) (lf 7896107267041817853976) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751533025091610) (lf 9371954905720602493000) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 105181121531399715726983244) (lf 1153061709118423230)) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 1261594) (lf 17114341567) (lf 17114341567)) (lf 141302345474209) (lf 3293467)) (node (node (lf 15503581351) (lf 9372062969021915398174) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 120957017227296) (lf 114912455614601) (lf 114912455614601)) (lf 69826572574823) (lf 3309933))) (node (node (node (lf 1543675923) (lf 864785695783780396) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544936) (lf 9298239976024551850036) (lf 864788446912544936) (lf 864788446912544936)) (lf 122609976631495) (lf 17114833147)) (node (node (lf 8043618171440365453450) (lf 9371657643955939688476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 9298276022413756923988) (lf 68723570860085) (lf 68723570860085)) (lf 9298167940976408625308) (lf 70926889525313)) (node (node (lf 6510092321) (lf 8265105201110486532124) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421857) (lf 1343524) (lf 106115691421857) (lf 106115691421857)) (lf 15369789605) (lf 3391797)) (node (node (lf 828759099802173604) (lf 9371846801737359360040) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925259) (lf 140752387571806) (lf 1925259) (lf 1925259)) (lf 62129856946257) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 864774700667502616) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865974057410596) (lf 8264952087519248678956) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 778319) (lf 1153054011731837104)) (node (node (lf 99516071190661) (lf 1116994971498381370) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 9298276008120105762874) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8120868889) (lf 141304224768221)) (node (node (lf 103914654638229) (lf 8486276978811053899804) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021037) (lf 84671522357256) (lf 139100906021037) (lf 139100906021037)) (lf 9371954918370892693662) (lf 141303956250849)) (node (node (lf 55528357437477) (lf 9372062967922403770396) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 114362497499206) (lf 581699) (lf 581699)) (lf 909419) (lf 3342663))) (node (node (node (lf 13356032135) (lf 1008892087766876188) (lf 13356032135) (lf 13356032135)) (node (lf 130853696299174) (lf 8265105209906579554348) (lf 130853696299174) (lf 130853696299174)) (lf 132505178579145) (lf 8121131093)) (node (node (lf 14429642899) (lf 1008923973604081750) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 9372062987713613070400) (lf 12953526453) (lf 12953526453)) (lf 14832853147) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 7084360458003596869660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 108861583835156) (lf 1564735) (lf 1564735)) (lf 8657838161) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 8265096195010743402526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 2097280) (lf 127008023060679) (lf 127008023060679)) (lf 110016824868412175078228012) (lf 3342685))) (node (node (node (lf 900812294652502148) (lf 1116979578335592478) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703085) (lf 9298194936729743179822) (lf 7583703085) (lf 7583703085)) (lf 7852499029) (lf 16443416757)) (node (node (lf 828750302635278472) (lf 8265105198911463276568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 104466222637210) (lf 9372062992111659581512) (lf 104466222637210) (lf 104466222637210)) (lf 105181121531399715324264476) (lf 70927023841393)) (node (node (lf 35736342749209) (lf 8265042150715703230492) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 90170691190816) (lf 12819226783) (lf 12819226783)) (lf 1153045214564941984) (lf 3490079)) (node (node (lf 10920724719606218145828) (lf 9297933724652820332584) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876611) (lf 8781650074967428808752) (lf 876611) (lf 876611)) (lf 110620845065368920025317422) (lf 3244399))) (node (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863656) (lf 9371846811632964010042) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 122060220809366) (lf 17114816747)) (node (node (lf 33537319477275) (lf 7822176177757792567324) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 9298167937122211463254) (lf 35738221977645) (lf 35738221977645)) (lf 69825498701855) (lf 70926620958785)) (node (node (lf 123705863954585) (lf 8412724189696705167388) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 108863462883376) (lf 141300197744801) (lf 141300197744801)) (lf 16443547813) (lf 3391803)) (node (node (lf 828759099802157192) (lf 8855392010868080934952) (lf 828759099802157192) (lf 828759099802157192)) (lf 7315529805) (lf 70926084186193) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p19355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a0b0c165170201141f583f108921454387885282bf2e0402283eb07e205843368c3902be2084387844890432084412c543171920860b080450cda30e4411815d10b519b60b0804502ae19b44108823117e2094455880f0e1612544624825808a14540b0482182c219b40ab804502e6208428a881f101e1c2c24688248cdb01141fa83f10a3232920b0c04502ae0fd403083f102c2145c0a68bc510b2216c247881a82c30584022815707ea0fc40ba851d194905d603083550186052a0b0c0450d12055c1fa83eb00c2002c00b815f10520584395866b0ca2194c27680ad193a04a441f8177106d05865c6866d03fd057e0b088ab02be208a0b0c161190e207a0b0c17502c1329e28a88ab02e6207a652c15700c205345e2885b02e6206a651c04502ae0fd41f88b8d101e14745e2885b0dc2218a648c3570e1e0e6a590c3eb07e2112242ec4f31939212604e88a6808b0114384c06102662d2a022cc9102ae2174384885318c621341cc8b8d0d120fd41f5804507360ab41ab835110c6214436e820110be212c194882b02d2327440d84f50cd211b406d40458016004416482c71036212402a80451641318e1a98c6290bb3244384868902ae0fdc1f58061170215342a98bc5193a214c415872502560ca442e884b0b9e16d45c44c9d80c232745a54c9f81c60b5a648c15700c205346488c998a9a2e02648c157105231843848b8d101e22cc36e866d115d20a603082a9054a052a407c06119211c260ab8709171a1b8c379880f18c223440ab8c611051203e3848b8d0de6058c64f470982c632640ab80610db62e042a6814d068e1c24431880f10aa0dac1748309025620aa42ac0610a9a053415a82bb0572213c42f881b0ca6281a407c67100c2055c2a6814d068e1b6c1b28789101e203436185d5047e21342ed885d0e3e110c42f8c8918fa2154094849d013a215a384c3470db6317c384885110be0bc415d863b06d632863c687f58fee1fd4331434786820d1c4288c5f10c532760808b829937203c4064c999932058c64e4c9999322f145c0855319352e060378b80978b018409c81331789327e42f8a091911327664c854919372e3464486f31412217a64cc15700c231840a68549171a1b8c37988d1105305c45048828992f19443324c95896604f40734c939112080443d4c9186aa0e6c154814a991f030c646c44f0901282e1af823b055e052a3a3c7990fde1d1a3c8c7910f26202a28ac15700c20064005801107e2322c0a6851506c6052c505817102ee208a645c16302ee216a644c16302e2206a3bcc7f70ef1024604882848efb203c3be4c8782ce206a0afc15f02ea216a642c8c702ea209a641c35f0475320641286e9105131fe2748c7d98fa20dc0b1882a98fb05640b5885285cb0c6c1724c7986a631e263dc335025531e60e5826b047531de1668c1298a30d842f54c498caa31220ffcc5103fd31761fa83eb0cb20b0c14d86b70136028c2774c5198a2317263ac10f16a531ce41f86f11089317e1ae8c5e917b19dc3694847917a1ba4453451380c2053405b85130296211c1aa86e9106d31c60358baa98df01845948105163d31b6047884e98d70c9c15f8659053531a642986fd10b9319e40787f0919b233437986ef1159233646686fd1161319662681e28ecf1fac3b34c6387360a9c11d4c6180c2144c0a64c5f80c21a0c1734c5d91661bfc4644c5b8f1a31663fb87f498af315c46486dd118d315e37886e711a531561378c4e98a7314c46186f11199314e37786fb118d05860b0885298a31b9c37488aa989f179411f4c3f80c230fa626c7670fd61fe2625c5c7045131262e186b4988f224c3788896988b21ec3788880988702dc1b1814a988302dc0a8c355029505360a682ad02a130e61b18c388e7b1cf43c84c3f86a20b7a61cc061018630e261ec653058a199a61dc5670b291dee3c58777900a1dda39fc6830dad0a8e39f877b05451f3640787cc8fd31fac3f44c338cba0a72593cc33164d30e628a8154986f19f43594c3596da08545c44b27964e01c45904c3380d601a45c042418cee1b5211fc23f05560902618c2cb01760372617c19503b51af625f80f28d731af431586b885cb19f41724c2d817630ae227847e90df193c60f486b8c62160235dc6570d7521a6435886f093221a2614c1d30ada164a1cec62b0c6611c21ccc39d054a0e6258bc2cd0ca219aa0fdc2a5055607ea55bcab7162a1b8c58b4c27824211ac2774c2586ae1b5a611c2c902fa037a1c6c38d06fa0ac2610c2cd0cd907fe46888c50dda22ba0fcc1f9054e07fa60fc2cd0cd5282e05b80b50a320fd400e4a09859e19b2503c2cf0cd527e64fc8a091416121c50049f993f2281c24489fa93f3123424c89f88f77193c33247698ffa1da23b8c7e10f751ce639c8770983b18642244c1b898218da60cc60b0b4617323b5c7ff0ed51d163a2876a982f13141fc4c158b3e08c41024c138c9a19a2608c2cb03ed1e563fe8794981f00540078058981b07bc02c4c0b880e182c604c427088d1d0e3fe8742980f0344158474f8ffa1d3a3b0c7510e8b1ffc3a2444d8fde1d82225c44b07ca1132602c4cf0c8a1a5a3e4c7cb0f91300e0e782b098030d7434182e297ff0b2c05d848117f20374214803b00a60f225fec1cf0b252fee15a81a105fe0a0a5fcc0bb08fd) (ReplayFast.packedGroup 6 0x2cec05380a90cbe0a640d6816a8653040c5be4173830e06040ba818900c2002c00b8b4b02e6029c59d81051706152c5c2813d18da206a0b9c313064605ae0b5806301c622120b4c171164e04a40b483eb001605cc33486510c9e0ed20b9c171164e04a40b48b8d008a0d1c62b8c5318be0d5c6278395065a2284447820111020ca4191836702fa05ca1b3c897108a002c00b8827014e144a196c171164e04a40b48b8d068e315c1ab839518a6313c62f80450016005c378889b19260ca4191832d188e0d9c0be80a71046144e0478b3a868f05a45c6804507ea0fac46788c50dc21bd446888cb189e22341a384f3065a134c5c143678de2315c42d8c4f00c622221a3c17900c6217a196cc73108505c60b88169171a01141fb83eb00c2002c00b8b4b065a061c2a78555031206045c28b83027a1a3c345882b16fa2e240828b3b014e0c4c19188511096173c100860b047e2132196c061169605c40b48b8d008a0fac1f88449065a05e41a38b83024630fc5be868d05aa2e24428860b00c608fc44243478d162e24305823f171608d429b8888865b0fd41f584f317061a2c5c4860b047e2e2c11a888909a620c20b8c169171a01141fa83eb07e205c4463844902e605e42798537170505ce0308b4b07ea0fc4430813d00c62e144478c550a3905c60308b4b008a153c0c08b85027a21820b4c04507122df461f81691142018416a8b4a82d301141c48c3f07d60fc40b48179030205f40ff8227045205cc0b881ff0016004400b8b2700aa06b40538b3b020620d417b883282d301141c48c3f07ee0fac005801102d207fc1138229065a15640c48725164e17240d78054865b01140b48389187e0fd41f584f302e60cb40838b82865b0b5441a41ff83fe20d417d882e83ff0bf4188887482eb20ac031883082e701845a541718c2a11220b4c38900c2061c0c18b4b187e0fd41f583f102e20b5444d8169113e1c843858449113a1474451843709fe2f620b8c2d510a105a661f82d51136129440e415f8476075c2f34045808a2d82094c00b00220b241638054808b0fac1f88157008a04a4384817102d2057c4308167170220a4648844882d305cc0948157065a05a41cc417382e21c24094815702e605a4407885b02da20aa0b4c17102520fac1f8871b02d105ce0b8804507ea0fac42e884482e31c24094804502ae05c40af88611702153440741718e1204a40ab871d101e0e64631832b062a05ae426884b040221420b3c3f507e214740ba851682bf01140ab8061029a1452094c04502be04a44588177118d0586633880c82bb1ffc3e9412982c2055c094882902be059c5c681710e5e01841fa814d07e2145c061814b06b605740b988ab113605ac649883f066a312a0b9c12907ea01840ab814d02c20fc40af8517018620a40bb817302da22bc40f883701b61264424417182c2055c094882902be059c5c683f107d61c4c0b4c4491701059e36d8c1303fd057e0b3804502be05a40b8882682d3057c0b3812900c2055c0a6882902c205a464c8b8c82d31b6c60981711901057e5c08157025201840b3814d02c201142a68b8d02be234c3748a09119d057e0308157025205342a38c9d0a9a2e3405b814b06b6059c0ae816102be05a437485131122228c0958201066a220a0b4c061111a227c421820102560cd443f416782ae04a40ae8061029a0114458888702ce207c05b814b06b622645c085470402327443b8c7b106d059e0ab812902ba221c02288b100c205345c081690a8e20dc0958335064221dc100889882bb0184505412982c201140ab806102ce2e341a383671162214c4598bc50a62151c64e88370252057440f815f013a22bc42386e5093a22b422188a486cf2e34022816310c62184374885f02be32221a3c167171a05841fa83f10a3a2f1442d88530dda218a0b3c16107ea0fc40b3851d178a322c429416782ce214c64c8bc482cf32245c086db008a055c030854d0aa62f1464e885510c20d1c4158715025204ac42f8089013a026c1748857109e0dac31f877b050905860b0815702ce3184653416786ce05865c0815702ce318402281610e0a153428acbc510c1058628a815702ce3184022816102c621820b0cb8d02ae059c630816102be19b4634885e8cdb058c28ac15702ce318402280611162214c3828bc50a1a14c40af88a90a8e22bc2448c9d114e20dc04e812882cf05845908b8082c301140ab806102c21c0c38688b1118e059c6428c4310c105860b08ca702ae31841b3cc89103e05744294161971a313c62f815702c2318428a836718fa01140b18861109a2144100884b066a2df2298c15718fe158a28ac15702c2318402288b110a6057c5e288af0a1a22a42488489114a229c22184e30ac505865c685430a2a22aa0afc2cf1825011602281610cda22ac28a8161008a19b445581571702057c590868907ea018400883f111921b34371814d105202dc0a58b8d0a2e0aac30785310e5519b60ab80451702057c59080610cda1c3c62086cd82c201141fa83f110b614745e2466d82be0b240ab839b06ae328a0b0c82502be2e04022868902ae0fd4030801107e205840a68829016e052c15586cd06aa145c395872d0c1e14c606f866b0c5e18b4240859307ae0f220b0c04507e20fd40b0851d02ca2e041f584490c1e08fc4268531046a)) (q (ReplayFast.packedGroup 6 0x208a65cc119097e13ba65bc3f309dd18062168600996b0f8c659c77109ad315608a81450fed17362e985cd0cf23152658c5a70b4a11a42318636800f064c00348cb872209fa3ecc0790962232a3b1c7630fb132be0c981a28f631e643d84cad89621e8a655c56b0ace00741e583c9085214c2654c4290791329e2628152992319746484ca58cfa0b8a621c4191885130626184c118fd328e2ce82110b7615343d04c9d8ad632660e8819a8f4b1e643d24c91836a0a62645c2b70cc5322627984ef0cae19e431b40e780f2039a341c68306ba1b52643c35b01ed32163d9869499031ea43cd4205846a081263fc5730af218da63ec497090e0eea63dc0c309051efe20e87328e9b1d343df4c7986b20b82639c45709011a161fc80f70d0a0b82636c4b909d931a60d5801c81cf04d425980e697c3102c5f044c7805a0f9c26484c710c20ed2633c35d0d060b82631c0d5111d1ab601f82b088db1034356846d09e9282e0308a0a88b3116431b4be18afa2f82630c2c301bd317e29484d697ff1ce439b42c7858e07da3edcbff0fb5315e2d38c558b4a18da629c0a70152313e32f82989897197414f4055804e102c2be822303de0ed400781bd0cbe005402a80d301ae0a6a3dcc7990f71311e23a83ba9157167c0c988aa9887167c3d14c4188160fe2058c40b0161116603f84589873006c0de40b18afa220a055c0b1001a02aa613c4c70c6d308e1ac882297c3168c1118be0913b009c44e4c17881a1a9c2e44c0788160f542be866c97ff183421585a30076102c01383d5113a0ebc02c83c701ae034461687030da208e42f647db8076102c01383d5113a19b41d7805901a615cc0f585930fb52fee016857d07692fc62b3859297d3168c5f0c60d0b992f6606b8c06964312b459047db8fb60f2a5eac5050f861e6a5e2c40b0af2174432b83b49717029414d47458cae1ada300c6c90a2d02f615880bd01820072102c0650e8a08122e0c4010d1618042e04b478026015a59dc19304092c8629284d8941710b460b48d1875e233e32d8580919b30b41e348cb8b3a064c39d8168916722cc10248c5911e0152459c77302d122c63148812915f0fcc2f3428d80260054447828d037e0e9405648ad822a1fda455c2350409227601d889c9153065400e48a58722184413e48198f0a2062430c5770afe18da3d5c4c50f5520a606887e0901f009c01d88a4900b1d3c25880e700061cca401c07901d5177e1de85df0f8a1e723fec0250ff91ffe0f7827e8ffb07bc02a47f780fa03ca1c5c37b07151fbe06988608fdb1024015846b07691fae21583c68fc307ac0f982b08fb7113c5ff4329884e0ca23d5c42d0f551e4e2168828877b0e7c1de43bb873e0eea3c3c42d101d1e163c987848ebb1e4c3ae46298fee18a239dc7870e751dce3c387728ec71e1c3b147598f0e1d623a6c7870e991d263c387488f471ffc3d140078ffe001a3bac7eb0ee91ece40288028eff20143bf475b900a1d6a3d4c7e10f651cd63f787348f331fbc3cc47338ffa1cca3d3c7fd0fb518a63f6862887c71e9c1f147a58f4a0f8a3d1c7a307c51e863d483e28e671e841f140078e66001a39dc73b000d1cde39b80068e6b1cd40034367869a0d9a298c4570a61199e16686668d7b018435e40f580c203d2078c06101e103de03080f681f3018407c40f380c203ca325c64b17f51c4e3898c768f871f843e148a7807600940f788a587aa0162451c02d081211a42bf83b4911312f4444489d87aa015a44cc47507c60eec3d187ff0f2d1f8e1f283ed09dd1f163e287e2912f1b042f0455381a6154a1c5c38b111f00dc447489186f608e413e488f80720ac22a9c55301511d062cb85e08aa7004c02a405f8f0e1d0202ec05d0012017a0e0c6550d6906ee20285530891003e0e0800f0375223622884ca911312ec31b47518ffe1d42443c403075d22165b18b4d02022e4a441c02d076121de34086d690eb1a442de48618046015242fc35b05c5217642e80ff021a2d4a42ecb65020e2d1a42bc6310b5616542f847cf8fee1f3a42ac44f0c6d1f2e00a81bc8ebf1f2c3af485389b21edc3d747d38fa61ffc3d7484b8812212c276485188d2118c424484f816e308a426c02b0769212e2348463109505ae25c816a90970fe4424c5ab0b5218da423c411174520de1ec882a90670484277482b880a155422247ab8aa21eaa414c6d10a39209e01280d703e2017a412c409184d208e33e82e0904311ac054481f8ed21f42194c55906512076069805690370f6436647b78ffe1eda407c4b90d92152428e480d824606423aac7e10ea91f5e30885ec8f571b2428e477b80760f541e4473f844209da1c7c37f071e0ac2386c5350a822f52385c535175d1c26384870b0a5a14d45f8470b8e122f942928be88e1314bc29f853717c11c0e60182b107920f2c0e483f10852007422b847e8d9b00ac204846b075d1a3e02c80570596036a336c027076115363e287d68a3f00b41d9451b8a3e0fb428d4531817e11fa28ac35d0e7d144e03e801c86cf19c436f85db0d850d1e04d832d85860a6a194c60f0891060646688af119e1bdc46541738cbe0a720b8c2a9054a05520b5c54b09e505a63d583e282530d6c16f404582e201140058011164e04a40b4818900aa31e40c08189030e01840b98c3f169605d400580170652) (q (ReplayFast.packedGroup 6 0x31a59dc59d042a2cea386c4b1020e0f8a299c5330e1932be10d88748ec71a342de44d9896213622dfc59d195e1d8c2df4cbb8b2e17e465d44d982021362282cce10f5904d609a84b30a0935fe25f80f4991332241fc452b89e22f8c086852b0d22261a634c1b718d130e60068c389afb0e1419e4d7b844a346a6bcc40d0b920fcc2764d5787ca35e23dfc4ad0b3e1efa6a0c4b3026a03a2613c4c9184d33a61f383f30ba1237e32e8298912f1034358812302d5107620e88968f231bcc3c842f591be0bd2670c3ff19d122e607d88b8800b1bbc6a04003800a000a20dc41b19c1035601180d49a7f100c6ab4c2386aa308a056c02301590ade15b8d3e877b106c1de4d29869634a2690c2251a410a1e3208286894f155c2534be586962f923d5c1450f5534f61938d3c82e70b0c0b943338cb20cca333c0bb1919193e32786669af30fbc2e74d778b3e082268dc40d1a3535d61c2827e9ae700ec1eb8c0c9ae3109460e4d6f884a153c60e4d6d88460f5c2234d6b897e0464279411d8d6204721eec023103a034c08a882907160f72628cc510bcd34c60128d309ad3159c5fe4d67897235962a584ee8af700a42bd4d6387aa19b2662c3d91989358625e8c7e823b12fc08e84f49053358402b882900b1358601c803717b21f8402e4d5f828a131408b80f29abb151c2244d53880e354a40ec02310391ff606987fc981b009460641a380b207740d14d5b88460f1a6acc44d0ed930762038c1c89c3025c00e40fd89c20fe2073c0fd01cd355e21183d3088d30263098c0898ab131462a4d55876a1d142e44d538c32111a5fdc40b17f5354601383d5075d353e21284489a9b113c23e4d4b8c260f642018c089a1f1094687476180f21d82611c17d072d17be18f8c228bd317bc1f785e89a9301f407848a9807e22a2623c417188d350e20585808d2f19cc34b48858c86350a42ec85d11090cb632f80a30659330e04d8cc29a8f18f46a2c2bd0cc5350e2db867305f61a52692c34b1a49057e1fb83f102be08fa6a0c63b0cc51e4615d863b05e219cc1b687910d2934fe32082829a7b0afc69dc659053134e610a8bba9a6f026c06d41278136049a69ac21516d134ce0918d2a9a6307bc0de4d2f978208545bd4d2d8ce21b12173c35905cd1f661ce8a18840700843ec40eb8ed21d3c103820307c200040754c4586460c9c6224d2b8d5613ca410c00b002e2082694c6750d89349e160865d03660a72692c67509fe1b12162c653058a19aa691c2c50ca60a62622cc4510fd345e3098cce9173345c46384d5117134861fb83eb1a3f185c35485ce9a3b1f4c2de4cc380c2049c0c28cc30259346e35885ce9987026c1fa83eb0586048c14d8cc30cbe13b268cc3a500b1345e68b84d109a622ea68bc83b099e211242cc4fb09fe216268aca091842017264ac7490f8d1d8609e8c950ec233ca60ac19318291abe35786369a2312e42128d109a27281c0c84d118a8e1472687c54f08893436161829689ef0ff427b4c298dda2a9a3e5c0090f95005600a8c2907911dce3b987e49a13108c1eb880d80760f223abc5670b210f7e1c2880c87bb050c0c5400387ba000c1ef8d0905aa1d5c685c7390411342616a810701d50506040814101e515ee14881b8815b01ec06780ac8aeb15ec2ba86368c430e241c286209a0f009c1d94287856e0a1a682c2c3014603722c4c1c70acb15942c44d0386561ae2441c40311050a4e0de800f032e0a4c31b43e38b3a085c16a83e30f421d5439c80eb0002335a673c47319cd34062b98579111213b267fc547088933f620183d3075d33ee1f3844499f3195c23846ad8d52172a01ec03d0d590e5e164839699ef02ec2404cf588120ed266fc01b037d32a62048acd804e0ed2565c41b19bd288e09280aa9433138c32b86b281431204654847e8133028404c801c91c72184470c02d0769237e182830b05f2299a46dc8db05ea2444175891485eb236c17782f51435236e4898a190602288a46cc1230675235e46b8a2f14420bac51548d791ae288c17b8a1a91af0bc41818a1882ab02dc0aa4173814605ca05ac0b9016a0072253c12309471aac2784493806200d4592448f8926128c24788d9091a236a247c495091e2b4a251c4931596235c2528acc8927124c25188df09422382251c4a709462bf2249c48b0922124c4714cf3806a106c0324cf1882214b421c4c8b8c82322a677c77d100133b601e83c899d700a40534ce98b2e104c39947d78d921f5a673c1310a3113de25684110f450ef601a83bc89e313c41f384f68183030405b805690bf19f442f482381ee208c07945078d82141a672c38504f5338e0a481470fc11af608c86bc99c311d466fc0350775337626281450a31336e447805899b31184590428b854e037206ac0d50516029a66bc59d0411174e01983ba8b97172c1f485d299ab131407a4cd3803a07441584cd18cf219ec1fc434d869a1b0a60fc40907f11cbe4378b1707651c16397872d0c9a307a33bc6770e0a1aca667c4050aaa11225f2c67505ad2cd65f2806b1669333633886c29997191415c830301213326315862f0a1a11fc15686d6998f0d141b64cc5880619b2199c333068d330e32c834690bf03b442f4cc18b46173a65fc6770dad32f625c842d07f1149e293843899771ccc3e885bc990f321c3fb482386b6) (ReplayFast.packedGroup 6 0x18ac43540b9817201020cdc56b0335143e2878c7a936f18d431884ca8f4b105c3d247e793a626dc2ed89d88c4f1c1413e43c3827204cc5e640c58a6200741e180c5090518163f488148b0f176430287e70f9e31642c386270cc51dc63b8876e93672e7416a8bce8adb074c2b6819a91930b7c170807d09921a12460c2ab054a07d245fc46708de1732445c5a3085a310243ec5ed0bce075c2ca47b98f723362438c849197921b610a88aa861f101c5a6430b90da0c3c188830b14dd0c3e4368a2f061e286a436c30506120c0451048678ce61a54432ccef05ad1a660e2824f008e078a312c2c11a750dce34c86250d350dbe19881ad1a450a861b982a106dd0c3618682fb14cd1a1e1f683ef0d0d218e62d8c8a90b3216446488bf0a02216a42cc859118213f4431424790ca091c433824b10d9091e12d82471115219643e886504a221c24d6c9ad147e26bc2808a44935b29044d684fb1365290627e84ff148129ae176830705fe29aa559c6e5156e2acc55d4b6f973208545b74d9b80760f54013889d00b230b46b483ca9957009c6554d658812359202dc02707aa00ec02d46e58d7e1b92373c6e90dcd35762048dc4969b109c5a645b9880216e22ddc3ff0b7533fe1ff8d9a8a67055c299479186821e42621c39f188530561078c14990f01f46434c73880a33fa623c4251ab91ab630b86ac8a4f0524293407b806e01ea002c2bd0009030e0618dd2817f02fc639468580c21a12381c03d0e052cee33f83f8915f0f446234747827a12cc2968a128c031d1c1de44738b0611cc3648601085a22ba3d2c3d10f491f5e21687d6919b100c6e448059ac6341c1f288cc8f7b16743de87b50e7220140318b3a9bbf18d42c04ddd8bce314443b4ddb8c36157a6ecc6350c5a11c26ebc7bb192e21326eac42307a620aa615c3c519da30aa6e9c50f18552d1e152823a95cb00345a34ac781a6047c0c54ac5896214942f2c13d14250d862f283610da92b0e5628ac7158612845724ac7891612345634ae3801a004c02c415586be0552562cae3158a12445744b1b95662adc55ecab316351b963728ab71566374a372c6e50dd61b7c55e4b1b8dee2c6a559c6fd0dd22aca6e9c6e50dba2ae2559c6f316311b9e36e86e71565361e1368d869957358c1ea803b19562f5222cc88908b11ec63d8841a9ba3009c33683af0cb615a42c04dcf885a17c42f586c90c4537362148dcb80760f246b480589b930f646874d6588d635926e3c009007e2fc41d84dc587b233fe2128cfe8d7b051435e4dc38c2634fa6e0c571109921464288cbc97ab358c4678d50969b182c22447fd83a615b42ca455388d6154a146c0231052034c3fe81ef0519284e20f847517aa2b2a4a4c57d1989236e4cd89970dce260a17ac8db05ea252449e82ed127d252617f82f3129127965c98b3d020a2d324eeca1313ba09244f24a13849e096450945a58b4a15ba145c2af0515323e25c8601191e1e1a65ec409197936fe5b38bb102162d1222bc457017e021a6c6c6b11b1936f612182769b77013c025801c94d30c0c1788a6899af2ffc66b41a5832600840d2495b92b60bdc4a447a781520b0c05744df821a137a2eec5dd0f4e1ed26dcc535087136b61f684f488230ff427b87af082124460c989109b130b0c6c44d61805a10241d84d5b8976358262bc41908ea311c360879b0f86140a488c07905aa1cd43b68d5a91ab084c46a40cf80fa033a46ac2d51ab51e961cf84ad0f4a311a2dcc68b0b711f1e46a8d0d1221080e20082028eb30af40ef44df8d22137a09acc571b59039e09a80e68a131064360852f08ea142209ac1350eb21f1a6dbc8050f69369e31986b49aef02ec2414d5b832635da0d2c2810349329e10b8da690672e5c07f8b668d5f0e442ab819084f7089430b827a81e703e4079811705c11a9635286ae88cb0c0c492417182e2062a104c46500fe02a2074c40d1065000607280e900020f8410440f7994e03da0f6c1ed03ce0ac21ebc03b07ae356a236c2a708d936960988da49b6b00ec1eb881c88db0a941214459881a11b427a86a108b1359625c81211ac936ce08f8385032135c62a38d708d5b08943564db187e613d26d7c07d022a029a6d6c6b1081a1742283c421096604f42834c6380460164631805c9b5308dc6d44dab870e09fa6d4c239056135762028d5c9b4f0b5466b800101c909ee1c3827a8e7f0e1439f43cb80760f2a6d2c22f19e516e62cb85f50b7113ce2aa840509e5368e221861c9a2f109c68b401b8522006a2a9c0230aa515ee1f683e7088d006e00d857a8aa704842a94da18a7e17fc21c4ccf8aaa333c09087e29b270e146c94d9f832202dc0c64d998c3636626cec0d300b9366e2cb85f70b7916ee2cb85f70b7536662ac844a9b2f0f9428c4d9597b223126c9c22104fd36460ea8cd298db10142a38c6c89470b540754125824a128a6bfc1191afd363e0cb801c82c305843614d8d824613c26c5c2bf0561025606581050129149e2a584b90f25136e348810709b51046208852684831c1c1204d89865a0a6c32c84f09b0f072c0fb4c478066311a00dc01b19d536162cb84190f45360e39283989977086c3488cba8ec7167410b87629a8303fc16a8d408a0b141421c4d818102007214bc1ad05820cbc14b4ce183e207a415840cf823603da03dc0cf00f6)))) (q (q (ReplayFast.packedGroup 6 0x308c28e414b82ea0f9c1f583e5087e079c16f832d058606246428cef087a036c02884e1012e052c145882d0e2233d461f855d0a420e3424081950c5e0a62416c17507d60b0c0f38cef0312036c04b828b087a1fb42b147cb9076210a37dc2fb123514ee5ce8499189109ce4a7898711ee246a0f2c6dd131105d616181750a760cb44bb41758a7610fc06c82df065a07946118c3d02ea09cc37d8843039a079437d843f01b2308c61e82688df720b419682df01b210fc0f28c23187a05d41398397093225bc37d87ca905b0cb416f80d9087e07946118c3d02ea09cc1cb82c30a7620fc0e6892f0402246c648884c84e70e5c139826f105a246c100892e905b09bc139826909322464100892a84d323cc0318936839b025c04f826906a607323e5c1ed13650e5e4a689550932253a0bac1e518460b0c06c843f0a76079c0c48cef072e0d4c0ba883d09c1079616180d9087e14ec0ce8097013e079c122839101be010c029804d10661f2c392871d107a00744168841108a0af40028c4d03c920f619681ab10991f2e29d883305860cb406c843f03ce0e4406f804d0f9620ee41d8499107d20ce0f382c30722037c02682c501b210fc42187cb89c206541c6453b858603740f682c3053618bc043865d0ca6079c21f8d0d01b20cb40298051009a036c1bd8a6717b209a40d48c2f169a0074263c83b1086122441e443f83da049e0c1812683db0b7c0f68097013634c20f6c2c303da036a135c84f16cd07b668682df065a05f40c181b5898e03d206cc2df058603ec0da843f0a76343414d80d904d636fc32e837b03da228229dc7cb087f06d429d883303120dec454809f012e10fc0e6c2c31b1607346c88278887f20cc0c4839101f6079c196843f074220e221fc833031222a404f81e7065a216c21f884c90b720cc0698cf510b62e5a454c0fb1b1220d2135c2c304d522866a480f11872343242dc85b020e2d440358b1e90b731c45944831832a06f20dac0fb058620c40c48c91036a1fb46c441b585be20c40be81b510732e5c5ab8107176120d659b89e4836b03ec19680f51a920f9c68681b511c120c641982c301b61f2e07d82df012e34c229dc0610f9614ec1fa83eb00c203ec19682c309de21741c888311a76088c681483180c20fd41f5832d01f613bc42e83f10a7609cc22488b91062034c5998bc89063018459b8b928a770fd41f5806101f60b7c196853b09ea07fc42e818911722e4a29dc2c3065a0fd41f580611a761f2c07d84ef10ba0e4421acbfb0d71079e0f38cc307d60fc416f853b107220d44188447108210d45d6483184e609bc4178201106114ee0f38cc307ea0fac1f882df065a216c139826f114206241c884ef088a14ec649889a9143079c030883290b7079c66183eb00c20fc416f832d088e1f2c1fa83eb00c213bc42e817d072214ec46188b51136216c21a80e316a114ee4508b91173a14ec5c948a180c2217459b80d31142041c59a853f175522860308b510a6a2d4a3e5c1891065079e5cb82c303ce0a6c04b82df068e1f2c0a58d4910662d9c4508b568f972e5c16181e70536025c04f82df05320d1c0c4837b02fa0e440698d490d9a362c4548bbf174a2ec45968b5707a2041c29b895e83cf079c196865d18b61f2a698cd4918d305f40a547cb84ea09cc1618d0d0f96303406e46f587d236c20f3c32d03ce197437a8d0d18b7027c1d94c499232253417d8972966701ac5994bc997222f8c0838bc891cf037c46dc7e118c51bd619681e70cba147a135cd890312036a0f3c2c30532236c14d837b012e027c0f3826904d6362c0ca81d518d206f20f3c8db05860a6414d837b013e0cb46c581e70de920ce4198b5691b70b0c14d809f05320cb4473839706a6312437ac3b3036a09e236fc8db18b61bd436f898898b7267437d898698930b0c62d829891cf0b0c14c88e703de037a473c2c306fa0a6c6318c6091430b5409988e69103259c4a582fb122d052e1aa814a874313c462484bd074213ba0ffc1ff1102228417c884499df01346424cd98d9a221c2b14cbd86ae362a06ccc2302fa0e340ca80d8996f0d4c0eb8d8a829703dc0a54c858312037a63dc04d0782010263ac1831a6d316e0f78c60987f0f5406f45f184de0d5c1be85f10c392f3e16180da96df2d6407f8b68966f2dbc59b810716812dbe0818c7494cf0b0c06e8bd9032a34c24bec29b0c5e021a4bbc8df1099254602983b281ef03dc078491d931a254417d891c9193074c46448f785f62dba16fc2c306a20b7c5e7829891930764270484f80de2eb216fc3510586232416f884f187e0b0c1a882e10c560a6c53384e0909f223c42748c9979e0d1a3fbc06916510b7e62d835111921fdc16f48c987da0f9c46444fb89f623dc4bb8501131123de27f84fd12f913ee47688eb09f623da62dc2c306a20a6c5e7c62b05c12f360388b82969b0efc2404abb888a2c9a55bc91b124a133c48c40d985860a6c06c865d1a61299e0ca82b0851731a446f41cd85860ac43f0828b039a0724270c09f09c128860e68a20948b19cc1a58ccd10220844642434d8cea326c118834c8a0b0ffc2824095803e118404a4a419b9a366a2d5c5ab07f1199633287bb0c9a172251fc1ad0c4928860e4801c8cc718f43314a1b92da12744c5467f8cfe1b4a4ecc3e9196d08162cf820490d7) (ReplayFast.packedGroup 6 0x9444b88955133a267c4c284cf0a660d34400869684a3036419682df197a362c1aa8041087a049c16181ff192203fc16281e5026e06a40f3833f044e0dfc4b5898713121b745ce838f04a2150424e805312bd0dfe1968041087a049c16282df01fe0e5c06c832d05be32f46c58355008210f409382c303fe324407f82c503ca04dc5be81a903ce0cfc113852b0ce61bc4128837f069a12644ba437f8de21fc44008d45180a128447f805312b907964b6898b093225fa09bc2c501fe10f40938041197a0cb409b852b0a6607944c241a98c7a19244b84137858a0cb416f8cbd03ce362c19f8355008210f409382c303fe324407f822701b209441bf81a901a60a6411683990c721c9c30a81f709e214ac2a0853b11d225d44b8813711fd15064768985120204dc4c4453b899e2f5c2a08be28a5714ac4b9437f858a10f4093832d01fe01046c5835503ce32f406c82df0586036c1bf83970aba14ec295c98709322672128cd8b0586037c1bf843d024e0cb4020835503ce32f406c82df072e14ac2ae853b133906a619681a9024e1f2c27080d300760942295c43d024e0cb40208d8b06aa079c65e80d905be0b0c06f837f0aba126429d898684a3049c19684f1058632441aa823104a2146c2958bef0d222fd422ac40b109909461aa8cf71aee115428e8425087d08c627c8d7709f5089e49588e5125224ec49c8931125e192433984ff0dc2133c6968499102224dc3d986930b6224d43908c3c81ff0b0c0ff8c91087a049c0208d8b06aa0cfc0f38cbd01b20b7c196818901fe0e6436d87230aea08c449588e5127624dc49889350c92089c47d8d450fe2326c6968ccd09f214042ea85d7125a24cc5fc86350b2508c6161832d067e32442ba823111de263c4b6898b0ade04dc48181ad14362304029896084630b0c196833f192215d43218251132e23c44cd8137044e241a09bc1c5057a35143f88c9b054634b46668137027608c45e1425185860cb419f8c910aea190c1618605133e089c48681c5057a351412887f90ece078c02180de844f06b411346058b62176c1b388150fd20954301457592ae268449c8973131a26644ce86750c92176c361881318b2351424e890b01be014c4b341ff887a049c02081e7197a036416f81ff0ae22e5c2ba86df105a062407f83990b961b6c37d86050b6e2e22302c9271242176c1b385b10c0a180a416c32d189215d427884c90df6133c5c146fb92ae080449246df85be079c020843d024e2e5c2ba8249065a0b7c020843d024e03640f38b97189215d436f82fb0932246c07f825512411b7e69182c30ca60a6c417890f049e23e40d384e1009607f20ffc1ff172d17c64928919124e244c487892311f2191436e834d0fe235120ffc43d024e01046c582df065a247462481ff03120dfc2648c3d09320bea0ffc2c311be197414d81ab058a0cb416f8041087a049c62481ff0586037c27082fb009a127444042fb92aa267417d89228aeb24a449c82fb121d15be31f86451339058633a8989125e25ac4c28983120218fc2ed81611a8914ee61e856f131224bc4c286dd173a2e3417d824f123614ec480456f893209a22aec96b125625cc4ba86e1173a2e34624824f11fe14ee0d681f68a671bc4370899e8a5726744bd848912e513264a786fb130d10f66c5835505be0b0c21e83e718ea03d221fc43f00da01c45e9443d858631d421e443f97022f4221ecd8b06aa0b7c1968d4901e203d468680850992238a07fc1891b0501066c5835505be0b0c07d8041031203fc6a480da81ff010406c818907321c7439281e7197a0cb416180fb10ba1bd411485ed01fe305c648840d0b9d08a61f28dac808303ec6c5835503ce32f406c82df065a01041cc843d1a92217427889d90fc61a9c38d85ed01ff08a421f8533042e03fc5ad852b169503fe10b80ff16c214ac5b5453396fa08445cd852b8bf208c450a443f96de2e620b6c16d09a2134c576416d95ce1354584415982b205b44df84d5139910f60208bce87832f345d541b581f6362466a88348083362c1aa82df008203ec686832d036a22a2020cd8b06fe03ec1aa80d905be352406980410747041c1c6cb29051701a45c1410781a609cc08380691645041e0838069163d09ce5be8107169507b64fd84d5141903a61f283e70a39010606980fb065a0b0c27886591a7601040cb888901d1010607d832d0fc6276427880d3008212f4074c4ef080a2c9a020c2c31a761964069832d0d6a317420680e909c212ec44480410aea15bc1e08aba83cf03641a9823a829f05f41aa814e82970d4c0ea8d8a81b307b40ba814b01b105d6161809712f9052e0ba81e708060b0c02680df06f600f41ed40d982ea079c1d183eb003a0f9c1f283e91882102421f814b01b20b7c19682c3051630fc1bd8391058a362c35c819516ee08ac1398bbb172e08741c6853b12450e365cb821d0d1a2492145c2df087e05d41f281e718d20e8c1f5801d07ce0fa462084030812052c06c828b0a320e341bd83911b161ae40ca822b0e1209ca1c6c17507ce079c1d183eb003a0a2c0a583e505be10fc634851907d23104201840901b20cb416287fd087a32f41c68d8b09f61ae42f886df17ed10f60ca8d3d04562d9c139853317222fac2958be68517052c0ba83e707ca0b0c6bb84810c5e0a640ca8cbd071a)) (q (ReplayFast.packedGroup 6 0xb0c16f80d900820aac1c9818902fa060c01e804701663434074c1e901b902ce19684f1013e025c6a480d3058a0e8c0594047808200f416180d905560e4c0c18189072a0b7c1968d3b18d61c5c38d81b1012e011c059c7cb1441011e155839302fa060c6a480e9016500f616180d900820aac1c9818302fa0e5416f832d007a011c635871b020e02ce0698d4904e602cc5c1410785560e4c0be81831a920e5438d80e981a6041c3fb80b3999e2c9a023c03d0586036402082ab0726060c0be818905be0cb427880470ca60a6c6a480d30166041c3fb40b38586036402082ab0726060c0c4832d09e205f416f8d49020e2e0a023c2c301b2010415583930306062419684f105be011c05980e9152e126454f40e9807a0b0c06c804105560e4c0be818905be13540748a95113e27cc5c1824f14a607540e884e10536121c3178a8d036a2fe2074c03d0586036402082ab0726062416f80e9093227c2074c4d50586036402082ab072a1b6c1c9817d0312070c16f80e90932226c5c1825904c6093c5138a9314a232443878cb703aa07445478a99152213846a3834f05361fc431787cd193606d42b28d2d076e14042428a8a81d312644dd40b3808e0b0c06c804105560e4c0c4803d072a1b6c0be80b309aa191417e8673024e201c400880b18b21df43ae80e90536197407f81370932269c6a389c8826f03645be803d05860104155839302fa06241ca89a904c6274438788a913ae03845f240ff8692327a074c1570112044a059c0470586036402082ab072a1b6c1c9817d0312070c0748b0d141a2734463863f057a0d2407f88c9161635143f887f90f9a0a8c3b380b315fe04dc14c819d03c201a43ac41378c5e19742408b09076e159207fc2bd0586343414d819d0cba2c246a387f90ece078402180dc81d3011c16180d900820aac1c9817d01d212644ea40e9807a011c07182df01b20b0c02082ab072605f40c18189065a13c426880e91a922f2a074c2df01b20b0c02082ab072605f40c18189065a13c41ca829b0c5e22a426880f519aa0fb41f38baf078213fc27e844917f21c3c5834047807a0b0c06c804105560e5436d839302fa06240e182df065a03a45758af7150e271450180e3057a03fc17c8a3b19222bb46a387f10ff2326c3b387e91a4a2bec3878af3086e098c0ef80470c0d03fe36d8b7d04c62bcc3878afb1a4a20645f240e98586036402082ab0726060c0c4832d09e200f41ca86db02fa0b7c07489fb15d226fc540863b0692038c17e867305ae2df43c0878504b231644058a351a8e049c648816c81d300f416180d900820aac1ca86db0726060c0be82df065a134c07489c3150a0d2407182fd0ce60b5c5e387851a92202c14d8639024d03a601e84d30586036402082ab072a1b6c1c9817d03860b7c196863b01fe18ec26986db02fa35143f887f319361ecc09389b901d21c3c54484ff069e34b2074c6db09a618ec6a287f30f66049c541843701d1049e17e869681ff26944f7834901c60bf433988650d2d03a631d86db057a351413187f916fa1d9c3f482fd0622077c3038a25008f06742d7822c807b0b0c06c804105560e5436d8393030605f40c482df065a0b1401e8689008e2534474896b12e223fc31d8d450fe21fe464d87e91a4a25d4387896f04c610dc5be8607189216c4648896c808f0b0c06c804105560e4c0c18189065a00f434484f1058a0e5436d817d03860b7c2b780e90e1e03fc34481c3058620fc4c289831202351413182bd0fe21fe45be87cd0ece1fa426481e30eb232440218047033a25fc4af8d0d0b6223243038981086215941db83da81ff133c24c89971212098c5c140e98db60cb41cb86890ade055c19682c30ce603a44768985131224041a482bd1a8a1fc43fc87cd0efa326c15187670d8a333409d84fb0baa2f942648c9103ca08c41db8589047e260449783bf0d32257a074c6730d120cb427882c3099e1264479899f121213fc69288111026205c3d987cf0f923014243854505f625e424b8c9112ca079407f80e9024e120431788e10531049e1db83bf0b12264207fc07117b900f616282c301b201041558393030606241ca832d007a14ac38d896f132e12644c1403d858a0b0c06c804105560e4c0c18189072a0cb42f9803d024e04dc69d8c6b0e0e065407f84e1029624ac4978499126d04de196852a824f0b0c06c804105560e4c0c1832d196e049c49c403d85860aac1c9818302fa0cb401e812700c623d2093c183031231ac3e588c8807b0b0c155839302fa08bc2f983950db6060c0c481c3024e34ec6358707185e034c2f4803d046205842f98255166201ac09b41618bb617644ca413797be2f6c0748d4e824f2674485898713260af412784370b0d03fe155801102be30ba020c2c301fe196402087170cd1010606c80ff035210f409380411b160d540f38cbd05be04dc0ba838f0e360cfc21f86db08960cb416180df00a62d9c0b2894f02c226220b2c165093223a20bac0d901fe06a4635843d024e010419683990f96034c0ba8b27013e0b0c69d8659065a10d420284ef0fc6333c22284bd11120e8435a8d8f032e31ec2d241a983121c741cc4137808210f40938d8b06aa079c13440ff887a049c0208d8b06aa0cfc0f38cbd01b20b7c19682c303fe324407f8227058a07940d4813716fa) (q (ReplayFast.packedGroup 6 0xc9c1898323058a06240b2871103ce07944cb892113362664339813b0fe218ec4b78d45120e060c24e896282770d2c3be8c9b04022f9469486c3126a038427c85d5029e08f447881c3039604ec48382bd05450796161803d05d20c9c189832506460b140c481650db61c9438881e703ca248c48c8925124e18ec339834b03d21fc464d86c306ce175c4878cb7123d07a64918d4511f2060c24e891683cb0794161803d05d20c9c189832506460b140c481650db61c9438881e703d226744b989a103fe1fc4107890b030612744b341ff8cea0d2c64d82010d8624e42eb8cb7132507a633985b50d2a15bc31d897083cb0b0c01e82e9064e0c4c1928323058a06240b286db0e4a1c440f38807101231643f481e503d2083c0028201126e32dc0ff420f807a1b6c0c48165058a0c94193899d035225ca0ffc25b000a16d44c8899f0bae180a0f4c923000a24920f2c80119360b0c01e82e9064e0c4c1928323058a06240b286db06f21c9438881e703d2079449388f90696333460185d7123d07a648589a118060d2c33a86c30bae264a0f2c80119360b0c01e82e9064e0c4c1928323058a06240b286db0e4a1c440f381e9121a07941a58ccd196e175c48241e9858600f41938189070e01040d98d27013e025c06f825f008a28840cd8dba83cf244c4a9895712b225344aa85b50ce215bc34a880718b2001447e8183093a252a0f2c20111f5071e12d82bd03521fe43b387e903ca295465b8a9b038e078c0218c8483cb096c2ed81c50c0608543ac41cd807a0c9c174834b0cea03fc5f28d290d86038427c814f0fce274c65b85d7139d06a631f8d44833f079406d416d8cea1df464d80ff17ca34a40b689c48307014c642416d81c213e40a7415983120b0c06d8159007a1c941bc818902ca0c8c192832705861bd406f8d1b007a0c9c19281b50522025c04f80410cba0b0c0cc858082b305b40ac41759a860eba0b6c18903cd056601e83871705052e5b9820f170504ce27c8c25135901460288b7281670d4c0a58cd280830104682803d064601040b980b31b1600f402080a305860ddc06d40b3804a060a020c04118b600f45e783850165049e51081f68167010468383ad08062c9a020c2c50081014610a8bb2808305d401e8323064a0c9c1618127008202cc64280df044e0142059c041024e06a40ba803d06460c9418983270586014c05982270312158c06d8443012e2e1c1ba827901ee03a441781cc8167010409381a9007a0c8c192817506260b0c5da8b83070a036c5b280970a8634c46348b53026607a44d74051870a2e0a020c1a9024e01440208175176101460ba82c3031207a46424041816600f41928313064e0b0c02880db01be025c148805303da31a4020819f1a5e2d7c5bc868b0a7a05644c3404182da0102028c03d070a02cc0ff805300a230d41bb83231062362a0ffc03d070a0b0c06e82911869049e0ba80b3007a0c8c1928313064e0b0c1228251031205f409380dd052235240ff821904b207e40f641ff844e091c0ff89af135612644d84247944e289424c8a28844f2adc12382271485091e26a84d3146907fe5a980e31232248c24c891a824f00f4128837702fa062412281a902ea0c8c1928313064e0ba4029805103fe20c411d8cbd048e092412c812713460d244f041ff807a0c8c12880d300a60ddc0be818902ea02cc1928313064e0b0c14e862f03fe086412c81ed849e07b426984cf11fd093e5018a0d09a2242a0ffc0d3009a01440298bb103fe021c07a83e71599091e12389dd176a09544ef824f142d095637886e11495094612281a902ea00f4191832506260c9c17482c301be0e6c029833f06aa0d5c1a98251024f092412c89ed13c6268c47d89eb13ce27844f486490dba16dc093425183ce07a4123cab7048e27720f4ccc50ac506a60ba80b3007a0b0c1c480db01be027c04b8053009a06a40f44219976608645b941e986460c941488379070e0e2419381e904aa07fc128821116f109565b08539186a2adc51a84d5148509460ff825904322da429c81ed83da24020ffcab7117207fc123c4d3044f134451d41ff99a627720f4cb8303cf01b45b241a9807a0c8c19282c30712036c04f8291012e0de41c3817501660c4c19387110e4a057c66980f701d22e1c5bb81a90be1057e022815f048d079601e8323064e32dc6c588c903c3091c02241d587ee00720e8cd3516bd06a610c8bba82eb05d40c48165195206a20cccd8b111e066400e41b587d60fd427a41a982ea06560c48c6082eb00f4192832709e2341401e8325064e13c40b98323004a05d40c1c1e9106105d601e8161007a0c94193816509e103a60748b5682cb0b0c05180da826f0a4406d40e981d22ec2059c0b3013e028c06c40b3858600f4059813701b605861bb8bd8826f02cc01e8c6106ee362a074c10116cd02ce16180b301d2037404f80d8824f038c43340e99a0a02ce059803d064603a40b98195004a06f2074c03d064e0c8c07485a308161742074ccc501d1041e29b8525177103a601e832305560b0c19385cb016618840748c6301b503a602880d988160ed2059c2c30166013c04f80dc81670b0c0598173014603a2059c951007a0c9c19185cb04ea0b0c0fc829101b9011e02384d11585011e56184d5161a122457f4041931a25b4267897e807b) (ReplayFast.packedGroup 6 0x2f4a0f1c16103c329fc2f78a5883bf2b7456b844b086e2e420ebc53716b903364a283b912850016066800483ab1be437f826115c22b7c38989f683a3179c0eb85ec8217042c0868b3c8093102c1d740338066032c024417d804e221a0b6c17d02d907361f68cfa82ab05540c641c79aee143c0c541c58aae34aa0e1c6511a2506ee3dd8c9719e906d64448c888353356c674419f961e2c443798ab4833322242318849183d054e15482a502a50656049828483072864311867b0cf2110421d83f882fb05f451786dd145905f637486e3149105b65268a310de6292a0b4c4c11115059e256868b18bd059604d8d0c827f0d2416b813f0ebe1e0a0b0c1c5049a077a0afc4b91a65025603c809482b7009c52041599962305a0a8c67301fd053e30781ba8297101c60c403f807e163c1e441378c1617b2099c3fd10a610e2094c4ad080217043458529024b32cc3ea4101816a036a07ec59d042e21d207bc3d91aa5038627380fc81bf0aec067c15b198d02f61ab887681430d7c05e409f8c8e0c0c14140578046015a04bc0ed0251014e5048a070c9a1cb2028c44f014101361908ca4808f14bc023404b8b3e10640b4404787a2315a022c54f1a9d01063728b1b158100f61e78438800b010416180df007a0e140228041000a0b141918325064e0b0c68280dd013e025c148804d008e28840fa4047807a0c9c1928323000a0e140208d05008a0e3411381ed04b22e1a022c041000a00f419283271a0a13c2020c005008200f419283270586011c1bb80d31866011444784f1036e349c68c404580820b0c02380d3186606dc693803d008a05841d2803900b1011601e8047070a01140258b86808b0b0c01e8313064a011c0be837701a6010461981ab036e0b140028385071201140288d2713f10146447801d0a62335422b404b80820b0c02380d3186606dc693803d06460ddc1c28005064a0c9c12c8227111e01641ec83c0808b349c19283270022011402c83a50f9621a445c8259188a2ed2023c03d058604dc01e804706f20e1c00282c500820c8c1928327058630cc0b98125009a223c025404d8f9622e40a5887910f6126443f404b858601046198097013e05cc32e801d0ad6012c1ec8174809700f40238387087d011e161803d026e010432e82c3186605cc04f804702ea0f641354047807a0c4c19180410586014407083251866025c04f81730096001416283270c6a18c42b3856b1a620544067835706ea03dc026803b19ee146c0238231176d011e2788053008e052a07bc03d064a0c9c00284f1058a00743e588b902ce2fe442c8bae819f362c44781da80a713c41138133175d014601e82c3008230cc04b832706460b14002804b02e6027c02980cf009a09e464e83230cba0c9c0ea80511a86173c2c0405186260dd419280f7064e13c41918631033236a436a83f107d61f2c0b384490b9e0144384887a819f0dd446d8c3280a70e6c1a981e100a60134225843e80a70aac080404b80820b0c0d98d27009e014c0b98097075e033c025804f07d604060cd801c819f0aac0f5839a8167131406740058586062406d80050312059401e8325064e0b0c0808c8507b2158c2b086f5045202ca080c09f000a06240b28cd880a301440e88101169208545ac40b3836a02ca09dc8e701b503861a9826f073502ce25c8c1e800b057c0ac813b016613540708711007a0de41c386db03120594162832306260ba46c581c3032a010c0b685b50306067c0a789ef150a001415e8c64829f06a431d8af9029e2f94577877f196e20441b38a5c835319cc34a8867100e0d2c62c8af9000a28120cfc10116c1060e12d824b140228144f789e30c7632dc52285d713f905b64ed8a3d1472289400282bd0ce218ec1a587f10ff21fcc64d87670f661b0c0f185f90d29057e01e83250082349c04b8159027613340c483131a6203a20a7c34b0bae2f9440c8ccc816700f41bc818902ca010419380b31176053c5018d27013e025c5108d8a829f00f417483270312059436d813b01660c4c543871115f605b43b282c515ee0c8c51d80e106f20b0c12d82bd01be010c0f181c31b1502ce0708711007a1b6c162832306260c9c16180b314562a7c550814f038e27d20a7c03d064e0c4c05982c5153e0b0c0c1849d14f902ce3888189029e0b0c06d803d064e234c1918a4d0586027c04b80b3040229920a7c0e1027605643888725007a0de436d818905d20d2c33a814f0fe206a436188110efe2f94080819f1b16057c0e581cc82bf00f419383230e4a1c441bc838702be062416180db012e027c388872503120b0c05981cd8bd22daa0cfc725007a0de41c381890586300c0cf41a9858a00f419385db0bae07340d48a63196e2c4a0e6c03d064e0b0c0e68a5f03fe283a0e6ccb7180627aa0a7c77d19360732070c13b02b21c4439286db03120594162803d06260c9c17481e703ca1fc43be8c9b01c2135458c81cd1539038657a8a830cea2f9469480ff01c213e40a789c083cf2c5426a8af083cb04ec0ac8725007a0de40c4816506460c4c19382c303ca079c0f484d513fe07fe0e58d8a83d31c945798a110306127456d41e783ce13545238a6104022a720f3ca3714b6080454141e5807a0c9c0c481650e4a079436d8d4483cb18fc31d8af2827700f417483250db60e1c1bc87250586))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c0478ad70123129446e408f809a2b7c0278a3303062aa40ab808f15b202440c2817b11ba26f404982e905fe0bb41838a7114fe2b841608659053604541724093868a0aec1b4878d0ef2192c538809f093e2b2432f8092813f02940fe40918122023c554804d15be0aec0278a330306055c4b48305013e0a841b486fd06862b7452c826d170d027e182819d15b222dc3c687890f1e1de43be87750c96087c53885af0b6616dc16081a703622b7457087190a3e2864337867d14fe080407f8a59137a072c0504091809a2b7c0478ad90c7a013c51981831552055c0488a71013e197c32c8ac915c21bcc18385b705421e2c3d9849f0d36237426a823a813f024453882c1009a2b7c0c18aa902ae0a6414e82e90112047c4b4809f14fe0c6c57086f305421e2c3ad80c302261354564409f812229c41608299053a047c4b4808905d2013456f8aa90576060c0ab834106d21e2c3ad80c30222038c5644091811e2b64554804d15be0aec0278a330306055c17f864b03421ddc3c582a106d21bf41a18add14b209b45b6408f9552013456f82bb009e28cc0c180df01da1e343bc81ad14e219041428089011e061446e80911592196c049c4e503fd023e554804f1466037c5cb8aa9035a29c40268adf0c820aec0c1804f1466037c076878d0ef20a144b4808f11ba05fc4de80931592196c04481510f161d6c0ab88b7067a027c6ec84710756114c0e48c9900c629620e4c2cb016a36ec06e41ad809a2b7c554804f1466037c0c180ed0f1a1de40a8878b0eb6055c16088df1a4e022408f8969022604440618ac909aa2b8418d8a7f01c7038c4de817f093e2372061c173018623720cac4130a0905460ce81b3056e29c204fc4cd09d2138c4b48ac90c7e044c0ca809e81db0aec0ab82a106d21b6c37e86f306862b745708a590b86195413680ed0aaa188a076c2bb05420da437e86f306822b745708a7f0b8630da06fc30702a22b8204fca7100a70224693404d809e060c554804d013e089c51980df15c216dc2b8830702ae014c56e85cb0dee2e64150878d0f161de43d981ad110a0dcc5388a7f09aa0c644b440538e3e3082026c04f1466060c554815715ae014c389886f15b207944de81c905da0c1453f896901da0d6c02641c995ba16cc56b843715521c040c1815705421e3c3f4860682a30ba417f8a7103661892029cad7059a28cc5548ae10df20c1c150878d0f161de43d98053013f21bc56c4053860e1be432588850b6e29c453f83730ca6134c267896915920c645c5404f83062aa40278add013e2b7c0e48ad708961c0421b805315c21cb40a88b8d0c9e077c1128ad90b622fb2029c04f15ba2aa40c1809f15be072456b81d503be0cd4029819083ab0dbc538830112d208640f289bc83930b340e486db0dee304c57041c982ae037c570815105421e343bc82c514e2089c0d6c647056a332c1244151859a0ba418181e914e1037e38a8c76813f013c56e81831552055c15d86fd013e071c0a88a710f1a19043fa409f95522b7437e82bb0cc2055c57087290c762e341338a59194208f2027c1831552055c13880df15ae027c56f82bb0dfe2e3439581c714e205443c68779093212345648acf0cae113c25288dd04e2013c0ce81af050e02246b0847082a308f412381e0809f0b2c45b81f703f20abc15581c9009e36ec38180bf03d9027e06f8ad704e2060c55481570e262b8437c81e7058a29c418182a10f1a1de404f819d03f208a4027872e81bf2aa406f82b5057629c41078ade81bf09c40c18aa903aa29c416081ad038e2b841078adf0de6092c564849f11ba06140bf8969137a0c2406f8b7d0f120c5c3be815114fd092e32f81730532237419780c38316030c24a8ace841f1c7c61e41d583aa191c3208ae10e262b7a0eac1831552055c13881d515c20c0c10786db0e3e2b7c43182a08493065446e823b830a25a2107cb8d0de6308456f41d58e32171c0ea82e9066a0c7c4b48a7f0682083a0eac6b916fa13a4180896883072aa4130825304ca09744fb8a5915ba28cc124823b0db6075456b818305960b3446e8adf0de62b842e3824b0d72138c0fe424b95520974519826113ee094c52c826515ba092411d81d515ae060c16588dd059a2b7c3798ae1066a062c24a8acf018607f624f8ac8838f0cc451f41839552099456e826113ee094c52c825d1466092411d81d515ae1b6c0e58245116e07f46108adf0de62b842e386230c3e060c2aa854f0876178c56486b9101a0cd40e38489159d0926159824a847708ec3c68c590ef22aa41298a5904c227dc0e5825d1466099456e8245168e072c0fb81ad049229c2126c66315b109266458adf0e262b840fb819d013d08ee554825314b209844fb81cb04ba28cc1328add048a055c12482cb0476092e15a8a71035a361a124caa904a6296413089f703960974519824502ae237415c823b848e29fc1ac823a848f0d041b682e905d60bc45388a3f15c1025e18e8096847b094c1a1837084532b5c46e82290463129456f421985d20862114c05d15ae237424d8227962e2b2210cc17915520bac1818a7f10be2b82107c3690f1a1de4142819501122b2427187d883ff12540fac471089e2b3a0f6c48d159d07a632981ad0531079e15a82c514e10796291836500a604c4291844b02ee2b7421b8365031e) (ReplayFast.packedGroup 6 0x2ec41fe810f0475090622f845d0c51078601a839f03c22d1211ec40b053e197c2bc8acc83c32ddc5ab81e1172d0006031800084132eb40fbc071170d078e6b281f683c300840c982d50426078403c81e283ef009c0698121041211ac3f6847d03ed01f603e811518a5075606781d484771ee420d407f80fe01f4265423180c2144a114c2ab18763142113c1ef0e7d087e148811f19d50476206811c843b168c30485e684331b3c42b420f8962136a100c11705b603d20ffc46317f507f60068cde83b312bc0ec41e7912e04640f341f98e0a232a0fbc5790ae611620d4c1a909e907d61ff83fd1765035606a888e83db089467241e9897e05920f3c6bd0a96051466a80bf18ce146a0f2c6d10bd9078e39b83e11a15001e010800680971cec02541e1820601e40c982d50e6a1d4c40140cf885a033a086c0210219077e3b9841c83b702fc07c41d98b421e8a0eac42d18360fe20e9c56d0039072e30681ca8363009c0f781b082b30e940ac41cf844236aa047c035011d06c6204822317f615f42318cb10ba21a840d841cb844a1a8c66041c983661f4c07e408f846a167c04741c7842622aa0e2c8ab103e33fa0dec3cf0e8d06de25985e4836b000c38641b387fa36e20d2c213034906c60de800f032e197c31b41af839e30ea0d6c8d10cd906ae32d885480b70f5c6848cc5022635a4616805a834f2bf43748b00834306840d38ab109162ab20d3c4a109222aaa0d0caa7154a1234551419d858206cc46f418983a6076400e418390ee2cec36b417f873e12b444c404f998a013c089417d8072076a0bdc42308060f4c1e38dc7078905d61c4873082df0e24395416d869e140469641678cfa0d4418a82e082cb048c0e241618802059a07ec40101f9057e1128d1e82a315240af404b873e012a09bc30706190426375810882270f640be403f885600fa088c4010f7904361098910821317cc55e40ff8a92323a076c40109bd038e2008cae81bf0e7c6c240d18ea21dac65340cf898616aa064cc81095102463d88cf0810f256c175830312ad01665bb821d172d012606980d10192009c466801301be152c0c2817f03121544067805900920f941f383e90816038c1d98453073a376450c84710cbe19440438cd506ba0b641ac852100a22ff42f68091181a09c40768d3916ed03b60b68b9d0616245423287c681c7009c009805903ba033c20583e707f60f941d48d2701c6021c22b862f0c6a148433b835d067201640ba81af05ea2e5a071c57119aa021416e82d910c22ddc5a28b9717762efc01082130d1a16fa06fc0d301a2009c06f83e5085210b41d780cf017e114c0438119028a35fc0b5851b06ba09040c640df802e034c068802701be19b41d780cf08d2114c25c8c1f010e15a408c81b481bf004c069802707ce102406f81490f26146405f83c900b237341d98dd917f9037e205801301a6034406b802700b21c0c67080bf19ba021c317863508a616041d940498026034c06880d7004e152c02c8c030092033c1f283e70a42203405f40cf804e19b41d7865b08a611c2024c0d101ae009c00980591806154400b80d3119a1444286850b17b220a467081cb01be033c36a83b3009221aa06fc88b1b9e036e1f48dd0819f1464290854b0aa20e7436a40c399c2336a05bc62f1b4d02d608b814519a902962d18427026d027e0338b2c813701a45c3408980da2e1a029c08900a604340848b40812f074461d85e6812701ac59640919992188c2f6408f8832177a044c0531672043c5b2405396c6042c5c9403780c200dc6c0404f9bb2233a026cadf15520aec0478a71009a1fe43b3804f00a628cc04482e901222b8418482f112d229fc04d8347052e059431589f7033a058463c8a5881230b0c17482bb0666071c69d896913ee067417781e28113014c519808f14e2013c1618adf009a1fcc3ad8aa915ae024432c8333066225a4196829b02de2b2404484d1022502460298a3315be023c538804d0fe61ecc5548ad70dfe2b84395863b173a0c5c1978a7f12d2134c34b4053809e2b7c0478a71009a1fec39e87f30f661d6c5548ad70dfe0aec049809115c21cac31d8b9d00a625a418c8a7f068219cc1b582110d29014e0b784d305420dcc12b85b713ee044c0298ad88123024c199896902de0242049c307060a2b84199896881230974150404f95ae08c446e404d95ae02445548ad70dfe126456488b7058605cc051804d13ee351c56c81ab036e02d4027404d89322b24051848d159e0b2c05d804d01b5023e56f8aa915ae1bfc6458adf15522b5c25288dd011e1bfc15d87fb0e7a024c4b4816f019e0a841b689bd067e0d0c05b8a5904c227dc0e582cb0561024e3fd873d15be023c37f809302ee0a82049cadf0576023c3fd873d0dfe05dc663836d137a0d0453f809704ba28ca047c301060625a457084a509322374564848d013a13ac32b81f4809f123406e8acf00b200ec333404d83062aa40ab804f1466013456f82bb011e2b5c37f809f14e2024c4b48191060a0a843c68c5909322b240b981b30499027e37f82bb116e190417f82a10f1a1de432582850932129456c808915922374246865b159e113c6188c2d0cce11c4438815a8127013456f8aa9011e2b5c37f804f1466055c049833301362b843958d27060e2b645ce85b706321e4453f4093809a)) (q (ReplayFast.packedGroup 6 0x2dda01ecb8f038e2dc2003c431012602b4104801b044a0e14205802700a2001c2f985fb0ffe35d40f68bbf03e607ac0af86ad0d5234840cd824307e6169c05080f5158e04d2003c431012608241c2841307fa001c02587ad168a0784291803c809710c40498209070a1d0c5a28ac7026208d46794007806a104c03b8235000e2ddc05883cd0365001e2cf839f08260ff40108193000e1f742f086bf01022d5c2588079009502062188209070a045c08a83cf018210e2003c3fd000e13dc6568075176e357c5ab4077806a0e7c218809304120894174815708260ff401387af0f5a1d0c2cf8235188607643df8cad19e612ac5db8b57026201dc6af80f504022ddc040808519c2093a03bc76b0326001c1058077027d006e5de8bbb00a2006c1e785f70826093200dc051073e17dc2cb841300de2d9c0498431041202640f782211b26006c30e83cf08222edc5a2824b020a2d5a04cc39f16ee165c20983fd032608540ca823511661a2c25684b1177e2edc1258b5680a32e9400ac01501260f5401d802708620824414881d101e0ab4155805117e22ff46ec8d06802b024c1ea8027002a227404c8dcb02b6083a04cc03b07aa201200ac09300760f540138429078e11ec44e8dcb0d1e00543368d0707d6026212dc39d08e216b422883f884b3048c11286b11afa0f7c0b98d8c84af1a3468e418d8246359a0b3c1190a96051466a816b02ce063212ac193042a22ac0108bfe832f18440cb410d96ee2d145ab810d172d032623a80c88353102411286b1024606a20acc6a70c2e155c0ac42538a5a2eda09ac225070e09ec09a82e7066d04d66938c3308da09da08ec11d05b611a42318c7f02690946296870a849f21841494115844a1aa430b81150679075601584550f4e07540574003972e2ddc0018b56849b07245cb41e997f615f445f40038962167c46a82130e72000c3d0419d842e06720dac40903d101461ea803b0ef60f2c028820e824b1b040da40e38d220494071416d916205b2099c3bd08e62b2a082c53508c212c4082813281771cb43988c01058a02ea125c3890aa2087a0c7c691073e12c465687330f2e1ed40c7421f828a045c0c641518812054205fc551028a1af408c821f017e0634383851a843f12e40a286bd1ad602fc6cb41e181a6087a0acc1e102b22b42124c7570b2237641da42478e9233ca10fc11f032108760ad8d6284330fc42b3877a83870f3c5d241758aae048c1c481750386129a107c3e51aa105d62ab86ab02e9050e3178dde81eb050c16c80f4840b155c09183890d56367c0c88731059e03720ffc281143906fe1ce81aa831f063c63e84dc832f1aac451802d08120e240b284a70aae12f425d88890e6221840cb82c5162e06fa0f8c0d3043d079611188a3081615f40ff85cc83c3102c6808d7883bf15e42e441d58afa237a0e5c67f0da61a041fc41b58b3e06d460a41c58b3e08d40ef81c680cb08d403241b58ee61782032c421027a141c64a8064835f10840c9859f046a084c45940f5822e03d200dc11f01a6006a0cfc3ed1bb902461e78090833b10040da4195842a0712007c7bb001d063e200820e803f0f4400f4185881e211a0bcc5f7032900ce1ff8da0803f007c019415b874a056a0b4c421040904ee0c2805c811b18b431886b680e32e8459f8105169d01ae046806b00e10136026813b0dce30a209dcad715aa1b74569400f987a3084007413783e20a241c180d705a104561628728821f2e442968b94817702ec53c8a6d05ee2ae2084cb97168a043c5d84087810e24f44a382f1127d031e0cf86e7161a1b8c55840c18a7e14d45f9406b80d6301c0468b26817729a453b82eb153902ae0bc827e811b2f84035407d80fa235c09b8a6f05e629ea020c6e500822acc08486ef157d01f61b28a6b11ad01ee1b18cbe80d72eb40358b2d018e10ac01d808d00fa168c2058d5107aa02ac44e880f0fd6183416580bb027630b46d481e480e301f403840238046030403d40c7811a01f45cf80ad80de2d9a046c07d011a02ae03883d5113a203c01f8c1080e32e7c0388b7e811b01f43ed8ba480fb01f4135408384721b2c1be862680fb2eb4038807d17c22e1a03ecbad01262eb404180d30046082430685a3081601f46bd822503da057c0e58db31aea2f145f4855b03e6023203ec08300fa022e06987ed08d604842a9819d015501f60418209079e183404583cf00fa2eda045c40b01a6008c30683b70b46022c05680c711221fbc4628011051e033c0b486b70b91031e0f9819d189e0362056c40b1bae18340698023015a22443f788c507160b42056c60d0816008c0f581f3018e08e41338da910522fa41d280ac818f10b420585a30bd6086461d8d54811710b42d183910aa21f5c364818f045e087409885830c0233ca03ec74708361e7c3a48b5701a6008c08a8daf00fa0afc0f9818b1b4a09f2041c209076e18342d1840b004e022c11281ed02be072c6ba8bc517d208e411b81f3035e066c04686d70bce0fc411c8027010502362b982370472102c2d181d5002e00446d48c7f17b2051c23c80c6810736a463f888f01060072045cbad047a07845a285a30816282c01a83b7073e0f3c1238119097e05042418b77172e2edc140841b08ea14b44a187970f36001c3d4808d011612a2123c3cf0b46102c5058b97176e) (q (ReplayFast.packedGroup 6 0x17d42848063083900ee00a800f00672e945b385d5022635341ec80270aaa2e1c5db8d99105211d468a8bbf06f6068429781a715fa22f43798afe802b2ec400a800f0066311c63983cd174a2d9c36d85f30a8e109425c803b0d7e2eec20c8b2d046a1d043ef87e50f321d242e98ce719e500ee2a38405084a12e46888517028e3234240818d016e31b2019cbbf188e186c5c34015802a31cc007401587b2003e0008bac800708840f782a7054a0e046de400188620824218800300d62eec0568093002a000c013800103de08841138055001e08e411b80328003024c00a8431000601ac013800107aa00ec215803f0fd6227440e877b17b2162c5ea83eb07ce03d422b81d2800300040288049012600541c2841516ee2e941cf803500ea2d146718ac68003061402481c30862000c035800103ea01bc5d240518092024c00a838516ee2e9420a839f006a01d40288b4480eb064c10a802104062d5c05a8d5f05a601d466b4051823e2b1c3f7814900260352024c001176100560568431000601ac0498027002a0f5401d88a7113a10ac3f5877b0b162f541f5856d003a01240624015974a000c000843100d601440e1807701062eec128843100d607d400a8bb1006a01e2041c077012607bc001843100d600043088891051a07d45d88bb7168a042411d4079881e10e43d787ad02ba1e541dd847501fa2e5203bc093000610c4035800100ee2eec060843100d607d4207801508721ebc0ae807901fa2e5a03ccb930ec62ed203bc1ef0c221eac1c88551114a020c11b828d17b204b40c840518862000c0358001038601445dd81f5081e2ec4037cbb7006a16740bf40518862000c035822b000201445dd840f17622e5c5df85ff0391014630883910d9215440fc40158bfe2efa000c093002a229c5d284310002014413540558c22073a028c015012607bc0018027044e065c11c8237037600ce09b8d94800310c413581c3000610c40358bbb002a024c0f78051000217fc5db8bbf037a012c5ab400180a20ffc049808b002a103c0f78003086201ac0488b951686085c2ce8001009601bc12b80328097155c03b40018b3a0ffc0488b95042e103c218806b16aa040c16a804b00021ebc3e88033087216f403785230d1218441c880ba80a3024c0458015081e07bc001840902ce01445cb8b4516ae02845df40518a96184409988a50f0e1e7c1178131048d0056218800300d6024c00a8ba5086209ac0288003086201ac5dd80550be617fc0ba8bbe80ab0ffc0498003010a048c1c284090a4e06342a5816b08d2118c1ef8d9f0d4a21c406b8bd90fc200646d4858d02f901460568ba50126022c04084090006014421b8b45086201ac5bb8b97050201545db81bd08ea2eec2ff8b57177e046425f81410aae13bc6468a7280ab152c11582810426287a028c09301162d145cb8055081e024c045808103861024218800300d6026427c842d0972152c0b38051050201e44498851019e212c0e08ca880a310c40358b7900a22d24050c0330206012c3d740998862000c0358bb701220ffc5dd406f978201bc5dc40798c22155c53a406f87fe024202ac4090862000c03585230a7e01540878b9d0c2203fc3c386c9072208ac6b3870501550156001843100d6024c291853f0a5a0144045808108120a0412984b90456015465484ed028621ac32a86b510e2184444a405581fe2144697887280a32dec5ba86110d920e44115870504fd00063a78769000203aa025c2d5042e16743b580d100c6081a001cbbd03ee015400180930362024c001805500de012c1db80ad044a1ac41c288d9023a10240f181a908d20142037c43104d6024c02a804b00061024045806f0bf60e7c01a8bbf0d4e155c6b5810c80df000c049808b00aa012c1cf83b7006a070c0378b97021a2ddc0ac81e7177e07145db406f80960edc0498055000600d4045839f04a6079c086405583ee024c001843100aa01bc0f7855304d501be00180550d9a0f3423587ed0096024c1cf83b7081210c405680d30aa6022c6b28121070a0f7c4108a2310de129c21781cb0a46368c14a85810ad2307c07084ab008205e45e040558096000c02a809900f22eec1db806f16ce070c209840907fe165c21c87af172e1dac0488bb702ce085c11a8207011f0b545ab4079977610cc1db806f16ce070c5a282530a7e2efc05f8b57172e023c2c2823500f2165c1cf84130206085c1f182d5094612d425b82070fa21db43b7876b0b7633fc3cc87550fba190c56580e502da1d02040cc4b053e11a465440558862020402a826a8103020404cc5f7177502060258003081201bc5b38b77177602041ff8167010b02445db4081873e2d5c5a28bbb006a01e412a404b80962e9203bc409023212fc6b58cb90d5e208c34f8463065a21840fe4055812607bc001843102460e141138d930c3a155c3578151036a0552028c385024635f40b5817302e20a72025c0930006102400dc21d1aa100562048d63195608645ea4007838e35640d2400397622ef4056801b000e00540258ba5006a0e7c04984310412015420983fd004e2e5c5bb8213046a071c0018193035e05a43b68739095604c42268799115a08f45a28281034a00842b8873701b201d41e7839d01f20ef40d980f318ce175c1ac8a4e8097024c218820900aa1ebc3b58b97038e) (ReplayFast.packedGroup 6 0x17540168013005e01545bf8ba7174617e42cb84ad0a4a00fc20083d90226034c22d8ae501c607c45c7402f919a00b400380310026100c017803e80272eec02b83b7008201cc1ec81f10026207201ccb570802133401c8b96805b00c400384cd005a10842ea8043009e012402a8ba7174610042cb803f07b2331408988270afe11c42288051022e03d40a080c280a32cfc23084cd00e22d3c590813d1b6d013e0218031000e015c5dd839f076e10842008597176e2d1403984ad0a4a11d423083d9198a037c65a88270afe1f04344868b0cd6140c5df86bf0ab205ba021c031000e13342ea8043009201545bf8ba7167e2e8c5c785f90802165c23084ad0a4a038a024c5d5119a00fc01683d302f633f444184770afe11c2021c00700ae2eec020cb8708020e7c2108bb7095a32ec5cb40318806001c0188949044602c46b7861907a607a40374031800e00c402085d50086012402a80728093100c68783d31749010e003803100820edc0398007076e018c018404187b207bc6ce40399072063a018c5d50072010c0208031070a00e4201854f008a087c30d8bbb08022d145df8b5708c214dc345805e806300e402185d50062010602a806e806300e420184cd0a9e10940228d0f0c360f4c35c8bbb0baa01240188421008201365c7819d169d01062cb842100822e5a024c145098a0132020c6910802133441a812d031e075c4c34039899a00e40238b2d0baa01541c2822107b2331408981ef181a000c11387ff1b3215fc3dd839d1a9a223c1b08359177e1acc19d813b009100e62668047165a100c2ea805507b233140898c0d1b3215fc2bb87bb073a3534008838b177e1ae4369825b008210ec024401587b2101c30c80f708960fbc0af855e80132d9c004800f002a016c01c403b80d22caa01cc03316ee10845c382330baa00ec1ec8cc5022635345c38403000e009c01c804f0ab22efc2fe8125176d013e32d844b088a18543dd85c507e2123c06980d708e2114c0938107047e277201cc03b022635340138cc507b2013c43580d3103a2b9402e80110072049c43782c7054a0b0424786d9014e36bc2ac811f05c6187c116805080bf12c404a874d09ad016e007800900af026c023c8cd165900be1e98d0e8013003c00a805f001235bc30c80071a7e00bc0108ba5176e2cb456284ad0a4a2d5c509804702622efc456855907da3072017c6191ade034c1ec80571b32112c0178523176e2efc1ee806516ad0026003802b0806016c03a83d319fa343c1d888cf0ace002203ac06300e72cb45dd8bb7174a10042cb87a480c7100c2108c55008a186c5df8bbb174a2d5c29b84010b2e1a2c1cf84b10f4232d42a6845b1b8216e202dc403005617540698db5119a0f64662811301b6016c02b8d99035a3454435865b1a9a0dec00886b30da6123c1ee89b707f210ec0208bbe80bf003c003805f00c635bc30c8d3f00df2cb40108b45176e2e944578461019614940644063801e017c00a84070c3235b46b785d507b2331408980271b321eec1ce8d4d10521b4c1bd8bb7174a2efc23a86c1160a2abc37e8b0280bf00540078007009e100c2108bbb168a2cb42cb846100be34fc1e985f30c36343c0048bbf176e160c36085dd02c1017e5a284610b2e100421085d5174a0e7c3d28bb70a9e1094022861b177e14dc3458cb5095612c45ab8145009b3374026851c802b133400a405b804e0f64414404b880e01aa003c0071761002621183c91856002467e4007802a003c025800680ab108c1e98883005a05ec67e8577089e11fc157859319d901460e0804100fa2e72025c09f011235742108d7303de009420281570baa0f6445188831036044c606805d181e2b8c50385771a9a004408082a500060b240a9888908da09f402880550a4610ec2728685174a2edc23a804a80ab06840bb8163139612444e34051846a295c0b189b4800f0054003809e809b1a0c0ed4021974a0f445964007802a0224007881b001e101400a8007009a014420285d507b2009c00d8cc51aba2dc459f8ba70ae22e8c0108193042a21b409c876d02d2113401781a2809b013430c82250d62355c07b404d806a2ddc5dd8d5d032608540268bb6800f001c00740518c3235b45d24007800e2dda026c13902d1001e6628571168a001c5cb404b968a2edc0738b568093013406381a109161be43768b0680030004039403f96fe01a4592403380662e1a01dc8cd00b500ce0348b2c803f37640df4015802a2ec45b38dd5001d005600f801517620914104806910362cb200fcbb116ce2e9400a800f0aaa007c5c38b2d08d635944128ccf176e12ac30d8047177d007e0078d5d0065005600a801f17622e94122820916ce08cc034840d0aaa2d145968d5d07b233145db844b039a170c01d401f97622e945b38015048a082420285d50aaa2eec5a2806904662cb408983d9198a23342318d4d089607345db861f02ca11d45cb821b003e218434f803b89e635ac07d876116ad007e5bb822d010207fa00acbb1174a000400a8bad170e2d9c6b886190aaa2edc0f2844b08ea2ddc12c83cd15962e5c3cb876b038d00565d880150076003c5d28b67165a2eec5c38b45176e165c45787970f3a1e6c3cf876b0f8a1f0c02f801f03ba00fc5df861b07220814465827d172e0834115822f040e012c047403f8b2e)))) (q (q (ReplayFast.packedGroup 5 0x10420385a30b92109c69f80970452060a00fc009009201ac20380410b461564332401d8bde1454027400f997e01ec15682a501ba062a003c12d00c20fe4077801c8003007c03480010012003c2018007170d007e000800f008e0022003c613008900065dd8bb7000200cc003801f004a000466281130ae2116c5c38021042204a2010c42707b2100c00484470be633142b88329095a107c2008ba9073e328a003c01f099a00940008009000e00ca00fc025084e0004004801f175e2e1441b803a803f00940008009004e2cb4015828b00420094213800100121554011806900122e345bf801f0a5e06dc5a5402380460092015c009004e2cb41458dd50011009e21383d910562ec2003c0271b6a001c1eb4025841200065db8245004a003c3098d4b0012100c1948dc3084e111c1e6800108022e942ce87a4805307ec448400189261004004815716562cbc592841b00721e5c2cc859b00021edc3a5824102c10096004800f1a2e2ec200fc40900c232e400f85a9007d008e213814e801300245b3401f80c212fc1fc401b80d6101c02085a3009a0cd42e4401388a2004a00ac097045232fa009ccf903be11c2004c06d0011000e0018bbc80132e1c04f800f0006352c5de400380262d9c0368003170d001e1e9840319fa007c1d840038006019c0098b66800700240078003165a100c0168007005207bc6b98cc502260f644a4805d181e15dc04e80a3037208840128c63184e321a004c003001e001c5968403099a004c2ea8cc502260f6400d8467002a002407b8619084a112c6a6855f004631fc46d869d0d8e0b74343400980560054089845b07b233142668013119e15ac01b88db0012046c16c8c87016607346ed857a80132eec004853900b22e5c5bb88ab0ee203b200ac11308b61754201801b00121334009802f01ee109400a8d4d02562174018803d169e2e3c5d1876f0eaa3502018c013029a2edc1e1847511d500be5dd80090a721334009842108022ddc0748b5702221362012c421005e00d4018400380aa001c0078b2d0026175426681ef004a252408983d9073a303402e8c0f0022040415282c30592000c09780530d760b840438b9680ab001c0078b2d099a004c2ea80270806331408983d90036196c6ec839d049216040d580f7084a00545bb8c4b168a004c266812f0012042c5d2805505022e5a02ac0cd1281004e0ab801280a30fcc0cf404b80963302027c0a500d501360a5806a80930c3c0354043981601aa020c60b00d500fe23481988073105c0bf40319776167c01c402f809a2e9a016c62f0c5611bc47140138012003c0098031129200ca009c031000e) (ReplayFast.packedGroup 3 0x155422a80d9001e003402781d110fa26dc64180f0801701ac2ac84270082153c1e985a3002a01341ec855517c200a41128cbf000f023443e4005800201240008043000e0084030800100d600242ac854f0aaa148c2d18041080e172421383cd07a60f641d2809704521b5c319847d0032018400580170012131c5c38023015e02a40028010804701a46378b1c800f00840308017000201ac00485590a9e15542918041080e168c2e4857d0096109c07b8dc3181200a41128097079a0e9436b863308fa001c0ea8019830e00460c08ba9177206dc5ae400780c200640058011000e20d42634021800201ac00485590a9e)) (q (ReplayFast.packedGroup 2 0x1042a785a3084e3104028855507a60054003801b011a21f42ca82ab197d001e2d1804100d6109c2aa854f0ab231041e98015009a001c02887fd07b2101c668800f0019001e05e832b000d003e0098745111a0e9c03f83310462062405c80a6801b002c03585590a9e109c02083d30b460054026801d07b2) (q (ReplayFast.packedGroup 1 0x4024800100860024000806b000a15542a7800707a60f6400583cd00c20e340068069164a2cac5628b1e801b2d2c5bf8ac51709001e021806b0ab2) (ReplayFast.packedGroup 0 0x18001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19355 : (runProg 6 (evenMask 217) (s19355,get4 s19355 0) p19355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h70 h71 h85 h98 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6085 u6 6) u52 52) u70 70) u116 116)
  have u89 := (R (R (R (R Z6086 u6 6) u52 52) u70 70) u116 116)
  have u59 := (R (R (R (R Z6087 u6 6) u52 52) u70 70) u116 116)
  have u123 := (R (R (R (R Z6088 u6 6) u52 52) u70 70) u116 116)
  have u7 := (R (R (R (R (R Z6897 u6 6) u52 52) u70 70) u71 71) u116 116)
  have u21 := (R (R (R (R (R Z6967 u6 6) u52 52) u70 70) u85 85) u116 116)
  have u44 := (R (R (R (R (R Z7018 u6 6) u52 52) u70 70) u108 108) u116 116)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19355 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),Z5387,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1913 37),Z2874⟩,⟨⟨(R u65 Z443 65),Z4362,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1324,Z5673,Z1324,Z1324⟩,(R (R Z2220 u108 108) u123 123),(R u121 Z3143 121)⟩,⟨⟨Z675,Z5081,Z675,Z675⟩,⟨Z1512,Z5822,Z1512,Z1512⟩,Z2401,Z3284⟩,⟨⟨Z813,Z5173,Z813,Z813⟩,⟨Z1643,(R (R Z6974 u6 6) u70 70),Z1643,Z1643⟩,(R Z2589 u116 116),Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z5441,Z1132,Z1132⟩,(R u37 (R u7 Z1974 7) 37),(R Z2910 u116 116)⟩,⟨⟨Z500,Z4506,Z500,Z500⟩,⟨(R u27 Z1363 27),Z5707,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u44 Z2240 44),Z3192⟩,⟨⟨Z710,Z5098,Z710,Z710⟩,⟨Z1536,(R (R Z6719 u6 6) u70 70),Z1536,Z1536⟩,Z2434,Z3308⟩,⟨⟨Z901,Z5192,Z901,Z901⟩,⟨(R u98 Z1750 98),(R (R Z7003 u6 6) u70 70),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u37 (R u21 Z2720 21) 37),Z3661⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4174,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5487,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2051,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z555 91),Z4646,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2313 101),Z3219⟩,⟨⟨Z751,Z5117,Z751,Z751⟩,⟨(R u27 Z1554 27),(R (R Z6911 u6 6) u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u44 Z2453 44),Z3359⟩,⟨⟨Z935,Z5281,Z935,Z935⟩,⟨Z1801,(R (R Z7035 u6 6) u70 70),Z1801,Z1801⟩,Z2779,Z3752⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4246,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1218 8),Z5582,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u44 Z2130 44),Z3052⟩,⟨⟨Z618,Z5033,Z618,Z618⟩,⟨(R (R Z1495 u85 85) u89 89),Z5788,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2358,Z3267⟩,⟨⟨Z784,Z5151,Z784,Z784⟩,⟨(R u91 Z1597 91),(R (R Z6934 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2486 u108 108),Z3491⟩,⟨⟨(R Z1013 u52 52),Z5328,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),Z7803,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2830,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5394,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 (R u98 Z1936 98) 101),Z2887⟩,⟨⟨Z459,Z4394,Z459,Z459⟩,⟨Z1344,Z5679,Z1344,Z1344⟩,(R u44 Z2226 44),Z3158⟩,⟨⟨Z683,Z5085,Z683,Z683⟩,⟨Z1516,Z5841,Z1516,Z1516⟩,Z2407,Z3296⟩,⟨⟨Z822,Z5177,Z822,Z822⟩,⟨Z1648,(R (R Z6979 u6 6) u70 70),Z1648,Z1648⟩,(R (R Z2618 u52 52) u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5451,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u101 Z1995 101),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z507,Z4522,Z507,Z507⟩,⟨(R u91 Z1381 91),Z5716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2245 44),Z3199⟩,⟨⟨(R Z719 u70 70),Z5103,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1540,(R (R Z6725 u6 6) u70 70),Z1540,Z1540⟩,Z2438,Z3312⟩,⟨⟨Z914,Z5205,Z914,Z914⟩,⟨(R u98 Z1755 98),(R (R Z7008 u6 6) u70 70),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u101 Z2738 101),Z3668⟩⟩,⟨⟨⟨Z165,Z4190,Z165,Z165⟩,⟨(R u8 Z1204 8),Z5506,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R Z2061 u72 72),(R u57 Z2954 57)⟩,⟨⟨Z565,Z4670,Z565,Z565⟩,⟨(R u91 Z1426 91),Z5760,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2322 101),Z3245⟩,⟨⟨Z760,Z5127,Z760,Z760⟩,⟨(R u27 Z1565 27),(R (R Z6918 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2464,Z3390⟩,⟨⟨(R u91 Z964 91),Z5292,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1814 u97 97),(R (R Z7373 u52 52) u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2800,Z3762⟩⟩,⟨⟨⟨(R u8 (R u7 Z359 7) 8),Z4278,(R u8 (R u7 Z359 7) 8),(R u8 (R u7 Z359 7) 8)⟩,⟨Z1229,Z5594,Z1229,Z1229⟩,(R u98 Z2160 98),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z642 u5 5),Z5064,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z5799,Z1500,Z1500⟩,Z2371,Z3271⟩,⟨⟨(R u8 Z788 8),Z5156,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1627,(R (R Z6943 u6 6) u70 70),Z1627,Z1627⟩,(R u121 Z2519 121),Z3517⟩,⟨⟨Z1018,Z5337,Z1018,Z1018⟩,⟨(R u101 Z1892 101),Z7811,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2854,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1099 21),Z5413,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z1960 37),Z2894⟩,⟨⟨Z475,Z4418,Z475,Z475⟩,⟨Z1350,Z5688,Z1350,Z1350⟩,(R u44 Z2231 44),Z3178⟩,⟨⟨(R Z692 u6 6),Z5089,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1520,Z5852,Z1520,Z1520⟩,Z2416,Z3300⟩,⟨⟨(R Z829 u72 72),Z5184,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1652,(R (R Z6984 u6 6) u70 70),Z1652,Z1652⟩,(R (R Z2641 u116 116) u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 Z1152 21),Z5463,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2011,(R u121 Z2939 121)⟩,⟨⟨Z511,Z4546,Z511,Z511⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5735,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u37 Z2285 37),Z3204⟩,⟨⟨Z724,Z5109,Z724,Z724⟩,⟨Z1544,Z6827,Z1544,Z1544⟩,(R u44 Z2442 44),Z3316⟩,⟨⟨Z923,Z5219,Z923,Z923⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R (R Z7023 u6 6) u52 52) u70 70) u116 116),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2764,Z3691⟩⟩,⟨⟨⟨Z182,Z4206,Z182,Z182⟩,⟨Z1208,Z5525,Z1208,Z1208⟩,(R u121 Z2096 121),(R u121 Z2975 121)⟩,⟨⟨Z596,Z4726,Z596,Z596⟩,⟨Z1446,Z5770,Z1446,Z1446⟩,Z2342,Z3257⟩,⟨⟨(R Z774 u71 71),Z5132,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1580 91),(R (R Z6924 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2471,Z3443⟩,⟨⟨(R u91 Z973 91),Z5307,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z1827 44),(R (R Z7430 u52 52) u116 116),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2804,Z3810⟩⟩,⟨⟨⟨(R u8 (R u7 Z363 7) 8),Z4314,(R u8 (R u7 Z363 7) 8),(R u8 (R u7 Z363 7) 8)⟩,⟨Z1240,Z5616,Z1240,Z1240⟩,(R Z2166 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z665,Z5069,Z665,Z665⟩,⟨Z1504,Z5811,Z1504,Z1504⟩,Z2378,Z3276⟩,⟨⟨(R u8 Z794 8),Z5162,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1631,(R (R Z6950 u6 6) u70 70),Z1631,Z1631⟩,Z2541,Z3524⟩,⟨⟨Z1029,Z5356,Z1029,Z1029⟩,⟨(R u101 Z1897 101),Z7836,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2858,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,(R u37 Z1970 37),Z2901⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨(R Z1355 u89 89),Z5692,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u44 Z2235 44),Z3182⟩,⟨⟨Z701,Z5093,Z701,Z701⟩,⟨Z1532,Z5871,Z1532,Z1532⟩,Z2430,Z3304⟩,⟨⟨(R u65 Z872 65),Z5188,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1656,(R (R Z6989 u6 6) u70 70),Z1656,Z1656⟩,(R u37 Z2706 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z5478,Z1183,Z1183⟩,Z2032,Z2946⟩,⟨⟨(R u91 Z546 91),Z4594,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z5748,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2304 101),Z3208⟩,⟨⟨(R u7 Z733 7),Z5113,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1549,(R (R Z6902 u6 6) u70 70),Z1549,Z1549⟩,(R u44 Z2448 44),Z3326⟩,⟨⟨Z930,Z5249,Z930,Z930⟩,⟨Z1773,(R (R Z7030 u6 6) u70 70),Z1773,Z1773⟩,Z2774,Z3745⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4222,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1213 8),Z5550,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R Z2112 u97 97),(R u121 Z2979 121)⟩,⟨⟨Z612,Z5014,Z612,Z612⟩,⟨Z1476,Z5778,Z1476,Z1476⟩,Z2351,(R Z3263 u123 123)⟩,⟨⟨(R u8 Z779 8),Z5137,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1590 91),(R (R Z6929 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2481,Z3449⟩,⟨⟨(R u91 Z982 91),Z5312,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1857 98),Z7662,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2813,Z3817⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4334,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1250 u72 72),Z5659,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2209,(R u121 Z3136 121)⟩,⟨⟨Z670,Z5073,Z670,Z670⟩,⟨Z1508,Z5815,Z1508,Z1508⟩,Z2382,Z3280⟩,⟨⟨Z806,Z5169,Z806,Z806⟩,⟨Z1636,(R (R Z6956 u6 6) u70 70),Z1636,Z1636⟩,(R u98 Z2584 98),Z3566⟩,⟨⟨(R Z1038 u116 116),Z5382,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 (R Z1904 u97 97) 101),Z2863,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5388,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 (R u98 Z1932 98) 101),(R Z2881 u52 52)⟩,⟨⟨(R u65 Z447 65),Z4366,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u25 25),Z5676,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R (R Z2221 u108 108) u123 123),(R u121 Z3144 121)⟩,⟨⟨Z677,Z5082,Z677,Z677⟩,⟨Z1513,Z5834,Z1513,Z1513⟩,Z2403,Z3292⟩,⟨⟨Z815,Z5174,Z815,Z815⟩,⟨Z1644,(R (R Z6976 u6 6) u70 70),Z1644,Z1644⟩,Z2594,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z5443,Z1134,Z1134⟩,(R u101 Z1985 101),(R Z2911 u116 116)⟩,⟨⟨Z501,Z4510,Z501,Z501⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5709,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u44 Z2241 44),Z3193⟩,⟨⟨Z713,Z5099,Z713,Z713⟩,⟨Z1537,(R (R Z6720 u6 6) u70 70),Z1537,Z1537⟩,Z2435,Z3309⟩,⟨⟨Z906,Z5194,Z906,Z906⟩,⟨(R u98 Z1751 98),(R (R Z7004 u6 6) u70 70),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u101 Z2729 101),Z3663⟩⟩,⟨⟨⟨Z141,Z4178,Z141,Z141⟩,⟨(R (R Z1200 u71 71) u85 85),Z5492,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2054,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z557 91),Z4658,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),Z5753,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2316 101),(R Z3233 u59 59)⟩,⟨⟨Z753,Z5119,Z753,Z753⟩,⟨(R u27 Z1558 27),(R (R Z6912 u6 6) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u44 Z2454 44),Z3382⟩,⟨⟨Z936,Z5282,Z936,Z936⟩,⟨Z1811,Z7295,Z1811,Z1811⟩,Z2790,Z3754⟩⟩,⟨⟨⟨(R u8 (R u7 Z308 7) 8),Z4250,(R u8 (R u7 Z308 7) 8),(R u8 (R u7 Z308 7) 8)⟩,⟨(R u8 Z1220 8),Z5584,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u98 Z2148 98),(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z621,Z5039,Z621,Z621⟩,⟨(R Z1496 u89 89),Z5789,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2367,Z3268⟩,⟨⟨(R u8 Z785 8),Z5153,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1598 91),(R (R Z6935 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2487 u108 108),Z3496⟩,⟨⟨(R Z1014 u52 52),Z5331,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z7804 u52 52) u116 116),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2839,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5400,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u101 (R u98 Z1937 98) 101),Z2888⟩,⟨⟨Z460,Z4406,Z460,Z460⟩,⟨Z1345,Z5680,Z1345,Z1345⟩,(R u44 Z2228 44),Z3172⟩,⟨⟨Z684,Z5086,Z684,Z684⟩,⟨Z1517,Z5845,Z1517,Z1517⟩,Z2411,Z3297⟩,⟨⟨(R Z824 u72 72),Z5180,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,(R (R Z6980 u6 6) u70 70),Z1649,Z1649⟩,Z2632,Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4122,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5452,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨⟨Z508,Z4526,Z508,Z508⟩,⟨(R u91 Z1387 91),Z5725,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2276,Z3200⟩,⟨⟨(R Z721 u70 70),Z5106,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1541,(R (R Z6726 u6 6) u70 70),Z1541,Z1541⟩,Z2439,Z3313⟩,⟨⟨Z918,Z5213,Z918,Z918⟩,⟨(R u98 Z1758 98),(R (R Z7010 u6 6) u70 70),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u101 Z2740 101),Z3670⟩⟩,⟨⟨⟨Z175,Z4194,Z175,Z175⟩,⟨Z1205,Z5507,Z1205,Z1205⟩,(R Z2062 u72 72),(R u57 Z2955 57)⟩,⟨⟨(R u44 Z580 44),Z4710,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1428 91),Z5761,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2325,Z3246⟩,⟨⟨(R Z771 u71 71),Z5128,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1566 27),(R (R Z6920 u6 6) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2465,Z3394⟩,⟨⟨(R u91 Z967 91),Z5295,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1815 u97 97),(R (R Z7384 u52 52) u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2801,Z3763⟩⟩,⟨⟨⟨(R u8 (R u7 Z360 7) 8),Z4286,(R u8 (R u7 Z360 7) 8),(R u8 (R u7 Z360 7) 8)⟩,⟨Z1232,Z5596,Z1232,Z1232⟩,(R u98 Z2161 98),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z643 u5 5),Z5065,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5800,Z1501,Z1501⟩,Z2374,Z3273⟩,⟨⟨(R u8 Z791 8),Z5158,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1628,(R (R Z6944 u6 6) u70 70),Z1628,Z1628⟩,(R u121 Z2523 121),Z3519⟩,⟨⟨Z1021,Z5338,Z1021,Z1021⟩,⟨(R u101 Z1893 101),(R (R Z7812 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2855,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1100 21),Z5424,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z1961 37),Z2895⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨Z1351,Z5689,Z1351,Z1351⟩,(R u44 Z2232 44),Z3179⟩,⟨⟨(R Z697 u6 6),Z5090,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1527,Z5866,Z1527,Z1527⟩,Z2418,Z3301⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5185,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1653,(R (R Z6986 u6 6) u70 70),Z1653,Z1653⟩,(R (R Z2642 u116 116) u123 123),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u7 Z1158 7),Z5472,(R u7 Z1158 7),(R u7 Z1158 7)⟩,(R u8 Z2026 8),(R u121 Z2940 121)⟩,⟨⟨(R u27 Z531 27),Z4550,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z5736,Z1394,Z1394⟩,(R u37 Z2291 37),Z3205⟩,⟨⟨(R u7 Z726 7),Z5110,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1545,(R (R Z6870 u52 52) u116 116),Z1545,Z1545⟩,Z2444,Z3319⟩,⟨⟨Z924,Z5221,Z924,Z924⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7024 u6 6) u70 70),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2766,Z3729⟩⟩,⟨⟨⟨Z187,Z4210,Z187,Z187⟩,⟨(R u8 Z1209 8),Z5529,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u121 Z2100 121),(R u121 Z2976 121)⟩,⟨⟨Z602,Z4730,Z602,Z602⟩,⟨Z1447,Z5771,Z1447,Z1447⟩,Z2345,(R Z3258 u123 123)⟩,⟨⟨(R Z775 u71 71),Z5134,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1584 91),(R (R Z6926 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2475,Z3445⟩,⟨⟨(R u91 Z977 91),Z5308,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1845 98),(R (R Z7464 u52 52) u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2805,Z3811⟩⟩,⟨⟨⟨(R u8 (R Z379 u6 6) 8),Z4318,(R u8 (R Z379 u6 6) 8),(R u8 (R Z379 u6 6) 8)⟩,⟨Z1242,Z5625,Z1242,Z1242⟩,Z2170,(R u57 Z3112 57)⟩,⟨⟨Z666,Z5070,Z666,Z666⟩,⟨Z1505,Z5812,Z1505,Z1505⟩,Z2379,Z3277⟩,⟨⟨(R u8 Z795 8),Z5163,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1632,(R (R Z6953 u6 6) u70 70),Z1632,Z1632⟩,(R u98 Z2573 98),Z3525⟩,⟨⟨Z1032,Z5360,Z1032,Z1032⟩,⟨(R u101 Z1901 101),(R (R Z7839 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2859,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z5432,Z1110,Z1110⟩,(R u37 (R u7 Z1971 7) 37),Z2905⟩,⟨⟨Z497,Z4486,Z497,Z497⟩,⟨(R Z1356 u89 89),Z5700,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u44 Z2236 44),Z3184⟩,⟨⟨Z703,Z5095,Z703,Z703⟩,⟨Z1533,Z5872,Z1533,Z1533⟩,Z2431,Z3305⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5189,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1657,(R (R Z6990 u6 6) u70 70),Z1657,Z1657⟩,(R u37 Z2708 37),Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5479,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2045,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z548 91),Z4614,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z5749,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2307 101),Z3209⟩,⟨⟨Z737,Z5114,Z737,Z737⟩,⟨Z1550,(R (R Z6905 u6 6) u70 70),Z1550,Z1550⟩,Z2449,Z3327⟩,⟨⟨Z931,Z5251,Z931,Z931⟩,⟨Z1787,(R (R (R (R Z7031 u6 6) u52 52) u70 70) u116 116),Z1787,Z1787⟩,Z2776,Z3746⟩⟩,⟨⟨⟨Z191,Z4226,Z191,Z191⟩,⟨Z1214,Z5555,Z1214,Z1214⟩,Z2117,(R u121 Z2980 121)⟩,⟨⟨(R Z614 u108 108),Z5018,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1483,Z5784,Z1483,Z1483⟩,Z2353,Z3264⟩,⟨⟨Z780,Z5146,Z780,Z780⟩,⟨(R u91 Z1591 91),(R (R Z6930 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2482 u108 108),Z3452⟩,⟨⟨Z985,Z5318,Z985,Z985⟩,⟨(R (R Z1869 u108 108) u116 116),Z7665,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2815,Z3818⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),Z5661,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2214,(R u121 Z3137 121)⟩,⟨⟨Z671,Z5074,Z671,Z671⟩,⟨Z1509,Z5816,Z1509,Z1509⟩,Z2388,Z3281⟩,⟨⟨Z807,Z5170,Z807,Z807⟩,⟨Z1640,(R (R Z6958 u6 6) u70 70),Z1640,Z1640⟩,Z2585,Z3572⟩,⟨⟨(R Z1039 u116 116),Z5383,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1905,Z2867,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5389,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1933 101),(R Z2884 u52 52)⟩,⟨⟨(R u65 Z450 65),Z4374,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1330 u25 25),Z5677,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2222 u123 123),(R u121 Z3149 121)⟩,⟨⟨Z678,Z5083,Z678,Z678⟩,⟨Z1514,Z5836,Z1514,Z1514⟩,Z2404,Z3293⟩,⟨⟨Z816,Z5175,Z816,Z816⟩,⟨Z1646,(R (R Z6977 u6 6) u70 70),Z1646,Z1646⟩,Z2606,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,Z5445,Z1136,Z1136⟩,(R u101 Z1986 101),(R u57 Z2915 57)⟩,⟨⟨Z504,Z4514,Z504,Z504⟩,⟨(R u91 Z1379 91),Z5710,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2242 44),Z3194⟩,⟨⟨Z716,Z5100,Z716,Z716⟩,⟨Z1538,(R (R Z6722 u6 6) u70 70),Z1538,Z1538⟩,(R u44 Z2436 44),Z3310⟩,⟨⟨Z908,Z5199,Z908,Z908⟩,⟨(R u98 Z1752 98),(R (R (R (R Z7005 u6 6) u52 52) u70 70) u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u101 Z2732 101),Z3665⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4182,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1201,Z5493,Z1201,Z1201⟩,(R Z2059 u72 72),(R u57 Z2952 57)⟩,⟨⟨(R u91 Z558 91),Z4662,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z5754,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2317 101),(R Z3234 u59 59)⟩,⟨⟨Z754,Z5122,Z754,Z754⟩,⟨(R u27 Z1559 27),(R (R (R (R Z6913 u6 6) u52 52) u70 70) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2459,Z3384⟩,⟨⟨(R u27 Z941 27),Z5283,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1812 u97 97),Z7338,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2792,Z3756⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z4254,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u8 Z1221 8),Z5586,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2150,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z639 u5 5),Z5059,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5793,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2368,Z3269⟩,⟨⟨(R u8 Z786 8),Z5154,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1606,(R (R Z6940 u6 6) u70 70),Z1606,Z1606⟩,(R u57 Z2490 57),Z3508⟩,⟨⟨(R Z1015 u52 52),Z5333,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1889 101),Z7807,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2841,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5401,Z1095,Z1095⟩,(R u101 Z1939 101),Z2889⟩,⟨⟨Z466,Z4410,Z466,Z466⟩,⟨Z1347,Z5684,Z1347,Z1347⟩,(R u44 Z2229 44),Z3173⟩,⟨⟨Z687,Z5087,Z687,Z687⟩,⟨Z1518,Z5850,Z1518,Z1518⟩,Z2414,Z3298⟩,⟨⟨(R Z827 u72 72),Z5181,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1650,(R (R Z6981 u6 6) u70 70),Z1650,Z1650⟩,Z2633,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4126,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1147 u70 70),Z5461,(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨⟨Z509,Z4538,Z509,Z509⟩,⟨(R u91 Z1388 91),Z5729,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2278 37),Z3201⟩,⟨⟨(R Z722 u70 70),Z5107,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1542,(R (R (R (R Z6727 u6 6) u52 52) u70 70) u116 116),Z1542,Z1542⟩,(R u44 Z2440 44),Z3314⟩,⟨⟨Z920,Z5214,Z920,Z920⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R (R (R Z7012 u6 6) u52 52) u70 70) u116 116),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2748 u85 85),Z3689⟩⟩,⟨⟨⟨Z176,Z4198,Z176,Z176⟩,⟨Z1206,Z5508,Z1206,Z1206⟩,(R Z2063 u72 72),(R u121 Z2973 121)⟩,⟨⟨Z592,Z4714,Z592,Z592⟩,⟨(R u91 Z1429 91),Z5765,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2329,Z3247⟩,⟨⟨(R Z772 u71 71),Z5129,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1571 27),(R (R Z6921 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2469,Z3420⟩,⟨⟨(R u91 Z970 91),Z5296,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,(R (R Z7388 u52 52) u116 116),Z1818,Z1818⟩,Z2802,Z3784⟩⟩,⟨⟨⟨(R u8 (R u7 Z361 7) 8),Z4298,(R u8 (R u7 Z361 7) 8),(R u8 (R u7 Z361 7) 8)⟩,⟨Z1234,Z5604,Z1234,Z1234⟩,Z2162,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z647,Z5066,Z647,Z647⟩,⟨Z1502,Z5805,Z1502,Z1502⟩,Z2376,Z3274⟩,⟨⟨(R u8 Z792 8),Z5159,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1629,(R (R Z6947 u6 6) u70 70),Z1629,Z1629⟩,(R u121 Z2529 121),Z3521⟩,⟨⟨Z1026,Z5339,Z1026,Z1026⟩,⟨(R u101 Z1895 101),Z7816,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2856,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1102 21),Z5427,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 (R u7 Z1962 7) 37),Z2899⟩,⟨⟨Z481,Z4454,Z481,Z481⟩,⟨Z1352,Z5690,Z1352,Z1352⟩,(R u44 Z2233 44),Z3180⟩,⟨⟨Z698,Z5091,Z698,Z698⟩,⟨Z1530,Z5869,Z1530,Z1530⟩,Z2427,Z3302⟩,⟨⟨(R u65 Z859 65),Z5186,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1654,(R (R Z6987 u6 6) u70 70),Z1654,Z1654⟩,(R (R Z2644 u116 116) u123 123),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z5474,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,(R u8 Z2030 8),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z541 91),Z4562,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5737,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2294 37),Z3206⟩,⟨⟨Z728,Z5111,Z728,Z728⟩,⟨Z1546,Z6873,Z1546,Z1546⟩,(R u44 Z2446 44),Z3321⟩,⟨⟨Z927,Z5225,Z927,Z927⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z7026 u6 6) u70 70),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2768,Z3742⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4214,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1211 8),Z5530,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨⟨Z605,Z4906,Z605,Z605⟩,⟨(R u21 Z1455 21),Z5772,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2348,(R Z3259 u123 123)⟩,⟨⟨(R Z776 u71 71),Z5135,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1585 91),(R (R Z6927 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2476,Z3446⟩,⟨⟨(R u91 Z979 91),Z5310,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1848 98),Z7474,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2806,Z3814⟩⟩,⟨⟨⟨Z406,Z4322,Z406,Z406⟩,⟨Z1245,Z5634,Z1245,Z1245⟩,(R u44 Z2175 44),(R u57 Z3118 57)⟩,⟨⟨Z668,Z5071,Z668,Z668⟩,⟨Z1506,Z5813,Z1506,Z1506⟩,Z2380,Z3278⟩,⟨⟨Z796,Z5164,Z796,Z796⟩,⟨Z1634,(R (R Z6954 u6 6) u70 70),Z1634,Z1634⟩,Z2574,Z3531⟩,⟨⟨Z1036,Z5361,Z1036,Z1036⟩,⟨(R u101 Z1902 101),(R (R Z7843 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2861,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4074,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1113,Z5435,Z1113,Z1113⟩,(R u37 Z1972 37),(R Z2906 u116 116)⟩,⟨⟨Z498,Z4498,Z498,Z498⟩,⟨(R Z1357 u89 89),Z5703,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u44 Z2237 44),Z3186⟩,⟨⟨Z707,Z5096,Z707,Z707⟩,⟨Z1534,(R (R Z6714 u6 6) u70 70),Z1534,Z1534⟩,Z2432,Z3306⟩,⟨⟨Z883,Z5190,Z883,Z883⟩,⟨Z1658,(R (R Z6991 u6 6) u70 70),Z1658,Z1658⟩,(R u37 (R u21 Z2710 21) 37),Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),Z5480,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2048,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z550 91),Z4618,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z5750,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2310 101),Z3210⟩,⟨⟨(R u7 Z739 7),Z5115,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1552,(R (R Z6906 u6 6) u70 70),Z1552,Z1552⟩,Z2451,Z3339⟩,⟨⟨Z932,Z5276,Z932,Z932⟩,⟨Z1788,(R (R (R (R Z7032 u6 6) u52 52) u70 70) u116 116),Z1788,Z1788⟩,Z2777,Z3747⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4238,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1215 8),Z5556,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u44 Z2118 44),(R u121 Z2981 121)⟩,⟨⟨(R Z615 u108 108),Z5020,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1489,Z5785,Z1489,Z1489⟩,Z2354,Z3265⟩,⟨⟨(R u8 Z782 8),Z5148,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1592 91),(R (R Z6931 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2483 u108 108),Z3458⟩,⟨⟨Z989,Z5320,Z989,Z989⟩,⟨(R u37 Z1882 37),Z7673,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2827,Z3820⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4354,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1252 u72 72),Z5670,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2217 u108 108) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z672,Z5076,Z672,Z672⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,Z2389,Z3282⟩,⟨⟨Z809,Z5171,Z809,Z809⟩,⟨Z1641,(R (R Z6971 u6 6) u70 70),Z1641,Z1641⟩,(R u98 Z2586 98),Z3589⟩,⟨⟨(R Z1040 u116 116),Z5385,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z1907 37),Z2868,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5390,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1934 101),(R Z2885 u52 52)⟩,⟨⟨(R Z455 u89 89),Z4378,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1331 u25 25),Z5678,(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R u44 Z2224 44),Z3155⟩,⟨⟨Z681,Z5084,Z681,Z681⟩,⟨Z1515,Z5837,Z1515,Z1515⟩,Z2406,Z3294⟩,⟨⟨Z819,Z5176,Z819,Z819⟩,⟨Z1647,(R (R (R (R Z6978 u6 6) u52 52) u70 70) u116 116),Z1647,Z1647⟩,(R (R Z2616 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4114,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5447,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u101 Z1987 101),(R u57 Z2916 57)⟩,⟨⟨Z506,Z4518,Z506,Z506⟩,⟨(R u91 Z1380 91),Z5714,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2243 44),Z3198⟩,⟨⟨(R Z718 u70 70),Z5101,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1539,(R (R Z6723 u6 6) u70 70),Z1539,Z1539⟩,Z2437,Z3311⟩,⟨⟨Z911,Z5201,Z911,Z911⟩,⟨(R u98 Z1753 98),(R (R Z7006 u6 6) u70 70),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u101 Z2734 101),Z3666⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4186,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1202,Z5504,Z1202,Z1202⟩,(R Z2060 u72 72),(R u57 Z2953 57)⟩,⟨⟨Z560,Z4666,Z560,Z560⟩,⟨(R u91 Z1425 91),Z5758,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2320 101),Z3241⟩,⟨⟨Z757,Z5125,Z757,Z757⟩,⟨(R u27 Z1560 27),(R (R Z6917 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2463,Z3385⟩,⟨⟨(R u27 Z945 27),Z5285,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1813 u97 97),Z7347,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2794,Z3757⟩⟩,⟨⟨⟨(R u8 (R u7 Z358 7) 8),Z4258,(R u8 (R u7 Z358 7) 8),(R u8 (R u7 Z358 7) 8)⟩,⟨Z1228,Z5587,Z1228,Z1228⟩,(R u98 Z2152 98),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z640 u5 5),Z5061,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5796,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2369,Z3270⟩,⟨⟨Z787,Z5155,Z787,Z787⟩,⟨Z1622,(R (R (R (R Z6942 u6 6) u52 52) u70 70) u116 116),Z1622,Z1622⟩,(R u121 Z2516 121),Z3512⟩,⟨⟨Z1016,Z5334,Z1016,Z1016⟩,⟨(R u101 Z1891 101),(R (R Z7808 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2853,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1096 21),Z5410,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u37 Z1959 37),Z2893⟩,⟨⟨Z471,Z4414,Z471,Z471⟩,⟨Z1349,Z5687,Z1349,Z1349⟩,(R u44 Z2230 44),Z3174⟩,⟨⟨Z690,Z5088,Z690,Z690⟩,⟨Z1519,Z5851,Z1519,Z1519⟩,Z2415,Z3299⟩,⟨⟨(R Z828 u72 72),Z5182,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1651,(R (R Z6983 u6 6) u70 70),Z1651,Z1651⟩,Z2639,Z3617⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨Z1148,Z5462,Z1148,Z1148⟩,(R Z2009 u71 71),(R u121 Z2933 121)⟩,⟨⟨Z510,Z4542,Z510,Z510⟩,⟨(R u91 Z1390 91),Z5731,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2284 37),Z3203⟩,⟨⟨(R Z723 u70 70),Z5108,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1543,(R (R Z6730 u6 6) u70 70),Z1543,Z1543⟩,(R u44 Z2441 44),Z3315⟩,⟨⟨Z922,Z5215,Z922,Z922⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z7022 u6 6) u70 70),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2753,Z3690⟩⟩,⟨⟨⟨Z181,Z4202,Z181,Z181⟩,⟨(R u8 Z1207 8),Z5520,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u121 Z2093 121),(R u121 Z2974 121)⟩,⟨⟨Z593,Z4722,Z593,Z593⟩,⟨(R u91 Z1430 91),Z5767,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2341,Z3251⟩,⟨⟨Z773,Z5131,Z773,Z773⟩,⟨(R u27 Z1572 27),(R (R Z6923 u6 6) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2470,Z3441⟩,⟨⟨(R u91 Z971 91),Z5305,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z1823 44),(R (R Z7394 u52 52) u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2803,Z3787⟩⟩,⟨⟨⟨(R u8 (R u7 Z362 7) 8),Z4302,(R u8 (R u7 Z362 7) 8),(R u8 (R u7 Z362 7) 8)⟩,⟨Z1236,Z5606,Z1236,Z1236⟩,(R u98 Z2163 98),Z3105⟩,⟨⟨Z651,Z5067,Z651,Z651⟩,⟨Z1503,Z5808,Z1503,Z1503⟩,Z2377,Z3275⟩,⟨⟨Z793,Z5161,Z793,Z793⟩,⟨Z1630,(R (R Z6948 u6 6) u70 70),Z1630,Z1630⟩,(R Z2537 u97 97),Z3522⟩,⟨⟨Z1027,Z5354,Z1027,Z1027⟩,⟨(R u101 Z1896 101),(R (R Z7833 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2857,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1104 21),Z5429,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z1969 37),Z2900⟩,⟨⟨Z488,Z4462,Z488,Z488⟩,⟨(R Z1354 u89 89),Z5691,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u44 Z2234 44),Z3181⟩,⟨⟨Z700,Z5092,Z700,Z700⟩,⟨Z1531,Z5870,Z1531,Z1531⟩,Z2429,Z3303⟩,⟨⟨(R u65 Z866 65),Z5187,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1655,(R (R (R (R Z6988 u6 6) u52 52) u70 70) u116 116),Z1655,Z1655⟩,(R u37 Z2703 37),Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5477,Z1181,Z1181⟩,(R u8 Z2031 8),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z544 91),Z4586,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z5747,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2296 37),Z3207⟩,⟨⟨Z731,Z5112,Z731,Z731⟩,⟨Z1548,(R (R Z6901 u6 6) u70 70),Z1548,Z1548⟩,(R u44 Z2447 44),Z3325⟩,⟨⟨Z929,Z5233,Z929,Z929⟩,⟨Z1765,(R (R (R (R Z7027 u6 6) u52 52) u70 70) u116 116),Z1765,Z1765⟩,Z2771,Z3743⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4218,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1212,Z5532,Z1212,Z1212⟩,(R u121 Z2106 121),(R u121 Z2978 121)⟩,⟨⟨Z608,Z5013,Z608,Z608⟩,⟨(R Z1470 u25 25),Z5773,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2350,(R Z3260 u123 123)⟩,⟨⟨Z777,Z5136,Z777,Z777⟩,⟨(R u91 Z1586 91),(R (R (R (R Z6928 u6 6) u52 52) u70 70) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2477,Z3447⟩,⟨⟨(R u91 Z980 91),Z5311,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1851,(R (R Z7475 u52 52) u116 116),Z1851,Z1851⟩,Z2811,Z3816⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1248 u72 72),Z5648,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2207,(R u121 Z3132 121)⟩,⟨⟨Z669,Z5072,Z669,Z669⟩,⟨Z1507,Z5814,Z1507,Z1507⟩,Z2381,Z3279⟩,⟨⟨(R u8 Z797 8),Z5165,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1635,(R (R (R (R Z6955 u6 6) u52 52) u70 70) u116 116),Z1635,Z1635⟩,(R u98 Z2577 98),Z3564⟩,⟨⟨(R Z1037 u116 116),Z5381,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1903 101),(R (R Z7845 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2862,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1121 u6 6),Z5436,(R Z1121 u6 6),(R Z1121 u6 6)⟩,(R u37 (R u7 Z1973 7) 37),(R Z2907 u116 116)⟩,⟨⟨Z499,Z4502,Z499,Z499⟩,⟨(R Z1358 u89 89),Z5705,(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u44 Z2239 44),Z3187⟩,⟨⟨Z709,Z5097,Z709,Z709⟩,⟨Z1535,(R (R Z6715 u6 6) u70 70),Z1535,Z1535⟩,Z2433,Z3307⟩,⟨⟨Z896,Z5191,Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7001 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 (R u21 Z2716 21) 37),Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5481,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2049,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z554 91),Z4622,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z5751,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2311 101),Z3211⟩,⟨⟨Z747,Z5116,Z747,Z747⟩,⟨Z1553,(R (R Z6908 u6 6) u70 70),Z1553,Z1553⟩,(R u44 Z2452 44),Z3341⟩,⟨⟨Z933,Z5278,Z933,Z933⟩,⟨Z1799,(R (R (R (R Z7033 u6 6) u52 52) u70 70) u116 116),Z1799,Z1799⟩,Z2778,Z3749⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4242,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1217 8),Z5579,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u44 Z2129 44),(R u121 Z2982 121)⟩,⟨⟨(R Z616 u108 108),Z5029,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5787,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2355,Z3266⟩,⟨⟨Z783,Z5150,Z783,Z783⟩,⟨(R u91 Z1596 91),(R (R Z6932 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2484 u108 108),Z3465⟩,⟨⟨(R Z1011 u52 52),Z5325,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1883 37),Z7680,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2829,Z3821⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4358,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1253 u72 72),Z5671,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R Z2219 u108 108) u123 123),(R u121 Z3142 121)⟩,⟨⟨Z674,Z5079,Z674,Z674⟩,⟨Z1511,Z5821,Z1511,Z1511⟩,Z2392,Z3283⟩,⟨⟨Z810,Z5172,Z810,Z810⟩,⟨Z1642,(R (R Z6973 u6 6) u70 70),Z1642,Z1642⟩,(R u98 Z2587 98),Z3591⟩,⟨⟨(R Z1041 u116 116),Z5386,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u37 Z1908 37),Z2873,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19355 ok19355)
