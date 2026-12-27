import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37615 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 70926621089857) (lf 8707655926492527198244) (lf 155653)) (node (lf 1859747) (lf 878300894926897196) (lf 1859747) (lf 1859747)) (node (lf 70922862469153) (lf 9372026947921477763116) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007331) (lf 9445453618654073847820) (lf 15504007331) (lf 15504007331))) (node (node (lf 401423) (lf 3457321) (lf 9445624786226239815748) (lf 401423)) (node (lf 33538124849165) (lf 1035937878545055816) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 9150611998930776129622) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 693632411967373326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416393365) (lf 3244381) (lf 12416393365) (lf 12416393365)) (node (lf 132503030833321) (lf 7379409283991684235292) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 12013699092) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 8781713106670514438158) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 878297595049787416) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526441) (lf 9298185919634883772444) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715324264476) (lf 990900781685899334) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816699) (lf 107762474844186) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 141304224751809) (lf 8781541981979301953572) (lf 4630618117)) (node (lf 125905692598437) (lf 878307492130979886) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231119008) (lf 8265006135112823734324) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 130307497435301) (lf 96766418878476) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1220629) (lf 3424567) (lf 8707863110767084290118) (lf 1220629)) (node (lf 61026184060967) (lf 1026938375871692886) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315496973) (lf 9298276037806919712880) (lf 7315496973) (lf 7315496973)) (node (lf 110621361578709332567834702) (lf 87970459942926) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 9150341751067296202780) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868629) (lf 1112510064977739808) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 7231862348601457147924) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 878296495806578716) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 8855301933377975222302) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701903) (lf 1071986465699643500) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224719085) (lf 7231862355198526914592) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13490266247) (lf 3514795) (lf 8707746005082144538672) (lf 13490266247)) (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943859833552900) (lf 9298122885732774887482) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 8117459182130410602508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 810733705035423890) (lf 3522881) (lf 9445795937305731367006) (lf 810733705035423890)) (node (lf 12819226767) (lf 1117018065000661092) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 1112496869495832588) (lf 14966972615) (lf 14966972615)) (node (lf 7584211053) (lf 96766553096206) (lf 7584211053) (lf 7584211053))) (node (node (lf 18143888187405) (lf 3482023) (lf 18143888187405) (lf 18143888187405)) (node (lf 319511) (lf 8264925057125391384604) (lf 319511) (lf 319511)) (node (lf 16711950489) (lf 1062947929356861476) (lf 16711950489) (lf 16711950489)) (node (lf 16443416757) (lf 108861583835156) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362346527) (lf 878294296917508126) (lf 4362346527) (lf 4362346527)) (node (lf 33538661785629) (lf 8264925063722461151272) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 9445372553860781031436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634616894) (lf 10737909792) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112161730035853) (lf 3424537) (lf 13153894460) (lf 112161730035853)) (node (lf 828759099802173604) (lf 1135014320964337722) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512069) (lf 9372062987713613070400) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 8781713105571002810380) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429642887) (lf 3178833) (lf 14429642887) (lf 14429642887)) (node (lf 3288703017) (lf 7084360455804573614104) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 1112485874513608718) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990128) (lf 8117459183229922230286) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121506572230805) (lf 3391869) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 8855301932278463594524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 107764152565820) (lf 14967070931) (lf 14967070931)) (node (lf 16712114361) (lf 7231862351899992031258) (lf 16712114361) (lf 16712114361))) (node (node (lf 123708011454623) (lf 878296496611885096) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 8264952087519248678956) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 7231817308207136849932) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841393) (lf 8191345248612301635616) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 990882084149493796) (lf 286739)) (node (lf 55528894308389) (lf 954870334929666092) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288176160) (lf 9371846805035894243374) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 59930162520101) (lf 7305649320498383061004) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 401441) (lf 3457327) (lf 8781641078763290329156) (lf 401441)) (node (lf 11879686309) (lf 1144024264971190283) (lf 11879686309) (lf 11879686309)) (node (lf 1925339) (lf 9150612004428334268512) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 8191048001141289992206) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416458905) (lf 3162463) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 8412426952121298173980) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 1071955127940530202) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 693635710502256660) (lf 2023603) (lf 2023603))) (node (node (lf 86441664369572614550798350) (lf 900827138058944536) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16711622825) (lf 9372026939125384740892) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 16577511494) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 8191246166121964421146) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 4764852231) (lf 141303956250849) (lf 8781650068370359042084) (lf 4764852231)) (node (lf 1026915284316102818) (lf 1008913530592428078) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1597507) (lf 8486403092794760036404) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 891789696731414540) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46732801155093) (lf 3359035) (lf 140750776959046) (lf 46732801155093)) (node (lf 91277957943850287122137102) (lf 1135024766928781398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 639588116323221516) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 6493992582353198022670) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981886983952621714) (lf 3539303) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 6862963500321660567580) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255833) (lf 16577200160) (lf 15101255833) (lf 15101255833)) (node (lf 7852564565) (lf 8117360107336654782484) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191075032088930599054) (lf 878307490923020316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 9371909846634584522782) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 5460875833932270125068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 90170691190816) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13423149190) (lf 3195149) (lf 8707755012281399296048) (lf 13423149190)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 1026937276964839618) (lf 9298239979323086733370) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8255299691) (lf 8191345237617185357836) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087519273109) (lf 3227973) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 131404458745999) (lf 1117019164512288870) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 1112511163147206668) (lf 14966972559) (lf 14966972559)) (node (lf 7584210993) (lf 891790796243042318) (lf 7584210993) (lf 7584210993))) (node (node (lf 51131384602653) (lf 3539315) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 9371729701549977747484) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 882803945067020336) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974951) (lf 122055723565076) (lf 974951) (lf 974951))) (node (node (lf 35736342732825) (lf 878304192522305566) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 8265006128515753967656) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 141304358985919) (lf 8117450185926272122912) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 3154370575) (lf 3162395) (lf 999907975236206652) (lf 3154370575)) (node (lf 102266259734690) (lf 963877535526600768) (lf 102266259734690) (lf 102266259734690)) (node (lf 647245) (lf 8412724213885960978504) (lf 647245) (lf 647245)) (node (lf 68727060930605) (lf 6051198666989325418510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1261025489527685140) (lf 3293521) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362477609) (lf 8412616101106624823320) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045637) (lf 1112510063769780238) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 8781541969884674048014) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682637) (lf 3383707) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639449) (lf 8412670146501176623132) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 135804450734140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 90170288537626) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 878307491728326696) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 84671790792716) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808609) (lf 122056528871456) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 8117450188125295378468) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1035935128222482476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744817) (lf 9371954891426951331886) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426148) (lf 8707601870102859120652) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1812111379) (lf 3375413) (lf 130855037943876) (lf 1812111379)) (node (lf 15906218149) (lf 1008922877850550356) (lf 15906218149) (lf 15906218149)) (node (lf 761933) (lf 9150666047623862812768) (lf 761933) (lf 761933)) (node (lf 9298240007367613317292) (lf 9445426598155821203470) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85231410240267290920763402) (lf 3375457) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 9371657643955939688476) (lf 434227) (lf 434227)) (node (lf 12618104422856248573974) (lf 806241101060374560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282395) (lf 1026927927625547800) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399003) (lf 6420223629252828135454) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298167940976811344028) (lf 1112519963132674118) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 8781641055673546145818) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1630343) (lf 9482770506747171700960) (lf 882802288551755824) (lf 1630343)) (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298113875234985246772) (lf 1630403) (lf 1630403)) (node (lf 61029808136231) (lf 1071933684510588940) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83418980840616371656237060) (lf 3522875) (lf 8781650099156684619868) (lf 83418980840616371656237060)) (node (lf 16040468655) (lf 1080987063388209163) (lf 16040468655) (lf 16040468655)) (node (lf 647239) (lf 1112477078286237708) (lf 647239) (lf 647239)) (node (lf 9372026984762366017742) (lf 8117306060842591354894) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537319477275) (lf 3260781) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002839869819446395028) (lf 8412490002516081475612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 1112519960582537248) (lf 15101239497) (lf 15101239497)) (node (lf 16712114405) (lf 8781442893991406600212) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 1008913529384468508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 9371972897029367824414) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 639588116927201292) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548161054703836) (lf 8191147090228696973344) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 122891) (lf 3326221) (lf 122057602613296) (lf 122891)) (node (lf 1333096278779019300) (lf 900827140340645946) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 9445723834631716569100) (lf 1941739) (lf 1941739))) (node (node (lf 5838725143) (lf 3162439) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 1135039060579942512) (lf 35737416622125) (lf 35737416622125)) (node (lf 925775) (lf 1062947927746248716) (lf 925775) (lf 925775)) (node (lf 8657969201) (lf 1071934784022216718) (lf 8657969201) (lf 8657969201))) (node (node (lf 51131384569869) (lf 3424633) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466535) (lf 7822257242551085383708) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1112510066051481648) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 140747421515796) (lf 2023655) (lf 2023655))) (node (node (lf 6509830169) (lf 963877533244899358) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 8117234002149041668108) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824415) (lf 8781532972581023940640) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 113261375774854) (lf 3326235) (lf 1153030364848504892) (lf 113261375774854)) (node (lf 128655344124066) (lf 1080971125838446656) (lf 128655344124066) (lf 128655344124066)) (node (lf 647179) (lf 9371981927318366765128) (lf 647179) (lf 647179)) (node (lf 110016382146554406048989228) (lf 7305577264003856629774) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261038684137005076) (lf 3539285) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 91882494649641645491191848) (lf 9150593950447406153752) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308434414017740820) (lf 16577052686) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007715) (lf 8707854072781503954958) (lf 1007715) (lf 1007715))) (node (node (lf 990879889489084564) (lf 3506559) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 990899682174271556) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833451) (lf 8191147086930162090010) (lf 8523833451) (lf 8523833451))) (node (node (lf 1008911880453079196) (lf 1008913530189774888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325167) (lf 8855337969871575646252) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 720652910220017676) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023611969) (lf 130852622024736) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597603) (lf 141304358904001) (lf 8781532974780047196196) (lf 1597603)) (node (lf 99517145063587) (lf 1135014320024813612) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695649) (lf 7084387492795500675124) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497681093) (lf 7231916387398939181068) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14161191059) (lf 3506485) (lf 8707854103567829532742) (lf 14161191059)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315497029) (lf 9372063005305799114848) (lf 7315497029) (lf 7315497029)) (node (lf 62129856897071) (lf 7231844330904412749838) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 7379454319987958022172) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 882803943993278496) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 8191075026037589147668) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 1135014318682636312) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325083) (lf 8855211861385427648542) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 16577708126) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 140747824168986) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 9482770504547611443392) (lf 7305793455477668479024) (lf 13355901063)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 9298239976024551850036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 107761535320076) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 99516339658901) (lf 3375425) (lf 140752253354076) (lf 99516339658901)) (node (lf 131404458762415) (lf 1144037463741677664) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 1112485874379390988) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 7231916388498450808846) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129237069845) (lf 3260783) (lf 51129237069845) (lf 51129237069845)) (node (lf 466967) (lf 9371720694350722990108) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 135800692375588) (lf 14295834777) (lf 14295834777)) (node (lf 16980549845) (lf 9932603412) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 1080971123422527516) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 9372080983420424912926) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 8190993956846249820172) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 882793492458733600) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 81000834017453136196747268) (lf 3277077) (lf 140749300564016) (lf 81000834017453136196747268)) (node (lf 11879653543) (lf 1026927929907249210) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 9150666030031676768320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925347) (lf 9445732841830971326476) (lf 1925347) (lf 1925347))) (node (node (lf 10671546515) (lf 3244363) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 1144050657881211000) (lf 62125695688745) (lf 62125695688745)) (node (lf 925793) (lf 806232303759261710) (lf 925793) (lf 925793)) (node (lf 141303419363505) (lf 107761669537806) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521223397525) (lf 3539321) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 9150422815860589019164) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 1062947930162167856) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259515448) (lf 8117288053041151606810) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 106113677910173) (lf 1080971123556745246) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 7379481350381815316524) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 8781316788803793485836) (lf 6510321697) (lf 6510321697)) (node (lf 9445881518900173848766) (lf 108862389141536) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 3288457229) (lf 3490079) (lf 1071978764487606332) (lf 3288457229)) (node (lf 59926672416805) (lf 954873085252239432) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679555) (lf 9150611997831264501844) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 8781316789903305113614) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253527) (lf 3490135) (lf 1253527) (lf 1253527)) (node (lf 106114751783081) (lf 9372026936926361485336) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 882803943187972116) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 8707863079980758712334) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 878287699444989976) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983244) (lf 1062957276212330564) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599003) (lf 990876586591354906) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 1116999921246863400) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 9298167914032467279916) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181475939) (lf 8191075021639542636556) (lf 7181475939) (lf 7181475939)) (node (lf 70926889525345) (lf 7231916400593078714404) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 548869) (lf 70926620958785) (lf 8781442902787499622436) (lf 548869)) (node (lf 1351717) (lf 878304193461829676) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 9150422825756193669166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8634112179769926238370) (lf 6493992581253686394892) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288604685) (lf 3506473) (lf 8191345268403510935620) (lf 3288604685)) (node (lf 59927477723173) (lf 1080973874818842696) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 9150621006130030886998) (lf 1925327) (lf 1925327)) (node (lf 139104127590605) (lf 7231817309306648477710) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253525) (lf 3277149) (lf 1253525) (lf 1253525)) (node (lf 132504104607917) (lf 7822131141761518780444) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295802005) (lf 1062947928283119636) (lf 14295802005) (lf 14295802005)) (node (lf 2056439) (lf 9445795893325266255886) (lf 2056439) (lf 2056439))) (node (node (lf 52228882915351) (lf 878300893584719896) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 9371972895929856196636) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 1112510067527876678) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 8781532969282489057306) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 141304224686305) (lf 120957285662756) (lf 2483200005)) (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231053472) (lf 8855301945472603127860) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820260036) (lf 8707655913298387664908) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 29138736029715) (lf 3473719) (lf 8781650087062056714310) (lf 29138736029715)) (node (lf 61027123601455) (lf 1035945575126450262) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832738501) (lf 9372063014101892137072) (lf 14832738501) (lf 14832738501)) (node (lf 110620845065368920025317422) (lf 8707583856803861233678) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337380) (lf 9371702679952213475356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 1112511164489383968) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 90169885884436) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 878297595318222876) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026797) (lf 9298023791147809767454) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 1153051258992459884) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719069) (lf 7305649331493499338784) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490266265) (lf 3547567) (lf 8781532981377116962864) (lf 13490266265)) (node (lf 11745419399) (lf 1026927929504596020) (lf 11745419399) (lf 11745419399)) (node (lf 954875284611965122) (lf 8855446063959214129210) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925227) (lf 8191246158425383026700) (lf 1925227) (lf 1925227))) (node (node (lf 954848893111279762) (lf 3547567) (lf 9445804944504986124382) (lf 954848893111279762)) (node (lf 16040583343) (lf 1135032463510175844) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 891789696731340812) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 8707655914397899292686) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129505521685) (lf 3359091) (lf 51129505521685) (lf 51129505521685)) (node (lf 93696104730989123072213014) (lf 8412499009715336232988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 1071955128611618852) (lf 16711753881) (lf 16711753881)) (node (lf 9298276040562678857908) (lf 8191345242015231868948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509830175) (lf 878296495940796446) (lf 6509830175) (lf 6509830175)) (node (lf 68723570810925) (lf 8412499016312405999656) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 5682263784414951669772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711701987074490430) (lf 1062937480237908000) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 112161730035853) (lf 3473689) (lf 1071964470836232252) (lf 112161730035853)) (node (lf 11745468579) (lf 1144021520219095098) (lf 11745468579) (lf 11745468579)) (node (lf 13490512069) (lf 9372081002112122585152) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478821) (lf 9445804899425009385484) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 9150395792063801491480) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 882803942785318926) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 8191246159524894654478) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506572230797) (lf 3416479) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 8412616103305648078876) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 135802839924796) (lf 16846151899) (lf 16846151899)) (node (lf 17249018041) (lf 7305649328194964455450) (lf 17249018041) (lf 17249018041))) (node (node (lf 106113677893785) (lf 878297596123529256) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 8412526040109193527340) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 7305604284502109274124) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 120957017227296) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 999889283538452516) (lf 548883)) (node (lf 55528894341157) (lf 963877534184423468) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 8855392014166615818286) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 64328745918533) (lf 8117306059743079727116) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1225005489071439884) (lf 3522863) (lf 122058944790596) (lf 1225005489071439884)) (node (lf 11879686285) (lf 1144024264971190339) (lf 11879686285) (lf 11879686285)) (node (lf 1053962173398220994) (lf 9298185957018279116896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855504637150434525356) (lf 84671925010446) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1515673) (lf 3211615) (lf 1515673) (lf 1515673)) (node (lf 1080969475564880044) (lf 8855148809891132719132) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 1112519960179884058) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 7231817312605183361044) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550765582) (lf 954870333587488792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 1062958375723958342) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 8707755000186771390490) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1171591) (lf 141303956250817) (lf 129753378816036) (lf 1171591)) (node (lf 1026919682362613922) (lf 1026927929101942830) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 565315) (lf 9298059832039456702516) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 990868890009960460) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801187861) (lf 3391803) (lf 8781713137456840015942) (lf 46732801187861)) (node (lf 11879702695) (lf 1144031966183538774) (lf 11879702695) (lf 11879702695)) (node (lf 14832738445) (lf 806222408020246540) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 738668408241160206) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 3178861) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 7084324429206577840156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711868617) (lf 1062947929088426016) (lf 16711868617) (lf 16711868617)) (node (lf 7852564533) (lf 8191147083631627206676) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843104918) (lf 900827138327379996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 8855446048566051340318) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 5903597691702104670220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153060609606975724) (lf 7231916398394055458848) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 109962438312070) (lf 3244301) (lf 8191345257408394657840) (lf 109962438312070)) (node (lf 10920724719606218145828) (lf 1135014320561684532) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 120955675049996) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3260741) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 1135033563021803622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 9395658764) (lf 16040714383) (lf 16040714383)) (node (lf 8657969261) (lf 990869989521588238) (lf 8657969261) (lf 8657969261))) (node (node (lf 33537050976269) (lf 3252619) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515671) (lf 6862999529118679597084) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 891811144321777712) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974935) (lf 8781650059574266019860) (lf 974935) (lf 974935))) (node (node (lf 4362346525) (lf 878307491057238046) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 666609714691473420) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 8191237162221244547104) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 81605370723245044522893318) (lf 3195163) (lf 13288128572) (lf 81605370723245044522893318)) (node (lf 128654538801314) (lf 1008913531800387648) (lf 128654538801314) (lf 128654538801314)) (node (lf 876621) (lf 9371954905720602493000) (lf 876621) (lf 876621)) (node (lf 68726792429613) (lf 6493920524759159963662) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10330428900450345598996) (lf 3375445) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 9371846792941266337816) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995510293) (lf 9529876494) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 9445624756539425865742) (lf 958563) (lf 958563))) (node (node (lf 121506572181645) (lf 3408255) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 9150539909450900865052) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 129754385449020) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 8707601877799440515098) (lf 8389615723) (lf 8389615723))) (node (node (lf 864779649745649816) (lf 900827139132686376) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 8855301941074556616748) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 8781343810401557757964) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 8781650066171335786528) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 8191237164420267802660) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1080958476085649452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 8855464071760653877294) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134568224772871192612) (lf 8781388846397831544844) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5570207763) (lf 3391797) (lf 140750642741316) (lf 5570207763)) (node (lf 15906218125) (lf 1026937276360065108) (lf 15906218125) (lf 15906218125)) (node (lf 893005) (lf 9298240000213807661152) (lf 893005) (lf 893005)) (node (lf 1957999) (lf 6051252710184853962766) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 3440993) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483379) (lf 6346436651858344083484) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 1112485875721568288) (lf 14967038163) (lf 14967038163)) (node (lf 1859763) (lf 7231844334202947633172) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326811) (lf 1035935126880305176) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751533025091634) (lf 8855193846986918133790) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811278492) (lf 14765416540) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419804) (lf 122056126218266) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134610055) (lf 9482770506747171700928) (lf 999895880608219184) (lf 10134610055)) (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 8412724202890844700724) (lf 1728707) (lf 1728707)) (node (lf 13208400242012121219110) (lf 7305793435686459179020) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 99516071190675) (lf 3309885) (lf 9445732885811436437596) (lf 99516071190675)) (node (lf 97318524477583) (lf 1080987068958376032) (lf 97318524477583) (lf 97318524477583)) (node (lf 778319) (lf 806234502648332300) (lf 778319) (lf 778319)) (node (lf 9372026984762366017710) (lf 8191093037137563779086) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521691) (lf 3309933) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098977826827436180) (lf 8855211860285916020764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950549) (lf 806241101328810020) (lf 16711950549) (lf 16711950549)) (node (lf 16712114389) (lf 882786895388966932) (lf 16712114389) (lf 16712114389))) (node (node (lf 1318945) (lf 1026927927893983260) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 9150620975343705309214) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 7231763265011608305676) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609204256988) (lf 96767761055776) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 221195) (lf 3211535) (lf 8781650074967428808752) (lf 221195)) (node (lf 1333096279248805926) (lf 954870335869190202) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 127008023044231) (lf 9298167925027583557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943843) (lf 122055186694156) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3227975) (lf 10671562903) (lf 10671562903)) (node (lf 3288719405) (lf 1144046255204073483) (lf 3288719405) (lf 3288719405)) (node (lf 925773) (lf 1112518859728715788) (lf 925773) (lf 925773)) (node (lf 13577380161132323242032) (lf 7305793436785970806798) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 85835946946058649289785356) (lf 3449251) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 1112511165563125808) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 9445804903823055896596) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293657) (lf 1008913529518686238) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 6510338081) (lf 8191020978444014092300) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106334) (lf 9445615759235775758368) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 113261375897743) (lf 3490077) (lf 999920069864292412) (lf 113261375897743)) (node (lf 1417261) (lf 1116999922857476160) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 9372026963314640552008) (lf 876635) (lf 876635)) (node (lf 110016824881924623630434348) (lf 8117234003248553295886) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893333) (lf 3359063) (lf 10268893333) (lf 10268893333)) (node (lf 97318524526761) (lf 9371954879332323426328) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509764628) (lf 1062947927880466446) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007699) (lf 8781641049076476379150) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489084556) (lf 3539327) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 1112510067393658948) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 96767358402586) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079192) (lf 1026927928699289640) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 9371846803936382615596) (lf 17114325151) (lf 17114325151)) (node (lf 17248821409) (lf 7231844329804901122060) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590897) (lf 8781713116566119088160) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 106663500726406) (lf 141304358772929) (lf 8117459195324550135844) (lf 106663500726406)) (node (lf 99517413499043) (lf 1144021519279570988) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197630113) (lf 7822257255745224917044) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681061) (lf 7305703363693911605260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403111059) (lf 3522869) (lf 8781641079862801956934) (lf 10403111059)) (node (lf 130303739076749) (lf 1135023667417153620) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 9372081019704308629600) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574767) (lf 7305631307199385174030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 7822176177757792567324) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1112496870838009888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 87970862596116) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 1144021517937393688) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845889723) (lf 8855220868584682405918) (lf 16845889723) (lf 16845889723)) (node (lf 69825498701915) (lf 1071978769118249054) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224768237) (lf 9445804907121590779930) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13356032135) (lf 9482761497348356702400) (lf 8117450194722365145136) (lf 13356032135)) (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943860034904130) (lf 9372026952319524274228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1108016365720846502) (lf 8707745985290935238668) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117108525703317) (lf 3408193) (lf 129757271130206) (lf 117108525703317)) (node (lf 131403519221903) (lf 1035953271707844708) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 98415686418444) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7305703364793423233038) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025421) (lf 3285391) (lf 33537051025421) (lf 33537051025421)) (node (lf 417831) (lf 6862972507520915324956) (lf 417831) (lf 417831)) (node (lf 16711852185) (lf 882803944261713956) (lf 16711852185) (lf 16711852185)) (node (lf 16980549813) (lf 8117450179329202356244) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846489) (lf 1116999920441557020) (lf 2214846489) (lf 2214846489)) (node (lf 35738221912093) (lf 7379481348182792060968) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699514015) (lf 78074720927756) (lf 140202699514015) (lf 140202699514015)) (node (lf 69826438225983) (lf 891800691847692320) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11544002701) (lf 3326229) (lf 8781713125362212110384) (lf 11544002701)) (node (lf 11879653541) (lf 1035935129162006586) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9298239982621621616704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 129751768203276) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 3260747) (lf 14429642899) (lf 14429642899)) (node (lf 4362477615) (lf 1144052856904466556) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473472877428808) (lf 806234502782550030) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 141303419347121) (lf 8707745986390446866446) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223397517) (lf 3187075) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 9297996768450533867548) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 1112518862144634928) (lf 14832853203) (lf 14832853203)) (node (lf 1693419988264583224) (lf 87971265249306) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123705863954589) (lf 1116999920575774750) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313249) (lf 5903651734897633214476) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 8707755003485306273824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122893) (lf 3309861) (lf 15838576700) (lf 122893)) (node (lf 33538393350157) (lf 963880284506996808) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 9372026969911710318676) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 9445399576558056931342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805780629) (lf 3539287) (lf 10805780629) (lf 10805780629)) (node (lf 132503030849705) (lf 6198817663272125448220) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 990890334245060628) (lf 14832804037) (lf 14832804037)) (node (lf 2056437) (lf 129751902421006) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454295) (lf 878288798956634136) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 105180088500219139439820828) (lf 1112518863486812228) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980598971) (lf 999883785980313626) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 1135014319756378152) (lf 1351843) (lf 1351843)) (node (lf 70922862567457) (lf 9371954890327439704108) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 87970325725196) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 8117360116132747804708) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 155655) (lf 70926084087873) (lf 882795691481989156) (lf 155655)) (node (lf 29140078370853) (lf 878307491996762156) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 8265006131814288850990) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 738667308729532428) (lf 1876069) (lf 1876069))) (node (node (lf 270349) (lf 3522857) (lf 120959433146436) (lf 270349)) (node (lf 59926403915789) (lf 1117002671837872200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794243) (lf 9372026971011221946454) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 7305604285601620901902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416458905) (lf 3293533) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607913) (lf 7895918118056491204636) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416725) (lf 1112518860265586708) (lf 16443416725) (lf 16443416725)) (node (lf 2023651) (lf 5903651739295679725588) (lf 2023651) (lf 2023651))) (node (node (lf 52228882915343) (lf 878304192119652376) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711688377) (lf 9150666010240467468316) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 1112511167039520838) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 9445615755937240875034) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4630683653) (lf 141304224686273) (lf 122056797306916) (lf 4630683653)) (node (lf 125906229502117) (lf 954870335063883822) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 8265042163909842763828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 8781442889593360089100) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 29139004497941) (lf 3506487) (lf 129755660517446) (lf 29139004497941)) (node (lf 11142112670088899641358) (lf 1080981571400237142) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906480325) (lf 9372081028500401651824) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332567638062) (lf 8781370833098833657870) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 981886983952629915) (lf 3424615) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255881) (lf 10737836064) (lf 15101255881) (lf 15101255881)) (node (lf 8389566549) (lf 8707601874500905631764) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 878300893853155356) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 9371846796239801221150) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 1153052358504087662) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8117306070738196004896) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11275534470) (lf 3383707) (lf 8191246178216592326704) (lf 11275534470)) (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649893058) (lf 9298167921729048674362) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813074) (lf 3178821) (lf 130857722298476) (lf 954862087250813074)) (node (lf 16040452239) (lf 1144039662764933220) (lf 16040452239) (lf 16040452239)) (node (lf 13893165199) (lf 1112497969007476748) (lf 13893165199) (lf 13893165199)) (node (lf 8657969263) (lf 8781442890692871716878) (lf 8657969263) (lf 8657969263))) (node (node (lf 33537319477261) (lf 3391859) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 9150368772665060474908) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 1153057305299779620) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991351) (lf 120956211920916) (lf 991351) (lf 991351))) (node (node (lf 53330676293663) (lf 878297595452440606) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 8486285992607378423848) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 5903624713299868942348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358985967) (lf 1071944679626866720) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1171471) (lf 3490073) (lf 1153029265336860732) (lf 1171471)) (node (lf 12550791341) (lf 900827140743299136) (lf 12550791341) (lf 12550791341)) (node (lf 1646791) (lf 9371900862525073948744) (lf 1646791) (lf 1646791)) (node (lf 68727060930661) (lf 5682263785514463297550) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (node (lf 4362477613) (lf 7822284261949826400280) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 891811142040076302) (lf 1744981) (lf 1744981)) (node (lf 140753663541424) (lf 108861181181966) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 88521223348365) (lf 3539325) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 9371846795140289593372) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 108863664209980) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 8117306067439661121562) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863938201) (lf 878300894658461736) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 9371756731943835041836) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 8117261023746805940236) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 8781641058972081029152) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 11006345252) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228420168508112928) (lf 8855401021365870575662) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930162274341) (lf 8191093036038052151308) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1204243) (lf 3178801) (lf 8707863109667572662340) (lf 1204243)) (node (lf 15906250925) (lf 1144024269602144328) (lf 15906250925) (lf 15906250925)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 8707556835206096961550) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 9150296715071022415900) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248672278) (lf 806234503990509600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056403) (lf 8117261028144852451348) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 963877532842246168) (lf 88521357615255) (lf 88521357615255)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344076) (lf 1112518863621029958) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 8191345245313766752282) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1237127) (lf 141303956119745) (lf 130852890460196) (lf 1237127)) (node (lf 1026919682631049378) (lf 1035935128356700206) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 9371846808334429126708) (lf 581699) (lf 581699)) (node (lf 1099008066820014244) (lf 999876089398919180) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 9445795924111591833670) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 1026943873429831776) (lf 12819243183) (lf 12819243183)) (node (lf 15906480269) (lf 1112467182681440268) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735727) (lf 7231862345302922264590) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236565) (lf 3195245) (lf 18143888236565) (lf 18143888236565)) (node (lf 1098979476296319140) (lf 7822194192156302082076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430052505) (lf 1112518861070893088) (lf 14430052505) (lf 14430052505)) (node (lf 7852433461) (lf 96766955749396) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104910) (lf 954870333855924252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860085) (lf 8855464062964560855070) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 6051171644292049518604) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606975708) (lf 7305703374689027883040) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13423149208) (lf 3260685) (lf 120958090969136) (lf 13423149208)) (node (lf 10920724719606218145828) (lf 1144021519816441908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 8855401031261475225664) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 8707854071681992327180) (lf 15906726115) (lf 15906726115))) (node (node (lf 2080579607) (lf 3293509) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 1144040762276560998) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 12013633548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186161) (lf 999877188910546958) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129237020685) (lf 3375481) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023609) (lf 7084360458003596869660) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 1112497971423395888) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040055) (lf 129752305074196) (lf 2040055) (lf 2040055))) (node (node (lf 6509830173) (lf 900827138461597726) (lf 6509830173) (lf 6509830173)) (node (lf 4362592315) (lf 9371846801737359360040) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329693) (lf 7231790286609372577804) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887615) (lf 107762877497376) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 95668115988614) (lf 3244315) (lf 1062958370958917692) (lf 95668115988614)) (node (lf 128655344124076) (lf 1026927930309902400) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 8855464086054305038408) (lf 745551) (lf 745551)) (node (lf 110016824881924623630630988) (lf 666610814203101198) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261038683667218452) (lf 3391829) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 7583703081) (lf 8486511163792654336024) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262509879364) (lf 12013649934) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 8191345238716696985614) (lf 958547) (lf 958547))) (node (node (lf 720662262378037388) (lf 3441023) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362543145) (lf 9298113862040845713436) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057755) (lf 130853897093180) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 7231916395095520575514) (lf 8389615707) (lf 8389615707))) (node (node (lf 1008894837821505688) (lf 954870334661230632) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325179) (lf 8265042159511796252716) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 6051252709085342334988) (lf 17248821469) (lf 17248821469)) (node (lf 70927023743073) (lf 9445732852826087604256) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335443) (lf 141304358969537) (lf 107763145932836) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 1080971124496269356) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115288670369) (lf 9150666020136072118318) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604253569890156580) (lf 9445471633052583362572) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10134659219) (lf 3424565) (lf 8191345269503022563398) (lf 10134659219)) (node (lf 97318390243469) (lf 1035944475614822484) (lf 97318390243469) (lf 97318390243469)) (node (lf 630797) (lf 9372026976508780085344) (lf 630797) (lf 630797)) (node (lf 69826572574827) (lf 6493974567954688507918) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85232590957989897477251082) (lf 3490145) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482931) (lf 6420223628153316507676) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 98417028595744) (lf 14967038151) (lf 14967038151)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 1080971123154092056) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9150341752166807830558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 1062970470351863900) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419772) (lf 8781650062872800903194) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 9482770506747171569856) (lf 11811651632) (lf 11208351879)) (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9298167918430513791028) (lf 1859779) (lf 1859779)) (node (lf 13208400242012120989734) (lf 8117450174931155845132) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 99516339626131) (lf 3326269) (lf 129757136912476) (lf 99516339626131)) (node (lf 131403519221927) (lf 1117015865977405536) (lf 131403519221927) (lf 131403519221927)) (node (lf 909391) (lf 1112479277309526028) (lf 909391) (lf 909391)) (node (lf 8855513644349823500462) (lf 90169483231246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 3342701) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 9150359765465805717532) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 1112485875990003748) (lf 15101239449) (lf 15101239449)) (node (lf 16712114357) (lf 990873288056471572) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022470681) (lf 1035935127148740636) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 9371981904228622581790) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579599) (lf 7305550241306580729868) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 8707655924293503942688) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155085) (lf 3440913) (lf 129754184122416) (lf 1155085)) (node (lf 1333096279248805924) (lf 963877535123947578) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 7896134315035445444742) (lf 9371954901322555981888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846282987) (lf 8707863078881247084556) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3162443) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1144046259834699888) (lf 35737416622121) (lf 35737416622121)) (node (lf 794697) (lf 1071955127001006092) (lf 794697) (lf 794697)) (node (lf 141303419363565) (lf 8117450176030667472910) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564839) (lf 8412553052910864777244) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 12013928496) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 720660606801412122) (lf 2039929) (lf 2039929))) (node (node (lf 6510092321) (lf 1026927928028200990) (lf 6510092321) (lf 6510092321)) (node (lf 4228341807) (lf 8855464068462118993960) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329633) (lf 81373255860236) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 8117459193125526880288) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 927837191354310790) (lf 3440927) (lf 14764703804) (lf 927837191354310790)) (node (lf 33538393350181) (lf 1135014321366990912) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291233317385855844362) (lf 9372081006510169096264) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 110016824868412175078228012) (lf 81373390077966) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893333) (lf 3408215) (lf 10268893333) (lf 10268893333)) (node (lf 106114751783085) (lf 8855464059666025971736) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804051) (lf 1071955127135223822) (lf 14832804051) (lf 14832804051)) (node (lf 811091) (lf 9445723835731228196878) (lf 811091) (lf 811091))) (node (node (lf 990878240020267148) (lf 3309953) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120639529) (lf 8412724189696705167388) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556749) (lf 13154803780) (lf 68725718556749) (lf 68725718556749)) (node (lf 17114833147) (lf 8707655920994969059354) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453062808) (lf 1035935127954047016) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 7305631306099873546252) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590881) (lf 9445804910420125663264) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1409392645) (lf 141304224751857) (lf 108862657576996) (lf 1409392645)) (node (lf 125906229436579) (lf 878300895061114926) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194036617376) (lf 8855274923874838855732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134706081079493) (lf 8117360102938608271372) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161240211) (lf 3359031) (lf 9445723866517553774662) (lf 14161240211)) (node (lf 1062946280693858444) (lf 1144030866671910996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315628109) (lf 9298240002412830916708) (lf 7315628109) (lf 7315628109)) (node (lf 69826438324327) (lf 8117288046444081840142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 8264898035527627112476) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 891811143248035872) (lf 15101255893) (lf 15101255893)) (node (lf 8121131109) (lf 8707583860102396117012) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 878288799225069596) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845856923) (lf 9297996769550045495326) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 16577822828) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 6493992592248802672672) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11342651527) (lf 3227907) (lf 8191237171017337569328) (lf 11342651527)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 97926090784102505085681668) (lf 8855301948771138011194) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 8781532961585907662860) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136316053) (lf 3440961) (lf 130856782774366) (lf 117110136316053)) (node (lf 11745419407) (lf 1080989262411497539) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 135799081762828) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 8117360104038119899150) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069837) (lf 3309935) (lf 51129237069837) (lf 51129237069837)) (node (lf 516135) (lf 7822203199355556839452) (lf 516135) (lf 516135)) (node (lf 16711950537) (lf 12013830180) (lf 16711950537) (lf 16711950537)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 1135014318951071772) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 7822203205952626606120) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 8707502790911056789516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747998) (lf 990879885126238240) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13691486349) (lf 3375385) (lf 990899676335603772) (lf 13691486349)) (node (lf 12416524453) (lf 1080971125435793466) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9372026958916594040896) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 130851279847436) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3293515) (lf 10671546503) (lf 10671546503)) (node (lf 7583703087) (lf 7084252369413516525592) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 1112479277443743758) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 8781532962685419290638) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 121506840682651) (lf 3219847) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 9371783744745506291740) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 1112519961656279088) (lf 16846135515) (lf 16846135515)) (node (lf 1693423836756623416) (lf 6493992588950267789338) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 106113677910169) (lf 1135014319085289502) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 8657838113) (lf 6493947545257412608012) (lf 8657838113) (lf 8657838113)) (node (lf 2105473) (lf 8781541979780278698016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 3288604687) (lf 3375401) (lf 17180917820) (lf 3288604687)) (node (lf 59927477755949) (lf 1008916280780783688) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 8855446079352376918102) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 5903651735997144842254) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349909) (lf 3178845) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 6346391615862070296604) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 1112510064172433428) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 130851414065166) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 878294296514854936) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 8855464061865049227292) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726917660) (lf 1071964475467087940) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114816747) (lf 10335256602) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235063971) (lf 1144021519011135528) (lf 15235063971) (lf 15235063971)) (node (lf 70922862534705) (lf 8855464070661142249516) (lf 70922862534705) (lf 70922862534705)) (node (lf 15772459235) (lf 8707583855704349605900) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 8191147092427720228900) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 286727) (lf 116061638510497148122693696) (lf 891802890870947876) (lf 286727)) (node (lf 55528357437477) (lf 900827139401121836) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 8855301942174068244526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930162520133) (lf 7231862344203410636812) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 401421) (lf 3440943) (lf 8707854102468317904964) (lf 401421)) (node (lf 59927477723149) (lf 1135017070347386952) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925315) (lf 8855464099248444571744) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167116) (lf 8117261024846317568014) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1319065) (lf 3342685) (lf 1319065) (lf 1319065)) (node (lf 864788446912544936) (lf 8264852999531353325596) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9003002017000365523092) (lf 1071955127537877012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 6493947549655459119124) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550798358) (lf 878307490654584856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 9298239962830412316700) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 13289021510) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8117459189826991996954) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 8707863092075386617892) (lf 4630814725)) (node (lf 810742502202319010) (lf 963877534318641198) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1153027619828400288) (lf 8412616116499787612212) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1062975421309026468) (lf 882782497342455820) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 46731190542357) (lf 3522871) (lf 130855172161606) (lf 46731190542357)) (node (lf 11142328850567662002214) (lf 1117010368419266646) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 9372081032898448162936) (lf 13758931085) (lf 13758931085)) (node (lf 110621361578709332299202606) (lf 9445453619753585475598) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568007182266614972436) (lf 6641602571436743295004) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950551) (lf 12013797408) (lf 16711950551) (lf 16711950551)) (node (lf 8389566517) (lf 7231916391796985692180) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 878304192388087836) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 9371900839435329765406) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186958) (lf 1153057310265835630) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527069) (lf 8191093047033168429088) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13423018118) (lf 3178765) (lf 108863462883376) (lf 13423018118)) (node (lf 8486285992611741450374) (lf 1080971125033140276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276696404162) (lf 9298185936127558189114) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960547) (lf 8707754992490189996044) (lf 7449960547) (lf 7449960547))) (node (node (lf 954862087519248530) (lf 3195205) (lf 140753327095916) (lf 954862087519248530)) (node (lf 131403384938639) (lf 1080990367493259366) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 1112510063635562508) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202545) (lf 882783596854083598) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129505521677) (lf 3506547) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 9297942725255005323292) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 98418102337584) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1040503) (lf 9445723839029763080212) (lf 1040503) (lf 1040503))) (node (node (lf 2214830105) (lf 878300893987373086) (lf 2214830105) (lf 2214830105)) (node (lf 68723570745373) (lf 8855220874082240544808) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 6051198665889813790732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985951) (lf 7305793446681575456800) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2080497671) (lf 3522841) (lf 990900775847247932) (lf 2080497671)) (node (lf 15772016813) (lf 954870336271843392) (lf 15772016813) (lf 15772016813)) (node (lf 1646789) (lf 9371909869724328706120) (lf 1646789) (lf 1646789)) (node (lf 62129722662957) (lf 5903624714399380570126) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330428900450345598996) (lf 3260753) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7583703085) (lf 9298023787849274884120) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 1112497969141694478) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663525040) (lf 8707754993589701623822) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 121506840682645) (lf 3359103) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639465) (lf 8265096193911231774748) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 135802974158908) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8191093043734633545754) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454621) (lf 878304193193394216) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 8191048000041778364428) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808625) (lf 9445723845626832846880) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1062939679261163556) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1026927928967725100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 8855446057362144362542) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382426180) (lf 90169349013516) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1543675923) (lf 3309873) (lf 129755526299716) (lf 1543675923)) (node (lf 11611185293) (lf 963886881576763476) (lf 11611185293) (lf 11611185293)) (node (lf 630853) (lf 9371981940512506298464) (lf 630853) (lf 630853)) (node (lf 9298226494919463764140) (lf 8781343811501069385742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 3318163) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564863656) (lf 9297870667660967264284) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104419007622332438) (lf 1112479278651703328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615247) (lf 1008913529116033048) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 1071965574978715718) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889361469) (lf 120956614574106) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1368199) (lf 141303419248833) (lf 140748495257636) (lf 1368199)) (node (lf 1026919682631073957) (lf 1080971124630487086) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1614019) (lf 8412670159695316156468) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 9395732492) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 3506491) (lf 122060555403356) (lf 83418980840616371454885892)) (node (lf 11879702671) (lf 1035951072684589152) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 806232303625043980) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 7305649321597894688782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 3244397) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098979476296319124) (lf 8264916049926136627228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 1071955128343183392) (lf 16711868569) (lf 16711868569)) (node (lf 16980582645) (lf 8707655917696434176020) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 963877533110681628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064438813) (lf 9150611968144450551838) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606910172) (lf 8117360113933724549152) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 106507) (lf 3293453) (lf 8707854091473201627184) (lf 106507)) (node (lf 1333091880732508196) (lf 878307492936286266) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 8781641047976964751372) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838675991) (lf 3342661) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 1117024662070427760) (lf 26941189365801) (lf 26941189365801)) (node (lf 794703) (lf 16577036300) (lf 794703) (lf 794703)) (node (lf 7584194609) (lf 9529950222) (lf 7584194609) (lf 7584194609))) (node (node (lf 51131384569877) (lf 3408249) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 990890336124108848) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089207) (lf 130851816718356) (lf 2089207) (lf 2089207))) (node (node (lf 4362346521) (lf 954870333990141982) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 8855392010868080934952) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051105) (lf 7305577262904345001996) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 8707745996286051516448) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 113260302033030) (lf 3277083) (lf 1071965570347876412) (lf 113260302033030)) (node (lf 128655344107682) (lf 1035935129564659776) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 9371972920119112007752) (lf 876623) (lf 876623)) (node (lf 110016824881924623630630956) (lf 7231790287708884205582) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1261038684137005078) (lf 3490133) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 7583834161) (lf 8855446045267516456984) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262509879316) (lf 9530433550) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958515) (lf 120955809267726) (lf 958515) (lf 958515))) (node (node (lf 8117288054694580748428) (lf 3473791) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543129) (lf 9371900838335818137628) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 135805658841148) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 8117360110635189665818) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773784) (lf 963877533915988008) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 8486403088396713525292) (lf 12819226783) (lf 12819226783)) (node (lf 15101304993) (lf 6493974566855176880140) (lf 15101304993) (lf 15101304993)) (node (lf 70927023743041) (lf 129753110380576) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1597587) (lf 141304358904033) (lf 8707745998485074772004) (lf 1597587)) (node (lf 95119098552483) (lf 1116999921515298860) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695665) (lf 9372026949020989390894) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382180388) (lf 792710504258076684) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10403094675) (lf 3473717) (lf 120959567364166) (lf 10403094675)) (node (lf 130304007577765) (lf 1080980471888609364) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755205) (lf 9298276029010826690656) (lf 6241755205) (lf 6241755205)) (node (lf 69826572574823) (lf 720654009731645454) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85232590957988797898440714) (lf 3514795) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532083) (lf 6862945485923151052828) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 135800423940128) (lf 14967038103) (lf 14967038103)) (node (lf 9224480056518695862450) (lf 8117288049742616723476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326807) (lf 1116999920173121560) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751532957909018) (lf 9371702681051725103134) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976408625308) (lf 1071977669606621276) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 129752707727386) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 9482770506746634698944) (lf 1062946276330930224) (lf 13355835527)) (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8191237151226128269324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670547) (lf 3350935) (lf 130856648556636) (lf 117108525670547)) (node (lf 105015240155279) (lf 1135030264486920288) (lf 105015240155279) (lf 105015240155279)) (node (lf 647183) (lf 806241099718197260) (lf 647183) (lf 647183)) (node (lf 9372026984762365821102) (lf 8707601871202370748430) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 33537051025429) (lf 3211631) (lf 33537051025429) (lf 33537051025429)) (node (lf 466983) (lf 9297933718055750565916) (lf 466983) (lf 466983)) (node (lf 16711852233) (lf 98417297031204) (lf 16711852233) (lf 16711852233)) (node (lf 16980549861) (lf 999880487445430292) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214846493) (lf 1080949679992307723) (lf 2214846493) (lf 2214846493)) (node (lf 35738221977629) (lf 9372026940224896368670) (lf 35738221977629) (lf 35738221977629)) (node (lf 122609976598687) (lf 8117206980551277395980) (lf 122609976598687) (lf 122609976598687)) (node (lf 70927023824991) (lf 8781442900588476366880) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 3020136461) (lf 3227925) (lf 130853695766576) (lf 3020136461)) (node (lf 11342766245) (lf 1008913531397734458) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 8855464081656258527296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 8781650055176219508748) (lf 1958123) (lf 1958123))) (node (node (lf 14429659287) (lf 3195211) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 1135043458626453624) (lf 3288719401) (lf 3288719401)) (node (lf 925769) (lf 1112519959240359948) (lf 925769) (lf 925769)) (node (lf 132507192107185) (lf 8191237152325639897102) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85837127663781805736280076) (lf 3506553) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564823) (lf 8855274910680699322396) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 16577331248) (lf 6376087579) (lf 6376087579)) (node (lf 1693423836756623476) (lf 7231844337501482516506) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 88521357631641) (lf 1035935127282958366) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 7084333445201925619756) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 8707529812508821061644) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 8191246169420499304480) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2214715405) (lf 3473695) (lf 1062971565098647612) (lf 2214715405)) (node (lf 26941055082509) (lf 1144021520621748288) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 9150593983432754987092) (lf 1695949) (lf 1695949)) (node (lf 110016824881924623227781164) (lf 8707529813608332689422) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10805780631) (lf 3424599) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849709) (lf 9298239960631389061144) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 806241100255068180) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 122055320911886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489035404) (lf 107214463729675) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120639513) (lf 9150593952646429409308) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 16577495108) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 882790193923850266) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 1080971124227833896) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 8855446056262632734764) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 8117288045344570212364) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 792723698397610020) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 2483134469) (lf 141304224751841) (lf 8707755005684329529380) (lf 2483134469)) (node (lf 99517413531813) (lf 878304193596047406) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231119024) (lf 7822284277342989189172) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134706081079461) (lf 8191147079233580695564) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7748434236364146507923) (lf 3408183) (lf 122059079008326) (lf 7748434236364146507923)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 6241755149) (lf 9372026978707803340900) (lf 6241755149) (lf 6241755149)) (node (lf 69826438291503) (lf 8191075022739054264334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 8855193845887406506012) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430150857) (lf 1112497970349654048) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 6493992585651732906004) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 9371783745845017919518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 16577839214) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 738678303845810208) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13490135175) (lf 3416479) (lf 107763951239216) (lf 13490135175)) (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 9371846811632964010042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 9445615748240659480588) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136348821) (lf 3506497) (lf 140752387571806) (lf 117110136348821)) (node (lf 16040452263) (lf 1080989267981631588) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 882803942651101196) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8191147080333092323342) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51131384569883) (lf 3457393) (lf 51131384569883) (lf 51131384569883)) (node (lf 516119) (lf 7895990175650529263644) (lf 516119) (lf 516119)) (node (lf 15101141145) (lf 16577232932) (lf 15101141145) (lf 15101141145)) (node (lf 16443547829) (lf 8191246162823429537812) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 1144021518205829148) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311901) (lf 7895990182247599030312) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 8781289767206029213708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747966) (lf 999887084515196960) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13691617421) (lf 3408153) (lf 999906875724562492) (lf 13691617421)) (node (lf 12416589993) (lf 1116999922454822970) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 9298276011418640646208) (lf 4899528773) (lf 4899528773)) (node (lf 62129722712165) (lf 140746884644876) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 14429708439) (lf 3342667) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 9297870665461944008728) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 806241099852414990) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 9445615749340171108366) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 86322065875085) (lf 3375485) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 7822284264148849655836) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 107756703416371) (lf 14832853147) (lf 14832853147)) (node (lf 17249018101) (lf 738675005310926874) (lf 17249018101) (lf 17249018101))) (node (node (lf 123705863954585) (lf 1144021518340046878) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695200) (lf 693631312455745548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841401) (lf 9445624766435030515744) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 270351) (lf 3424553) (lf 108864805060676) (lf 270351)) (node (lf 59926672416781) (lf 1026930679290298440) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 9150593984532266614870) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 6493947546356924235790) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780629) (lf 3195229) (lf 10805780629) (lf 10805780629)) (node (lf 106114751766697) (lf 6420178592157042720796) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 1112511163684077588) (lf 14832803989) (lf 14832803989)) (node (lf 2007251) (lf 140747018862606) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165847) (lf 878296495538143256) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622837) (lf 9150611967044938924060) (lf 16711622837) (lf 16711622837)) (node (lf 105181121517887267174711324) (lf 1112519962998456388) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816731) (lf 8117450182627737239578) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368227) (lf 878297596391964716) (lf 1368227) (lf 1368227)) (node (lf 70922862534689) (lf 9298239971626505338924) (lf 70922862534689) (lf 70922862534689)) (node (lf 15369789603) (lf 8781370831999322030092) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089889) (lf 96768029491236) (lf 70926621089889) (lf 70926621089889)))))))
set_option maxRecDepth 524288 in
private def p37615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ec481922d1d3617ac2e185651d0a04fc267857ca45b11b4234922ca47f00d401982c9241a1d4c0f9852f021220d41b087010f6148b62ec922ca47b24c491dd10b0af948e61478226a46f15642e152358ab21f2c2f185c2a00f401c773827d1d91401e139923520da41bc13c922b200d48d6139827504fa407c855922b858a195c8a047d18fba12cc25a84b7095e11bc2368469245619cc498893b1206133c0438089246248cc7748ee31b6a3b243e88ee10afa053c095813f1ce20174742847b226548ce2579226a463489c74d47d18bca12ac0b485590b86163c2c987d1245f1ce43d5522d829215f2915c4b7095e489c77352298cae09c2913c02b00dd489683887cb20dd488e23784692142488c8345131895644c2911c27d0ce5488623d8477243f1d4c3a785bca43b11f415e81ff04d5486e1a887130c75486615d807090df24ec43752178db21ada90ac1fb04e1484e3e585c2a42307ec114520f8b8a2412906c41308320d82905c47924130c6c18c801aa1db43b433952078492012a902c83b0d5a20d2447c90f111d480e20c883aa40312a4328848aa3ff06540cc8360926708d486445c5921e24ca2e0c5c5090217028afc74f07da457a3ebc74f0fad47f63bd87aaa3f7119c22351f98ed21d1c3f0869b0f7d47de18a80b906fa0cba8facdef027a3eba8f9c34b068e06c28f8c5e50b25237e46f8474a3df231c47151ed87ce107a8f5c541008d47a61c19199870201124b3d19912cd479e4ae892ca3cb0f9c40c8424872b0c4c0878394a3c70c4c1ca51e1917225a64b489668ecb1d341c48764a3bf155c0c28112a3bb079c21148c792ba231a8edc11323b343bc42351d790a222dc46751d59212256c47048c19182230c4b251d38206011a44ac953112947460548324915325a445451cf9cd601ec6e451cd827a3c2a8e5c07b1db14726823845f207d471e11f863ca38b22ec20151c39e2637340978f0aa38302a479e51bf81a2137428751bd8e9e16bc3eb83570a3546ee05291b9a2d20c928dbc74d0ec9455e3a69156a36b13d438b51b387ca10928bdc74506d645ea8d8c107008d46be3a6838922ad46b61f886b4a2ff1cdc8bf51ab87020f9c182841ea35302f42c751a78e8a1c7c874875b11e7466447950f5868643d443e51a582a23ce244dc14f1bc9210e421889a864b0c4419251a38e9e1dd43e951a192c623b28cfcdf508be37ca8ced18901d9466e18a83790e760cba44ec3430eb622748ccc969129920fe41f88ab072546161ba87452309465e8c1825291032504440519586f2107a8c9c67f0f5d464645e895192a625428bec3b522f9463e39b87aca31b01a488f518b81de4626420895686670c5419951878eea1eaa8c2c2530eb6460e440894112a9460618a8379065d45fe33d87aaa2fb0dd43a283110e4208148bdc75b06463cd6449894e835b13fc06341a983520d5c0d64f099e1204f479a51798e761eb28bbc7750f5945d642188c0a2e7041c0225171a2b203ba430c95310c145be05080ea924f2504493516d8e9a1cc48b183490ec945ae3a6873506fe1d928b4d16501d5250e4b1885e908b21144a186f6a2cf452c42e51659126217a8b1c5fb0c7918b61a1862d0805458645d889392c6224a8afc7810fad4576422889d068521fe45e895310fd24864b48920a2b70d0c87a885ca2b321844a988bca2af1cbc3b2493f928224fa782c1471e094556387836090c70dcc12980ef1102250443151539172100a8a8c0e306c1219609e812f1e2d21064208864a29f0c5c3a787810e2d0cb618a832c86630c54198514d8ede0e4e1898392a29725a447951498eea1f528a3c651228145162f7914381fe059c0fa514183f609aa89fc8cb10b324ec42c47b38abe048a195c31506551ebe3d986fb0f5d44f639b87b122771c2c31251398e721ec289bc3cf08160d0c316d0f51171189e3a882410c0218ea213c6270dfa18b2211c427068e108a89acc55192a200464c4ca198b232843f28ca2a267025c091513182d20172897c73d0c4544b640d83e70fad44ae0b2805ca25302ec02e5127882e10441b045158a2a1152892c29b095a017a891c92f1193252c464512186aa107a288c74b0a2105ae255816b00b9447e15488878686221c4a988a088af10c422b511d894e017a88dc381070e07ca88cc29500bd22264a08888a22f0c6c06c90e48c7f08fc31f5115848a17ec31d511380de01c4024804701be0fbc1c390e4a2230ac435a510f86f21082886c84d221724ec4815109885612643068027087d441e07d80c0a20b009c215843f0426440e466887b921e21ea880c38704c143fe1c18424a1fb258c4a248d192b6234287dc011009143e63618670a1ef0d0c44890f592d22272879c25b0091439e1f9877521cd43c607b8360a1df256c43450ed9266243c42750eb8ade1c943cb4915922e2452874c4dd0a19439e3a785b3101a1f5a872c751047e0d82871c3ed0f020e7a870c7290cce433a86fc4cb00e943763a584dd0e5210e4287861711e625a448c50db894e111286cc3d1038a102a357c74f0d5e435e1228640a1ab1a6411b82a6a1a708fc31d50d18a36035c2a750cf8bee1842866c3650622082c1da832299071d243a58c8298070f341e78c02a1970d941d08404a19317dc3194217842e006a3abc7450ead2b8e1b2836f15c5) (ReplayFast.packedGroup 6 0x1d663a287588eb71d143ad450f8e96143a3e0c7470f811f0e3a387c28f7b1d1c3de47bf8e8e1efa088c0530221045e0298116822b014c08a4451885a1142089c05302250c8e1888322864f0c44193406b80a201aa227c42d089d245e1e690ca80b3013c02c48c38996495a45bc4b1128522c646188b09117230c445488591862212433c8c310cd227e4a9889e916b22dc45a4871916e21c242dc8b710b523564ae88d491f3245c47c48ef922e23ba439c91710e524764a0891c9237258c4a2490f92c62582484c963123522ae4b188aa91bb243c4ba48b3921e22ca006c94b0019234e4a588d29147256c45148db92b6242237bc9490ded23664a386f688eb236c23a48d791b211d246ac8d708e9229646e84749147235423a4343914a0d0a450c8a30685227e4508342907b227c1a1400d907a00328fdc42f23f547e61ee91f8a38f1d448e351498e9e45228b1c75122c546ae40c91aaa25b1d3c89651158ea2445231fc7510c7d116e218845a8fa71d3c3e94ae386e22b8a3edc74f0fb51f563a787d4888710bc22147d98e9e1f6204fc31b013d0cbe18a832e8c7b1d4431e50d78ea2435a320c7510c8118e63a88638a19b1cac86650d38ea2434a31dc7510c751166218845888ab10c422a4603886a180a224c42f0891111e21784468a371d4c28d42c789960b1a384c70924354a5640e91aea28f0a448a34c838e8a320a86dc42f21b54a4e01b84c512770abc038490d927624328edc04f026a02448ed8058a5230a248a0528f806203ec946c465008d4a2e113873f230149762ae925ca51307ec00d528784be09640c89285831a0d82941c3612503041412f8044a4f703ec6f2825f04b247fc93d81eaa4ff11dc240858ea4fb0acc1b0493d921e24f290cc4cb243149ee8ff840f05f20d84019806c9beb04ac27dc10703e9128e251842f09f637d2938c0fb24e149e620a9273805a49ca93bd2690db949d620782b9061949ce0178360a4e349b4061526f8c8a1a92936c00f008949ae8918670a4d3195c158826aa4cf1e442be50fd86861bdc87e889e858f00d41638070a4cb1cdc3d8526386f20e0c060526186f6030292fc19f06c149762ad8716a4b7158c92848a78686230c453525989a20b22928c83724a220e2435c95d10d5495e1628fdea4570a3c91552438cb2495a91fd23f1be2377c0998e2aa47f48fc09781471ef148fe7de813d1ea921264ae8848a47b10cc2454445885e1112832d05d0f164192732d23d027e053c732523d9ce604dc74350e3862e438a918ca6b14ee1fa45394903920624ec4654f8d9f1a392409f8de69f1b04ec0a88f8ca45b1e4433952259e9a13ac84751f185820d8286fc0c502e937960158044873f0c5c1f5839e9bb7376c0a2813102923792856c2c521bd376e8568151027e376a856cdf702763d62834c5630a5616f2234c46f08da11a43c89068a1570c5c1cf465b8cb61c5a851c10703e542760b280ff03d94266147907183f609ba492c953124941be0f881ed20db0e0c20f42c989620b22834d23d0ce5419e3b18834928b251437b4fdf8cae1ada74dc42f094e37d623384429b1b13946c1c1030189360600882289acb20bc5994879922e21e25d1c73b23f92b9e5d181bb15cd11c6162922c85930b248368471096641a46c090670f1641c46b285eb1b05362e2bd8d6791fe238a6b2c2c9096a12cc834906d08e23604833878b244a41c425b8ec920de35946b384af1b06066c921807300de17042b1923e925b24b44ae88e29b030b246c091311b0702247dd4d818592021c71448579296215a489c951122521a6434895b118923de4a988f68bc707ec11542c988e212bc25b84b50966178c8518e9b059202246fa42c9a1321e1c0cd807300de00d40198d810f2236346c590ab059242b26c0c19b1b02360c84d909d0593483416485eb0f9620d40f9838b06c13a6e84a8791214137d67ed87911fa9178e6fa91310bc519562ac91f08bc737d425584b3096a12dc2388787059a12bc0448fdb1d363f747eb92310f1a069c2f18fde8ca700ac02445e38ab2178c3e5858d0b7a1d4c270852109fa20d420e83450692194c24584350c7a0b1435d46538caa194c38b52438336484a84cc78d0f1e4262851cee70f223b826facdf5248612dc92c90a2a48712cc9215259895e066c91350a3810e36d26fac087011237d24a1c4b50966428a476c94311d9495e1008270a42717ac90952558ea218f4929c6fd0e161ec2928c72f0f61493e1478062a49b10d438b524b8cae49261479140a48f07ec1134f3f82b63cfc02e5245805601c2920c383083948e62e6857ca44700449145007a41a07ca79fc47b0245214607d80468fa307ec91c44cf916e2142238c46f08d212dc25a84b3200e1f440bc8f3f1dce3b8c7648673125624c44ad893b10d2240c2678087011236d474d81931d0a11c4095813f00ba12ac770447188e211b423481130afa0244770816b1ce13cfe3e88179096612d4920819b031e428c83492231f1224ac4ad88691e7e490e0438e429e7f12bc238846d2486045409f8137212a05ac79f5243871e0b1432b8271002201c2920c4b5095e02247ee9235805648ce162807091ff257447f522d8cae09c400c848a8fa312dc25a9007096612bc237846d08d21f449198ee91dce3b8c7758ec9246a1f2c3398ee11262)) (q (ReplayFast.packedGroup 6 0x16bc89653f7847609829fac25310ff21fc2054779819a06fc07747778eee1de424543dd87ba1efa9f9c4ab02d2163a9f8c65725214fbe390875aa7db1dcc8f153eb87c242aa9f4c1e708414c8e01b9322a7cf1da43df53e58e4a0dbc1dc91d0a7c7202c1f886ad22914f8638f80eb27bf46243ac53dd8e761dec855834707d2451c19653db87a6101a9ecc6a90fb14f5e1e88406a7ab03349e9c0a901d50e7e08d839ea3ab12cc26d91d50b4d4f463fb83710eb2464420353cf8eea1f5a91cc55124714f362ac84c709154f2e2e584daa7931dec1374063852a018a9e3c3f30fb54f162eb86c509b54eae2f693aaa787190c3c3868c8adb136c2b6866ca783056c9d940618b1201829dfc8a3125619ca9dec881112d4eee244868aa77305742af858ea76f01c40199126a76b13d427e864ea767064c0f652e5898e4b92899c159032644ca326c6910d161ddc32653b18992066c03753af88360c3a9d6c7cb0b814eae3d2858ca75313242df53918e7e4e4299ac65726694e9e12e8257042e4a6e04a8360914b4a6c45253a5895a01729d1c77b2155440e13c9102a6f7040c6f251038c8a4e749bd420fa206083a05ac01b016a08b22b1c28b0ac54e8693e939f834a01ba2b1c2af00be01c423e801104d515862b185610c314e762e288a4a737009c3068440a73309bc22e93978022011a9cac51908a94e4e0af805ca7230894196538fa44e0fbc92241a78992069c913538d88ca2576262803112b91456018843108ca14529c5c4ab02c601729c4c49709d64c5448192fca70f0dac3ac5385893210f29c1c09126cd4e063c083ed0fa94c560129314a59700ac23184c525954dfe26481a3244d0a6614c805e8c33186430e871691a70a2c02f446188c2110a436c8d310d94df62539118a6f7183487c5377805649f44ba9376a6f317842c653778202379287cc64521f14dd6015893aa6e7042c07c8360a6e31b6c346495d88aa257422b527d80de49f40385341a682016242dc85b120d4dbe085832ea6db07ec1488228a6d700ac90d51f1857a47c293ec3ef24f94da601590f2a5fb173c97e421d843a006a9b3c17d26cb155c08953638bda163292fc1a124bd4d86327848aa6bf137428684ef234223d29aed15d10fa094a864c16121914d6e01d8360a6b3025c27f810301854a760fd929c8c070804301535784d609bc11d83e905950a6e256829b00c54d560c28952a6a70e041305351855609aa9a7c0c10e82030a9a6c77b073d4d2e0cd84c9244d4d2626582c723fe489a9a3c4ff01914d162f781eca68717c42c95341a3ae10fa327c64f0c9b193438b533389524cca99fc0c101861d04196533d840218a299dc4a50c420a5c12d8449045e08a43a08011008a03ec082832ea6731b6c3d645838b061a3a99bd25d0e2e193c2455335858a09c2485c8d512154cce345868f0f4a1b922b3c567073a049a998c4a50c421112997c651051a09aa996c79f0e2d4cae2548687247b1e9c3cf925d247a1c5a959c18f25654ca609a92dea64f12b4992c29300bd4c5624b9314a64713140385233899648ca990c02b263f0abc98d806ca63b119c023531b8056075c0cc8195263325d40225317820e4b9a98ac4eb0879444e14b9112a6270dec197531185324472987c62108914c3641d88390eea1f6a985c3ed0f021f6a31dc5fb0c754c2623b84830d154c1e037803306c14c1632586d70d1521be42c80ae88eb21bc23a530380564c0612d9172a5ff0abc8a352758c9e193427b85010e2d444e36b825b061249d418782b521e2444a97ec5510af543c608290f0a5f711748d852f9855a0d8297bc4a508c600c497384450886012430c90d30a46116297ac3e921554bce1008716a5e3129430e868f0e721122977c41b0bd60c2c18782ad12ea03dc0cb92b4a59f140c96752ed8e721eb2975c2f904d54ba614a805aa57f009495f44e389c6027a973c4630062011a972c7cb0b7948d62659234a5c7024409c8112a5c31e0c1cf40dd81b2037400d52df8122044a96ec35504c14b6e24e878b0d9a19da331c6630afd4b660078046a5af0a2c93452d5918a154c45152d3888a110c968c73d0c494b3e2338442a59b00c400d52cb8886011c964c52308a90036135826d03ee0e3c006886d022d4b1e23b805ca58b041c02652c3908203ba960d27300894afe338912325454af6147805aa5770a2c02d52b9894e017295bc28b22394ad620d81f2a567056489952b1880e4abe45588baa55b14c40fa52ab88361b6418652a988ce0132458c8b112e54a9e0a6801d00b14a960ac90c8929315944a452a389d61102950c7cb106d4a7e07b8974a53b0a24114529b927a1a8a94cc03108c60122005d0ef0aa6044c00588a2a52f154c93cc091022d495e12d830ea437096c02252138836428a8efc40f24f1476e07d8044a37f04140fa517b8aae254a889d279008943a62659226a1a3120c13550cb898a00dc03a50c9812e030a4bac25904be0d824b1c4c5006e01ba4b0c03108624a224aec02b2225256e3a990d092a700748ed494b8e4245ea4a4c4c72425251e3a591be928b014c8ef49338e9224ca432c13510c91456260851492871d2486446358e9218d2319c7490c6510f6215843c888310ac220443b885610ea21fc42b087d0e5e18983968a1b1d2c28649418e9643a23aec7450eb9) (q (ReplayFast.packedGroup 6 0xddc066889e87830eec1e083af18312c9e5ee8bdf164e0e845954bdf97ba0e941d58bde835b0c5418d81ac97bb2ca45ee83b717cd50e667b83211a652fc68078e2297db2fc45fb84d717d92fc626a84d917e150de2cf935ea86b03448d3543381a606c233bc237223d19be87186ba88d719bc2358676a86349cc00d542f810e020465642bf857e0b0c1b0542d8c460a443145423a83e508aa15c60d1c7150a60408daca84f1d7c41d53dfa7be03baa12c8690225508e66f807b196d507e043941ea843021ca0d541f810232aaa0ec0811b65506e0408dbaa8331d4ca0bc74d0a91036e06d801aa82b0e7c9f581f2a82702046d45411a81e388c0408dbca81f021c03d8ec29fef0a1c1428ff6a01f403c81b82812001403e13d8277201d503613a8e10a80f036400d54019c1e183472d5367a6ce4e666dd80811c414d9e03d80871d814d1624a848f1c714c8627e925ca63f16744a052e392d22442035c029097a01aa965cecd258f020481952ad804a4b1a941c27f04f209f470252178e424e1a876c7510e9e1ac2874c645096a228a812c7cb242d40562a884b311a9165e01484508b23164423d85968cbf1dec1cf400d808e012411d9100800300047d4800d0cbd3c8e023804904764dca006cf23202a003402f501585163c8a7b4d10b0b013c8e00094071f5134f625588d296c31284876805891af06740cb89748f6705743d942bb8052113a005c2fb04d500060058e0f1a7a01ec75a8001085610b480a901d015b118c4ae40018016383c0438fff00f63ad4a00902d05764d2c81280012046154425a802b092a013c46b88c901590aee32290e9205500060058e0f010e3ffca00902d096a01ec75a934b204a125402780011e460aec81584a916c243a49418107268a05e40c78f690aae11d49945283885610b480a92cb203943a60158d3f1a7a190c14682af04da01b413583eb032a07fc9414b618016383c03d8eb5010e3ffc0158d3f1a7a4c7a15dc00b1c1e021c7ff9401205a12d403d8eb52696409424a80011e4600740278b61057619140ae8f69201a155c143895300b205e44238963114610b480e4907a52e02bc1d6857e916b1e442bf46a58aa64b8a0d2c65104dd002e00581a4815b00047918107008e117423392ac801744c481180011e462d8424e800b1d6a4d2c81285510b9602b423b84a7244e40540bc818f09d63da42bd93f525c502b60058eb52696409489890230b96154424e80011e462d8402e805f02b609cc7b4900d0f220a2c2be8fff120a23f436785c521de19cc971864502f243a48164067920615fa005d131204602047ff900d0f220a2c033805e80034c840b5902300023ea40b2800b274a02b481541a5a64e40aa000c00100fe3ad2000c001204a34fc69e802b0992069c03781a526ee197e0448ffe84c722d44834001a642000481584ad053244ac7ff80891f510006990816b204600047d480ad00174c84895816516c2098c9cc8f691d6a025c0c78f3e8003040c259932102d6408c2e584910aa22d8403f80891d6a3ffc01586a5008e057c22e8467201a3da480a879100a605f42be88fd1202442c877800b1192239c9b384db0002197c21f53f590e2241a990ce0f27ea34fc69e808700f602147ff8eb526423ea2a05c2af00d94fd669f8d3d010e01ec0428fff1d6a49ec7d440fd81fa10540fa52df887a240c2bd4b61a7ea3ea496f812b2816383c02e816b08ee408c5b08fff01023ad4913818f1ed204fc8064b6182d6408c09580fb1a7e34f4a0481eb201a04fc7b48b610322063498c540ba7ea3ea496f812b1a7e34f4043807b1ffe49ec75a540981f6103c20a933f24e6025498c53f5a7ea501e0428e0ea7eb4b7c0b590230292403296fc12b1e464b7c70793f51f52050c81184ab00b94fd679193f52046053c8065405831e489a9fad2df2262383a96fcf2302964032963c48f08794ab698a901496c300ac75a80971a7e34f40af807f1f5203ec06080c31e7e0644939837b06f24ab402646638cc611023ddc0470092034c4ba46a585760abc351d2c724890aee2498d3f1a7a383c15d8273280e0214a008fa9205a4d2c93d802b0c8a12d436090251e46007402c884f108e24f487786a300da05e40c78f690aae4b7a351c2cd053e0bdc17a82f30d4a1a8c5b08b1f0f761ee411a93b786da4fd215dd4051a7e34f4a0486bd0d821b2c816902f05760b1c26593b706155026157802b0cba01c403684cb28120a1c80654099a7e34f459980850dba3ea420d8199032a25d418354079c1e50160438ffea7334e6402d5403883617cc27d426380b6098c75a9399851602047ff42638956408c2a98479091a11dc913924500b6098c2be85cb0bb240940cd8fa884c705e4015855311fa43bc089808d04c6006a006c4ab20460a64815800d015b1e44806400d853240ac02d800d00ce3ea403f82af1d69019e02d812b0956408c253901508fa12340b2815b1e463da401284eb0aa602442bf88fd120243bc42b88c9252e02b498a838f01ca4e62006c12b094e405421584ab204611f42468477248a3ad4028807f1f5205940ad8f231ed2403401284eb0aa602443c8857f11fa43bc971806700190a662568298a80301ec75a93ff805648629fec32722ca03b29fdc23504a14fe68b582268d231c743ab46898d1211f4348512d8eea) (ReplayFast.packedGroup 6 0x157c09255478bda4c82a93c0532a4d516ea2d84c52a8d55260d581190035551e21b8fd901124722aa2c3e50839516e22e945a823b0fac08e81aaaa8737ec0448e20a643164c9908590aa8300ac904553f890211dc2ca85310b253c161f2830a90cb21947828141029a3d62782c8651e0a3c32a8bc1772a2e05ca9cfc49b004204f4a9f910da21a0162019c033273d54fe2a9813d0af954f63a88753006e116aa9dd3ff214e54e62329534a3af01648eb843caa6b041ca9a5537856e06640365535aa160132a99c45f212d379607d8de4aa634c548eb92a6aa5f1944146868a9fbb12d42588fdcaa5b16cc2dc854881eb025407a80e29feb3fd42e88fea9fdb172c2eb8feca8c73f8c0a68f1aa6ef542c99182b70566258c26284310056518c6f2920902024ddca86875108b5542e12f9323056e0acc4b184c508624ffc01592092a1a116c3a886272a153f6622f8fd8a66f12a499b552b89521a1c244858caa0311dca8055298966549e2ab88a2aa4b4dac0859523899200ac9d041158aae05f408a55218ca20abc136551f86360c5c09350b38ba61774859551d84ba0112a8dc02b10a14bd613792f504d5546600c8226aa2f025c094551588ee120c347551386c24c1c019809508fe006aa88c73f0659543e37d870b0c514c1e8ff9306aa1b1d4c06f8360a67b194413790712679542e015940712e9542639b8628aa0f040c9b5546381e63792107c027041d4ff61439462a57f0da49fe5171893a4afa5efc1bd22e123063fb88c087830f045ef53558aae4d52874c49321d14f861bb93e0a7ab0da49ea53c5896a4f1279ac36b1e69532e39194ca8f9f17ac3e754b98e3a1d6a7fbc27f1fed4fa61bc93e8a54700949514471899611c24a5c311129522c61f288b0a9530daca5c459787a652a225ec4bd0b2d526e1ec949aa8cb1c84a32539b89324e6a9f7c36b27dd4fb61ec93eca54f127c95349498326252294bc139252d49ae24c926b087d41c632890708c07196430155058e7647daa81c7310ec95406241868ca9ff477c0fa54fd8abe05742c954fb87c60b2aa7cc6510d1953de0ac819129b60f840f754f58e7e188aa79c2b1061551d642880fb02b24a7c8ef9474a54b03ec95251ada35a1ac2a78c191081e07c2869c5fb21a553be2f2858ea9db118c22253798ab24de28f7d1ef09b54e260a19388a53f53b4023929f009153b6017802d21e225d402654eb81f6486a8d8c02b236153a64a888aca9cf117c88454e5890201ba452c4bf1149538e059801aa9c315442be524d886649329c1c12d2705537e32b826ca9bb10b42a884b911454c3e2d987d6a267159489952e1894a4c3a08fc11f25c1083e107843e91630774a2246b987b21dcc1c988b10f7d1ace35c84830d653cd6a5c8f35242d51762e590e911fa5172a6dc0970241536631484a50c49535e28b85bea7e30ac49f84f559eaa06147df54d58ede1e5a3cac7230ede19943ca523f8e560c926edcddb247d534e2cf8338817b1d0405e936ea9a308dc34c8942a99f1c74a66c3750eb1532e1e1820b064553261bb943ca98f0dd43ae54c589fe0cbaa4bc3d9292d4f5e4a88758a2e303341b7917127ad530e29d80c0a983033c07554bf915222429c3c721270d52f638d8758a9771c9c19248c186e21c6c1d3876f080e23043ca54b98e420c8aa5bc379296b1cec19654b3817205b2a58c803242d52be12d8228a95b1dbc8f154ab87e21f62a54c7e5294f1da43e05387a3224e1aa52c8410ef1528e45c94a192d21efaa4fc36f12e645d42055159a2b203a246bc8d700894f4638d93d0a93b17940f7549b8ee61f02a4cc37b0e7e088c19854978ee6168c3e0549587ca1082a49c091015d21fe1b6887f049952461bf832ea91f0dfc39a832ca3031d0405f9180a3db0e1440a91eca91b063c0ad8f3f00ba003c23b806e8f9f1f3c0ce85c2a9170fe43c78806a913121c35d5487851e017aa33c37d065524f60448fce8d4300dc4749467127a11cc350501589224052a42c47d04dd520e25a85d70f1e4f146b3cd670af95206243801aa8ff0a0402c45638516158aa3ec103009951ee1dd8402a8f300c422b54778056097c12c91ff00d951d60c881eaa8e714c4026547181360634091546f86f60caaa36c25703f2089aa35c09501e60312a34c61f0c361c5aa33c4c511d2238449e88db0b52169c0bc850900ea116c14f862f0d4d4eee23d93baa8cb0dac19354638f2219145b05461896a123c98a91ef2789517e1b9824a914f0c4c1eb88a6a0e30a44838456380be11dc2b145cf8292173ca2ec551093a499aa2dc02b28b34914791d38f1e45515e15b82b321e247fc0f953d383f609a29d5d0f727c94d6e25493aa89e70da49e9433981a22502078c56f0e4a13ca074c0f1067203a201cc03926b52b96253844295c32b94570545592b21d6aa29c32118455146081854ea89f12ec227544d802a0312a25c24d2893460c3ad45e38bc60a72572c3fb15c940de26e84ee9f870f9ca224b5fa77a0c9a572c3f91f692b867e18401206d2b765af8add014e029460f4add95ba2b840558ae4a1fb17dc87e5447806e131422a544587061082a21c909129d5106133848aa87f3cd419342bb897a0aea5afcadd169a02a45af543d8e3e1d62a1dc5850e721ea260cc5b307e61f625f3ceb51db2183477d4bdd8e8a)))) (q (q (ReplayFast.packedGroup 6 0x15ea16fc5f3200d099e49684da8117069c16f826720aa48d424781b3086e01949a5810722625234370956718da46cc2138af50116215443080e9004a10fc46488e5209a4f2c828426784ce48d417886cf091e10ac9a59131291a46c42328c6d1ece3e249e588e311c2231c884902118263d8a7c4d09b2ad6406a7b3c8b7212a567c7c442f1a3621194852426784ce0bc208bc871022d3d9613e80530aa6561a7afc7530e9e1702133c6cf091e10ac9a59131291a48d463682671eca4f2c47188e123ce231c884902d0c8a304c9168f5e9ecb1b3c7b38f912ad63d927b3c4b1091e014c2ab90b72206408a133c6cf096242bcace959f0c8a099c7b34c6d98da0a3c0fd870300be11f497a559f8aa6014c367848f085656743228c13220624ac916900aab3b40a483c895da212183413c8791280d223e10f80c885e32574247802b020e44c4a468045049248d4ab286e1216a36747cb85cb0aa24f2c47188e911fe231c44793151e9a31b40b2902b20f61a8c02d813f04ea0a7c132857d16ae0e9c178495da69642ea16fc2df08be11747228ccd12b90b7e16f8e20ab37059c06155958f2204fc2be53cb89664f2a8a4c80f229154760c787b2a3df47bc98a5289817a0cbc39d8590a4b30414a8e42df85be4964aca8e5aa4b3069c0838e5b0d9e46c42329259199a4a24667802b008a097412b91ff00da0b040fd9512a513069c0838ccd199e00ac022825d04ae123c8ff922700da11fc94485c909b6238c4638e4b2b334c546ea559787c6107a944c1ed03e605d41f1836101364a2216fce5b05be565614e92831cb61b3c0158437084e50045fe92330dc1448ea86888d8e9a153216fc1a71cb646c423292592b2a38bc13e8ccf199a00ac083804504ba095c12485ef0d9e123c215912323fe4d240ae806d03e60a7c1fa82f1111a37a416f8e5cab2b4d2c7295593a96a0322891c02b0bde041c0f68045033206545e04675893210fc8918674ab23025400d44bb8c8a12ec451558f8c8a12ec46a558d905e108aac3c791277d56161f387d8aaff057c02d4f69a62a13ac0a18f69119555262ab85a8aa871d8c1c6521182f216a2609c0531825353613e87910c8a19ca6a5c28f242134d649389549a63246c4918932834f069ca2d874f0ea6352c24795431a62356c6898d4d096255246ae86c10c8a55fc69a9109004e1834464926b11ca09ccab184db00be354c2e4847708f616f2abfc7032b0934c6381957f0d9e55240448d310c8a099c6879585851e4af402f847708fa489c1cf9098aaff022469655778f6220caaa4c4cb0e9e1d4416286570d7548769b9804498db00ac14781fb00be487423b8479271e489c922801b01b231b20fcc35b06aa07e4aa44c6d98da5614abf804486532f04abb410182020ca2abcc1f90455304e2a990e8834f352c9c695432af2069c6098fb2aab3556426d556b8c8a099aa03c8cd0b8a11aa609c6cf034e501c0859587246a55ac015806d2a8a304aac4c60d041d304e21b84272b161b846095587a80e5624015810b01f20b04ac35407834e1b3c0158045280e48d4370956b2b1610dc213802b00da304c1c09544ab1718347d454078056011412e82572b120b04636828f03f6017c23b8479280e489aac4d24509064922609cc1305b6315aac3c2bd18d9561611d825d18d955fe1be87d0aaf70ee479a556d8c1a55a2636c361051e55fa5d6c09b003524be8c1875884cf009c306827924d5069e04481a71ffe2eb4497956704ce132c9c7492f82063ffc24784372b0a109c8d9892f2ada238c4639109087e009478f492f820603e4255805d00be058c139957b125e120426587870dc25604636558582063ffc247955b2ada238c4638f2d262a4132ac0c53f0a721632497c48f08d624bc2e288c911d210fcab180251e553ffe25884b320892eb60448bad246a559a5d6c089034e123c21b9581084e46cc5d6956d11c6231c8848ffe975b00ac0228bad2b0748d437051b38c1a3ffa5d6caf503a2073c0dd8c8718ae2eb42f6838123655606247955b2ada238c47f9051209a173c81a556d89b6558c163c5d92095099eab38d55058d069e0d3810b099249140198d5523e1069e0d384c9248a0b14ab341a789924914015804504ce069c7ff904d0bb255b20d3cd55034d099e2649245095615642f0805f058a099c370848b132a0744559557fa416017aabec21f28dd0b1e1639372aaf74e3c0d5922690df232c190809110dd55e6abc8fee834f13240d38033178155e60449054aaef01149b9831506321c04389862304552f0612e825706c10b7e322952685a30b7c1688bc0aaeb034c1b0432986520302ab9c01b012a47c2ab8c1fb023b01c423f84830992006c138806d01b20472ab7c025087d55b688488c911ca123c26d84b5058a415aab5cfa9004e183413c926b0c8a0b147f855698c8a49aaab3c6c120ad559636490c4aac712cc2e984daaaaf16e441a553d84ba555a9c6c4312a824e32a2dc4c52a79352e6a587530ea21174015845908be347c0448d4ca45b09f49164d4ba8b6117cab18d4b01123472ab1c02b086248229dfc6450d864efaab0c7b51185557e00480aea20710ac881555d91fa173aaadc4ab290d556687488e0aaaf0ca411355558b8a19d2aa9c0530aae11d49c15551a3c6553e455883caa9b025c0af80c2aa97) (q (ReplayFast.packedGroup 6 0xc547ff4d45856248a269fc2b11fbd327e24192908edb25a43e04105886e04143b6845d193e4c8c01588512a6e01b40ca8d39020e4b144ba87530df21c1c3a6854b0a9a17bc2834d3988be361a3b6c10500564c04082802b193e01b40ca9245090654dc32e876d083634e4186841b25aa25d43a684fb0be24eca69ccda7020a00ac64f806d032a4914241953709364b546178249060234fc13581f72b1130be01591728edb369c082802b193e01b40c7817927fe4d2c3b68021093630bc6a28d39087e36948618f9b118a51dc2ab90ef1bca4ca47a94da7820a00ac64f806d032a4914241953727fe1974139828525aa34fc817830708361b7269fcd3f12e935166a28f631b4d4ece37c87030e9e55da96ac317063209c269ccc2f2691327e15781048edb1f74082865d086e1b2c64f845d08be00ac9a593ff2a724da4a9d95370dba427c213876d25a9327e36587dd020a1974010849b086e34e4015934b27fe041ca9c95370dba4dac45b87d9084e236421f8c9f119a23242e288e508d61f8c26d4d398fba041432e8285050e4ffc08386dd26d640bc12c825f00564dd4157847f00da482469c91fea70b08d48e2c375289540be13982af061119d63068674a01b174426d4c2f8c1a40ba5f6c893238904165f693f1020919c68b5822a8cc713ac617421585fe07d2082c07b0cba10dc213821508be403422e810517ce19c47728eff0062145408388511dee013473a85d10cc63bbc2f78bf5990e0c045fa40b191962164058528f80f63bf25f6c21508be0414806802100f63b949478beca5ab1ee43ec8c9ea4ef1cfc9b7500d850e0a1410a845f201a41ac018930089bf442c2bf446f8062116210ac4df042a11bc082802127e201ec5f6ceff1cea3bf45f68ecea4db4b5498a493581ca02c210ac07b04291afe0fd8289295d085626f846f020a3bfc767821527e23bf210ac0210c8a1afc92182151dde24d474544df80f6137a935d1df243546ce12d81fb2a7a0ab496051a582ce46ca881c14b20e940768d28f4488df01ec2374bfd8e9e1aca46cc60d000111be010849b0cba10dc5f3843f1192239446784cf119a1714082867117fa552c46c805908de41f4736812b0b92174409a8ecd1d02041c9d94bfd820a19c4010849b0cba10dc5f3843f1192239446784cf119a1714213954b00b211bc09585c9203a2ff407d81f5082a0bfc936933e97fb49dc5fe501d8042126c32e843717ce10fcaa588cf099e01640958011002a03ec022825f267d19c63658efe88df19c423784da9beb03fc0b384ff2b2646ca5f6c6bf0c8a2fb2677c16724e133ae306940722112fb63c6814b16c124d604b910291b3008424d88cf099e016446685c5029639a473d860d0f1a1b2c23542158f1a04ec5b04105820a0854142845d020e013412d8000842b01ec10a476d8c1a182e22f901c842b041420d865d086e182c5f382150db2008424d8efd275a24d42f98107099e07d40958058842b197421b81050c162f9c10a845d0be6041c02682f317d9085620d830d0492182c20d802109363ad422f8ee50be6041c94781f51cea04ac02c884f10f608541908ece8c171174303c25b258913ee3a6874f1071041603d81052a96008424d865d020a10dc5f3843f1192239446784cf2a261af420d926b00b211bc09584db0b9213ea082c07b020a137e1438ece820b544c36c86bd00423bf408292431d9d041620d8eef0be237d420d8eef0be200849a486070c16181425a864519e233bc6758ced0fba06cc24d804f085601645b088471096212487488c911c61db49c284db09be236408289151d1654a42ef551380f6544ca93954b850a3ad2a93d5130042126c32e843717ce10fc46784cf00b2106c767815102963bbc73a85f12285544e20d94f18512495a082c25b228605740fa94f1020a43c49449578a84b39d4a988eeea7fb19143608672a75b19143608670a48705449fe46638042053427591710cc64a9a8dac4fd2369198e239884d2216212c46484990cc5475e010858d0b26139409591d68cb709c4921865aa6931b04ab452e3805649649a4526f8be620da907c15d2a9522d62758551116946ce2f784ff0b2107be07f85ef02ce16440f794b70191440e07f84ff2b35408e0a6878b16c107f621a81fd0035406e18a80c49147179c9d645558c92155445148a58a36151204dc55f0251022e80d809b08ba022c24d842b005648d488184c50a2a115c3179023244e4c8c0c7829f20aa4144ab390571ee619144525103a036026c22f9046a1371cdc315502d8f824b8c2ef4fff86f20d8204dd023013611948d8409ba05a406c045809b246a3ffa84ac6f90e0e1d34283854a9fff10dc21391b30dc2559c7fb8055126f0a745fe409ba05a406c811808b1aaa355c083802b24b248d4ab3804504ae4d2c7ff849b009e10ac8ff922700da11fc14f904720ae414432281fb058247c400d9513011a026c7968f730aae54a409a958f11be238449b887109b649bc2d18112a05b406c82a50238116406c0428fb2a04302147da501b810e022a452c0530aae2292803c4bf2a4d3e46a12843c9ecf059406041a7805601b2045c1a71ece022a178c2f127ea1a927c4d20f08d53d9e22e91b09ec71b04ab64c6d8df64bd257ad31512060bc2496c17912c521560bc95610b510bc62a984eb0272) (ReplayFast.packedGroup 6 0x541c241802b00da0a349979521002a080489183eb1f524e8ca8a522fa6ee22cc70651b388fe482412d825f05e60bec859420f841e4dd28aac8c90881083e107829911661314706c45f1c89382e2ec85cb1bf1083e9ba820f053222cc2648e531baa392c9c48dfa97b337b46e38e0b27123832107d2ff053222cc21b8e0f268a0abc9ff932f0c4e2f64015806d051a54841f581f726ea132414c88b3041e046c0cf953f22aa1e9418388b10089083e1f581ab01a60114124820f0c0a54543cf90aaa2ab333466789749fe312d42598e569cb3136c7f895630bba39627f8ce01201a37e27bcce531baa4e0c6fd4d27a8ce01324a9c1351ef122ce6938953005637948d988b31cfa4dd4157847f24123674a3b4953a36600ac6939537116639f4083895304e60abc815806d063206546ce931892a7254c69391b3269622cc73e849b00560abc0368179031e213a4a9cd27020e00aca9b895304e640ac9ba82af002a07fc241806d2a3a0114136819504be3fc24a9cd270bde041ca9c91b3005654dc9a588b309364dd415784770902120c03691d725aa06544a981f50b1630bc015806d020e54dc12f825928ee5434a0b495389064b5423b85ef082a106c0ec915512a613f427a87030ef62f940ff865aa367349c083802b2a6e0abc328828d00da4b541368195031e42ac3819318a2ab17bc20a81d922ae163c2a4855b0a35444e08385f3256943463dc86c50ba23c362f78c949e133c2409d81511e1942ce23f93092a021cdc31487050bfe56441b048378bda1e9441b4fd9a88a01127d4c26d02364cfa693c2af26ea120c6939291010a3ea41408fc09a4f4dd424182af252200ac03684771a4e22cc21b90b304be0964021811d040243448918e7d22263f62891c6290e7e1cf4a265113851a54841f582af25aa1a3c3bd80851a52497c85550d18992126c861c08517df05e478d8fe922f62fba859c2af26ea120c96a802b00da22cc73e8fd9051a548499783eb03fe01149b99095810a34a2815d375055e4342693d1b11a4d3fc65f290aa9a4f0abc7f88d27005601c4241936925aa3ad40428d0f0502345a693d32327fe194c31f8ff111662f625f7cd291a4e497c7ad4bd9805601c4264848327fe0a34a9092d51d6a2f645f7930b17e61a7c6cf4ff1916639f47ecc0851fdd3ad6015806d051a54841f587ba91670abc4599323010a3f62595cb2b03aa2cba69cc5d921652f96381915492a7120423b927f245e164a459c02b2a6e117421b95351a72041c962825f04b222cc2f7895300da448ca3b495385f207cc891945691674b1412c825f020e00ac4289537116524d609481749167502c8ff950d2129213e85d8f4d1f2e42d42a8895289f313e404c80c28cf3096c0fd928b0d7d195612d8d81045e486c18e8934812b02540d845bb80f640ac2dd8cf119da50948d980851d4219e420d8ecf0caa0a0488980008cf340ac2dd942504e619e492b8eb505023b3a33cd02b0b7646cc36b86db00f6195673a8eef1dfa518477f45bb80f650246788ced205639d48d984a909360084767814b0b76041c86182730502000412d8ff08b7740ac73a8021093646cc767814b09521af436b86db1dfa3bfc25a85ef0b76181433d867d087e232c46788c910b2133c4728059201a0a0477b80010ab219540fd825b0b1a057411384e51d160c74a4945bb893640ac73a91b30dae3bf436d8eff0bde041c25a86bd00423b3c0a58cf119da12a4a038059109e212c42488b31192238c21e84db201a139477b85590b1a1e1c3d3879f0cf219fc926848b0b76096c6c0921a8b773b3c73a8eb506660c841e483f50fe207cc2dd8be4a80f0a0435f8000a7930214751502b80f640aa9ddc03108ca012c3b2854ea3b34f2497a51438eea444639787aca187501c02c502ba05646cc8888eef093600840428ea11d9e054402c884b10922324471843f087a181427290c3051a03ec9528e8b2286097c12d8cf119da4eec34493090f0e52d49cf946b0bae172c4ba8eff0f9e3bda8a1ccf119da0a347f850c3a1861b6c2eb8efea22340aca048ecf19e233b424d802101f6059c93581eb2222450c0bc825b04be179499f8ef7011a025c745813b0aae01648ec8112a813021475054079096232421f86052a5d4ece32892f4a6b315640b394eea473126c010910d82a2443491c530190ce03aa91cc78f247133966728ce70e2d46ce03d91b2a4d703ec9359408a36739f477d502b80f609cc980825b1b4e40ac678914703f60aac156953d06c203cc8d95301a6020a04000502ba6020a0473e84371ea640aa9a4c78f0b014ca60ac80c0a60301ec767511181f60114a7f80fb28e649c2861c6bd0dae136c25a8efc9fe301148ef830e9ea70a2412d8da70d7e07ec113953d0e7e188c38284350e1617f497a826b012e0ab4a184e7d810a39f49ff90c3020a00847f893490c0a1afcac54e7d810a430c7a990c3020a126c010958b087e233c03d8fff099e016409581510276052c74e8e7d26b2399a861c285050e02140828f9f03f63ffc01582af023940be03d8ea49ea7041424d802127e21afc302843f119a021403d85c51ea53ffe0428ffea0370f9c35b4fff80f63a5a7efc2b3056e4dca15cd48f01890ad615a82b89f370c6c80d4f53a75a3a926d3c3150632089a6d2c65722210ae615c83609b0f))) (q (ReplayFast.packedGroup 6 0xc5c18a82ef148e0e8452e4ce58d0a18aa66dc351069e0c6418b826904de195c1654cb78ca232da109ccab0112084a65bc319062e32da60ec3b9074e307265bc29304dd084e1098cab0056020466c4cab996e336c655807b00fe32bc67292b71a31339666d8cab00fe345466d8cab00fe32dc03d8caf1c1e343414c8d2b19be3474a7388cd0b8a1834249831905064eb496b8d2e99b700cc65b4cab996e1c4c387870106321c5418b8cd9010a32ac14c8e0f19be33cc66d8ce5256e338c22f8f8704e6521402f4f8786323c1496b8cf49ec7117c2dd4eb5862e0c6c04d4e0f852a34420cfc023033d351618c83171a89369e18c8317051a0692688c25b1b4d337e18c831b08624b3265bcd1119be02147078cb69cb300ac1094e138e4e5352707c02b04263524993808a99bf337c03f8d109c1704bc7c34d058e7e1c5a669d3bd0645327e893930c97df117c73e44758ef61eb208ac55708ea04525ecc491202a238c9e540b1816210f25ccc37d25112cae8aa884a916713249d048658aca068c9d4484f8bda1e94254952b276a1a1a3ddc49127891a464a88690895f046c0b9416f86ea0932019c03326d6041c019802b055e55c2019c03302de0ca623391b082df00cc194816f095e333a194c16f0e0a1be419444afa12a05ba194c2990567129c31281fd88ce1112019c16f006635da0b7c03300564ffc0b781fd042635f20fec1fd00560acca9b81a0856707f401582af023a080423382b283fb4ffc019816f03fa158c71e41fda7fe00cc0b7808503fa3f420b7c16f0056482423f9374842710bc904416f8ac605ba107c4930922421a0b7c16f0426083a15bc28d2a410ace9ba8477055e11142218eb525a1084e015953701f621446f2927b12ea51dc98d82f901ea14940f9420f82de00ac107846723a5084600f947e82df05bc0fec02b055e51dc8b941a188ce4a7a0b7c56302de09cc019802b055e01c40368483065207f20b7c211041e05bc1098e5b08ce3ad20b7c20f0422084c015806d02f201c42648483090211dc24a8467094611143dd804708860d541a381a107d60fcc1f284f70a6a2fbc427886502de186459586850f09084e01582b3056e119c1094211841e0844139802b26ea0abc241806d065309b41f584670f7508469ff820f0422542c12f9523116e0964322802b09261b041948dd51bf639142168d0524be01b417982f905f62e640e08bea8653124c12f952304b200ac15790c300d9084e9b98046842300ac2338048841f00cc0fece39010a3f320fcca010412283a0cfc321042500ce01995070ac64ffc4598e5d1f5222cc72c8e0f1ec612d4019922f091e1b0488488c911ca136c466887b1e0a09cc462860d004e19149bd825904be0924459842b0056333c7059375055e0474241806d03ee0c64136925f04220fac6f4831d06c2401ca3584ff1c9100ce107936b00664ba488c847703f2075c9134033806607f40cf93ff11663972107c03303fa067c45993ff0ac6384a0fec45d26d2194ca85860a833f158c0cf93030066334a0cfc563033d07e6015911926d24dac23b847b241607e488c8477248a0acc9b5922701a64e3c015920b052a096c974820f086e06ac08c81fd02160ca437c832f0c4608ba0fcd5250a7e487a0cfc19f056e0acc01988b3005612bc0228ccd199e4dca0cfc033116600ac0388483033e4a446e3419f8056083c2478c9f00e211fc90484c900da00cc4598fdf0342067c0fc825b196a25d20fcc48303f24a445ec41f98092011429c853f08fe10dc93f92091c1e333c0fc83289fbf12d4322842b1a0b394c6fd95531bd1334e4598e0e993f083c01988b31c223344669936b1fbe00ac64f80708067158c0194d039a0a340c1b050a788be429a815c45f214900ce9ff88b31cba123c0198fa9820e00ac157806d032a4dd424192d52a6e22cc66793189cb3083c4598e5a806722cc72c825f205613240198fa8a05712d44598e592a16383412c825f041e10ac0158e5b0d8219148848f05118a23249ba82af04e62394241806d04da136c96a8179071e333c92f8de9200e374c8779007012204440e68df89cb3396445992931c19396672c8f6389924dd272cc20f116600ac9ff8ff11cb61b048848f0511924dd415782730506239423b848106120c1c26d8e59104a382c02480452b0238aa782c0271ec5083e1078f0511660a64157865125aa333ca3b4f798e0a18a2782c02b22e6083a403c2af265d1a2e21a8479090e1a34a84868a841f4dd414c88b3100e4dec10784af84b6383a107c437100e4dec12c825f005611fc9048299245e1324257820f04e622cc9ff82031e0a1af436d82fb00da448c0bc8e5911c2236c6fd8ccf1cba394c72f85d324be1ee4aa48de89e0b4dec12c825f005611fc90490b3056e3c140364807900e0a648914807a056201c12c825f11660a642628e0d099212bc01586bd0db60bec72c806d11c621ac6668ccf1ef2497c6f4502b900e096c1078273086e4c24a8087370c5217fc8154807855e22cc14c84c509924ffc107827306121af436d9123060e0fd440392ff1c1d448e21b9344900f383401384af1cb2238c47488c711ba10fc6fd8e5d1ca6397c30285d30f7254543c388069f5300ac6668ccf24f9083e9ba820f086e00ac9bd82591f520adc8d94fa9886e083c9bd825f0206) (q (ReplayFast.packedGroup 6 0x35a636090b69a4305bc5b8d1830ead2c1e1f0810706fa10740fd828902064fda0a3c1471962331c0a48cbc828f051c6b481451a41051e0a381511a2d2c165828b0716e216945bd4b078b46167c5b94b05960e2c142ce8b10a8271dec9f54dc9a8263722a05ce1d010236daa04d409010e5072a04ce1900f63ae2a03c6cf0d82410a9ffc03500d9128624e84a11c694ff629684570a354fde1be832f0e7e52ba9d0c23d27414f7645485b0907f124caac483d907e20f2954c107255149862a885cb27b93efe1c482608cc3013496c92611f7d15e62a885cb092e13ac98a88c511962324a6e910b11ca15e4330926ca51b041c018928ca7bb053424a801d08be13ac96f535989fe4d629e5c49b087d4f166f8807f1b614ef6830906b17de38ba9dac2b129bd4eb63bd93dd0f554ea610f92fea74308e400d539d8e3a1d6284cc28f213211f402f477d8efa1f4a9c7c50328a14d0601081512681221e11d82ca854b221c1525389820e4b1412f8259271206740cb950d111a25d29c4c1071ebe07cc8ef8046a70716243d753778ca209b23c1c78325e944ee30690848e231bec89d45698e221c2c2b45375ab163fba91dc377298119d624c91090cea232c239923a8ceb009c33a4ae78df61c2c3154adf95ce07040e78adea6d7034c2d981aa8977127425d4f559eaa3a5a9b4c93f12dd4d8610480008ac310bc2b09360a68f091431e44bb8aa212ecaae5343a2d6153a99ac3e5083d4ca627e937890df04fc013931509d621ba981c23305ae094a97fc37b296946ce11d91b2881b0dfca624409843e523a19ac40d066a1022965c81124f54a0e45e886101d202841975209a70e1012650cc5f1942482462e4e17a0f64a0c7fb8e16a1a700c423192e70092148c869846ea593236483042f1892e0bc27bdc5f31ef5317e3da8c5e9657126c595509589524252709c3ad1c251a2e217868aa58f124c9d652a389264ff257ac49715e907be27f81eea5431b3cab2526f8d9e559a936c491279548ae0ec95449fdb17647f648c1879a23025a5c72d169516c61ec85b0841f123c10740ad9cb202b207ac02d01e946fe24b92a2a0ef1244a2e46a1897e1a82839c5290b8d417e015818f29ca4aca819c46523a5409609592baa017167c2464fbf809a4b6499f821f01813dee20c91be897710b425d4ecd898e4092716c41b24dd12362468e2d1ef640cc019807b1d993dee24680871c593cdea76844708ee4b22246c48d264e41da246c48d1d9a00cc819865d1a32417c04492fe891b4b1c1458051201612d403f911d00be016c7df905f091a12ac256812b02b60594215907320ee3dec79b8c1309d619142a9926d11fa13542bd5079a24a3462805d00b20f248ac9f892caa01741e4805930320ee4a8482f8d191d9a020403f90331f7e44c4839932927362314877828b25760ac4a6f815b02ca0e3c7bd92971e6d4ca6898907309d63cdc98dc16525754a8625392351d9a02049505303853240cc91a80811d994bfe1948fbea5ab059497452d182ca016a08fc4cb023d43e6322939d21f14b36200907c8907120c34352b5871e41c208fd2330cae0b140088013091601cc08f9228a543234c81952938f161e4483e5291a11e40fc36690929cdf01e4737528b82a20842944c19302e949fe33c9256a4f71ab41f887d4a4bf50ac703500f801e01227fbcff7201d48be1f183ef03e5482e9048ca1194f48246534c5f98be3284904920a98bf1f9c3f787e118bd48b61f782ca994f1fec653520990021fac904520b8fce1f7c62d52098fee32928d9c3ef2a19455617c83812b2d449e21c9092965700845958058a247065428d510785f64fda861c4ad19b142ce2af81610b1d42563d29342a02b49749ad4659888a110c39e86589ecf131c35d86b50f961b9a6d3d50f0d0d368e018845721a601226cac6510cb3196431246c38c8a1274361922c9ad7064c3d946018bd64a82120c2410c0218f26a0c1fb2ae534c601985ba99e70334453945498ab0c940aa887311312d3e3fb957a969b0c8c9de825096970da40548326964f1d242fb8d3087832c9c1e08b4f16960e8c5a64b4f876a0ea45a744e389c6315462887ef193131563f6880518c1138e40087ff0fce315206ac0d301aa01ba08cce2b1b9604e46ef40b781b2046405b84e2828701c41f7806e82830504a318dfa8283050c72581411e89050e0a181471ba916c63b983928b5b16c42d6848a98370a24688435380f633b21a8c351183601ec6a0835319e535060198c1b010e3552681c31720e1334623f8070986300dc2628456983f059c07f934698370d4466643539b4e508a1a8ccd11ece084c80a808122623f7c387870106a20d3c1a2871506a60c5c18a8507196e340c6ac8d951c1e13ac6a08d6b0f620c846188c1b0f1e0e9c6d1841b183d405665b8cd11ece33cc2b1808a9fbf05946974f87894e44aa668ce591f0e33cc040807b1ab24adc6684f879b4e3e1a7d4c315063603ec9944f879cb232dca114f679af23d9c6a48087196e32fa7b3c299006632fc671c07b19c534be18a831b220d32be2b28317063632ba695c31506363d9a68ec4ad22553466019808a9a2b129c66cc15b00b932be0c9812899570c6418b9334834b0c6418b81a48427084c6558089010e32ba109ccab059a084c04480811a32336465b808a9a1b) (ReplayFast.packedGroup 6 0x108c3ee882d04321a4459e8aff16922d145a1872912be2c54a66894d12d2529c2d28529167d1a461be80bd07964e4410c869117062da45be8b7f23f22e745c9469186fa0f2c9c882190e461a445c28b5716162e2457e86a3163d2bf63b783130e8a08cc1ba94cd129a22a44b4915d294e060c1cb469186fa0f2c9c8821915fa1a445ae4afd8e460f2c1898691171a2c443a2895f164608cc1ba94cd129a4574068852916e5257e1be86a3843e0982348c6650d3647e44b7893f05ba1b4a10ccb5b171e2d1c5c08b8717161dcc34d87bf0d2225b201ec133007e1514090946307ca54dca399529160e2cc43028219173e00f435181e91eae108c34487dd12be2cdc5c3866715f9257e4af866b15fb4f4c5f8495f96722ccc34d91f90cca4da436946a3817a539439485910d46257c2b78b1315fa2ce459485a30f2a2ecc59a4b138cd64ddc827495f96b62e3c587879517662e2a01ecb072a6e0484099803f0a8a54a4a398b3104322e7c169803c8f2b1fa4783403d966202f45838121026600fc2a2952928e654dc10c94e50e522e7ca3183e507962bf401e8ba90f2a2cbc7ab82dd16651e5659b8b390fbe168c5cd4219817a2ecc10c8b37165a2ce45948b350ede1f7c83e93dd12be43ac3ca8ba684334ddc9e98e16807b523c1be8735065e268459282d71626086401e94e2966304cc01f8545024254dca948b0717622cc25d9d3d3291d2cc681a837d17662d0c1698b3097674f4ca884bb1826600fc2a28121160e50c41be873f175f040c1974ba996b22e2c1d88b34974f35945974b9f96762d1c1d88b24973b1c7c3928b8a97372cdc59c8b35294e2e4e4b387568a8b078ca59403f8266027ca9480bd0a8a12ac5c981e32a0a47dc05c84230dfe1cd4a3385ed26f24d8c242803f0036086c02f48a5859e541a01fc031007e22925c9c545095605ac5c94b9986ea50f22a2d5290a8a041c2114b978fea1f8c5c64b0f96f22c3c2d18b8e96a7022c5b846a396a652045bc454582660c54a318359241a1514a9b95290d462dc25c9d24f28cd151605c81708267518c1f283cb2a6e51cca948b07017a04cc23e8489024a04a40f195050172108ca33936328ba2e4c807853f0a8904cea3183e52a6e2c1c099847b2a7604a25b8cb71172b02040448ea08acb40d40448b988267518c1f283cb2a6e51cca948b070aca04ca5c9c21f00bd2e4673a84eb1ddd159605c9467040647dc39f80bd23f61cd437e81e308461514294882f0a7e17b4a2e805f043e012432980310c7a2dc42b28b9105ae0bb460a8c0b181a531460b4b9197222efc5e38bc317762ef45e280d10d9e113486e4b9185ba01a45ea8bcb179e10e476c45658aca2e4c16e8b9096e33ecc03f8ec08acb0b5c1768b9a8a8b02e4a3382030fba47dc39f87350dfa1c6437f9505017a20c490a945d224a017c10f8545007e1194296806d0dc218f42e086930aca2dc45ca8ba917722e5c5d38bb517622e7c26e83130ede2c9a5b8cc991822326c5e98c8f046e0b5c5b84b9583863a742e5895b9f62020474f456592b625b447b8951124a15943ab8b95173a31fc19c8c76972b2e544998bb2973b070c2d18fe892b74f9c3df87c30ee62e74622859f188115962b2896d27ce1efc3b98c468acb254447b8757190231e464494d3175d15162a2900f009204a4018856512b548562af858c9eaf07a4ac64f078eae259ca4d4133aa6e2c1ca3183e529b64854a334121a8c60f94583812b024207a409994db024a11ec2af805d028104cea94812103d2108c2f6812103d204ca090c10302413a767d780811d392e6681a80811d2d0486a94812b28c60f94a9b8b0717323c1c0958f5702420494244953b802a09c2783c05d08ee11ec03981251ccb3c1ca9d8e6501023b2a732c0811cc954ee81a8f29026e3dba783d53b010240d40a7813f1e0d54ee7328e6d02723a026eed03502a204fc6ee4f8d9f1a1232a9cd07d0ba21232a31c37d2a52518aa9bd52906fa0f8ca31c41d28c6361a059c1dd07ca06aa04fc37d0166027aa40c3b1165d2dee3ef8b7a83ff0aac0ff948104e154d68498d311cbd54a60819528aa572494319552986fa0cbc39f86bf28cd549e03f8fccaa4b01fca895523806636eca90cd311db1544e750807b1bf5542e6f48e2f027e392a7abc12b17320462784c14502763d5a4a9cdbf00fe37fa44dc479090a163a08cc89b02323c240a689528233226c08c550784664712a24c23302de0dd49e2c71f28913e3e09d81511f1d3ffe7ff93c4a9ff4ef483d54ef9e7238bc0a69074a9cb2cb45a883b116d90ce62d28338a9bf500471c54d58e9a1d3c41854c586ea03442d291a6a95f52bc832907aa95f1e3c3c69086826752bc7e08f7d026641d2a57d4af1eb604fc7f154af829204c47c74dc3a5c2370c22154938f0a1c5aa3fc42f28ef19ec31154738e9e0f9c6c354638df203fc197545d817205daa2bc07b010a3a62a2acdf300fe36caa28cdfd289b01fc6de4dc38dba11dc23e86ba813705dc04d816c9137513444d8dc3027e374244dc137113551360a58f08813f0cbc37f809ea8972d4c5ac87e916b950c65c08b5507622cc2a15c487284b0064138411d8aee15cc548403583fe00d408e4b07960e50760819466a82f36ec9fbc07f1bf5460e3c893bc96e305bc38d8b70a12f392c84b8f632109))))) (q (q (q (ReplayFast.packedGroup 6 0x2040458ea297074a5c43491be8c6f4c4c1164457828606aa01dc03b0c6e115a5c0c4911b16136a5bfc79119d52df6018903296f700c423290f28adb12d4360856d21d12de6045845296ef0c441e890f716bd0a9e3f182a696eb462490b45738ae60f14055871496e720249e74b6f8e3e0ce4479875896db0dc438f81bd27aa45948e84b6b870a46da5b4c71f09ba246a5b3c3ef2ae92d7e39383b906452d7626e80a909e12d6e5a5916509e52d660e983d30fe203ac3e0896910b92d1e397868524a6188a379c6e90de613ba5a2c0cf01dd2d0e2d283df0672529c4b8c8f912e1038639a949081b7038406d4b3f85fe108a59dc91d112d06fe06681bf09e503b606780ec9673033c26e80a90a1e459c07647978e5608245af82508e2b1c941928899108623bc4b284ef0de61e5a331c77d23461a32312c79125450186328829300c21a32300c41b0c010c663128319062e198c1458b3a8cc718943318351199a041410946638e2a0d4c31281a50e1e1c0418a821306a21b0432e8663197e383c7ef91311ac234ec67c8d710f221ec4437c32118711c5638a83530c4a35146be471586a218946a287150c4a084c60d8caf020a350c6848cd519be3f7c8988d8f1a0e35b46cb845f10dd1c56312803306a6084c38a8d7d19ea366c1a88051020a335466f8fdf2262363c6838d970af3117c2bc47159a8a1892331c6250066338c1a9c625056700cc1a9866306a21974389870105663332331cb41042518963318d33062e426431246638c4a080c3898701196e35646a38b391a9218ac30682131a92080c3808715062a44c47ef8d4f19ee141ca1c8662967332dc10187130e020aca312c3510cba189259bcc5f2416318a312cb37284509a60f0806e834b09a413981a50c4a09a41398b430dc11896134862504e60c6418b8b3a8c4b18941a88b3904d12ceea4288d296732ce414282871a6d2ce665982831975189613482731a2109a65a3803304d1066e26485e5033648da134c26906a63332134cb4704d21af4707821322620d44322865d0e261c043128b3b1fbe00046c98d751a022d148b84269968e0c6418b826916720d4432e8213168e0b3435e8b3f1836350c1a98cd52262337c6cb8d8f1ada1e445ac8d7d08be33aa5acd2a9042509a617d830104d12d5e11a8b4c96ab22144ac94cc96a319fc3ef8a749693021c65d4b4796720d4432e86e0968b18346ba4b439956336a5a0c25b25512cfe0198b369667507c0438b3296732ce459ec65d06a12ce659c8081195633b259ccd4516712cee23390da96731b9c36c8d54966f346472c8d48966b1e346754b339a32396465f4b318b720fcc06f87d70e1a146a597c3db019a45722b0c61d0ac12cb6a74875a961300bc02446ff96121bfa594cfe1010a3922592cfb10b963eba591c07f1b5d2c86219842f08f2164c2834b1f963e371403d8e66963f021403f8da884db36541364b1d8f0a493258dc30525ba109258cc42f08f21a343154b178a7e012258acdc1010a3a9a589c3e305fa1092588c62929b2110a587cfd51c163902586c3e70fad2c2e6f08e3502723732584c085160f021c689479583ba01ba37ac25b0f2918564aa894f123a468430a86f509d92c1610380009607022ca084b019f6602147104aff8116410203bcd0f196a01dc66e4afd8b76515a57dcedd00ee3f424afc07f1b59244e7068e388f2b360402446ff9962022465c46919bee01fc6db45919ba2021c794454588f2121c3474453810a021c03d8e9488931294224439583d220bc21242a78ed2168c1ef902c807b0df4a94803d06aa086e083841c843304349f6418387ae0e520bdc5a307be529a099c9130bbd04864d9801a81e326ac00d40bd88fe522204fc889054d00f601e8103233500fe34d83dc807b04cc01f85450242518c1f29473160e02f41be803d272208644af809f16aa2c245c18b6916fe2dd42d18b9d0f29027e4af8219026600fc2a2812128c60f94a398b07017a03c404f944b15fe2e5c5bd8b76813f02f40908133007e15144af809f01e31c743948b6a813f02f4583952928e6518c1e583e5024204cc01f8545007a0864a9b837d27221a444af8b0b013e1a8c05e80f102f6086c0c18b0c843702f410d8b5115fa2db210dc18316b22e2ca4b856f12e224540e185de83071d5c3ca894d16b625a4a53417b971a2dbc5ae8b8f16222c8c3a2875706ea15bc189876f046625344ab88a922ba24542ef817b072d03c605e8591161e2c14296821b046603c42d18b8d16de2d743a2875706ea15bc189894d22ba05fc0c18f5881e302f45818b0d160215bc3ab843912aa253c48e91a101e213b405086f528ce080c30a421b9646168c57d409f817a2c1ca94947328c60f2c1f28121026600fc2a2803d043254dc1be93910d22257c585809f082603fc82c9467065e086c10f86ff162a2c4c22982dd05ae2c7a58ac2d7162d114e58284530a5a0b5c6e18b19224e2c6a589c2d716461e5459044538b322c1428d843108a6006a585c37d16ce2ddc394875712aa22043518b1d06ea4c0a57ecb6b15fa2c6a57fcb8f161e2de43ca8b8a92bf0df439a8bae8d232cf457f8b3b16922d1c5a18b410e52168c3f194a70f2a25b45a288f729a614bc59f421986fa00f49c88133007e1514090946307ca0f2ca9b94732a522c1c05e81e91eae) (ReplayFast.packedGroup 6 0x546c9528de525c6119492c8de90446088412b8e5d116e172c029946b01920d848ff86c90256050c16f926d08ee1b9446a88e28133026463a4c7f9b764fdc6678ccd0102388414b94eb060e0044016802f2a7a4be263ad1a509f337ec63f94168133333466781030c3e186c27f84f902ce1e7c92694690132031410e802b282d0c6e22e831b2a36181c9cc431b9bf60c6c12d8e21190201f46dd431b88ba51f204ec31b013a51a2638c4b3201931be7a385d11e85303660691cd1e7531ae24b8f6898cf326c8b186b098cb54847604c4b86aa18f48d64c3f86de45642054c1b8c520a5c3114ae5893a2b9486d84e50c0a3e242bf4c098ca21a1a5f9c42b091e237a5efc67f103a1eba5eac38718350cee19d8942979b1dd439788090f552eb62ce89692296529c19f931e974b162c9764b6586e61c9c1028cd328bd2cfe1b5939c967702a466a4aeb87020c148f241b997aa06e45f64a8b810201140158daa95131dec3d8496594661fdc518492f8e364f443ac833f23151e5e4978254868300b45d6432786ee467447640e786d21cac10483270f2e22641a0884101cd23b638f875a89e303341e8915c81db137407688ed09e1242e0e880ee8f331c6c3fa87588ec30c0c211471587c60be421246fd8cd618420dfc1bf105a338a379c369014a1c9c1e291b88aeb23c443380e8837f06fc5b5454790422daa25cc82b0ec90c7e1918b3b219d08be1f08d08838b033c27941bf8e6231bc39a8c2d0e6631943978c750df61d7c3b081c515d608bc62581bf07860eb41e28bf3187e2d941f0839f084234445d281b3179a35641048b5a845f1cd461681c515d60da43998c6501521d7c188873118de1cbc63a8bdf07724f9444888991086452c47784b90a4e31ac2b787fd0e2907163af8735185a1ccc632872f18ea15042978c6b18ce151c5d294d311f645d41178c4b06ca0f441dc8d55038a101a117c73318ca1cd46168547174a1cbc63a875f0a8231ac2b7852f18ce1c646ac943701562d94a6988f5112623e42cf85c10e960c443988c6f045e078c60483db063e532c1a18bf304662cfc5e6431f863e12322a3c75f0a8e22c462545478e5e31d43af8735185a0ee46aa907c837f08bc6048735185a0c443988c6f18ea1c9457580a906d20c9444888991086452c42088ef12ca06fc25c852718d615bc37987150f321fe432e866b18e62fcc18186e689732bac39284e515122a2c63385470e96137406789410a1e40dc2e485f9097215442d48575121506fe8a58735185a0da418886fd196e06fc6388c6b0a4e319c3a58947165e112c118863c97bf45ac6168d5902f206f46b08c650e6614cc2908c6b18ce17042cf8d6518ea0ee43fe8bde9acb12341db83a116ca30fc2c584749ac345ac61683690e5a2d6c279885f112647449f283b5074231d45f98c3f0e5e46bc8fe8bcd0d0a08246374d59819a0344575852f18cd08be8b58c2d0e9a0f8c1c28b6b0e021ccc3988c65045e2f3417c823b084a0d8413090f10366032c1018b5b15d508be6378c2d04920824000822f05ea565a6aac38b0a82455c63587fd18e9353e4a892169a9316246a44d4b83960cd2659c0cf1965352641191929a8f1a149324d45839e03a26a1c58b227120fe25a883e9a771cac1914d37a952080c1304d3585b60f3c2054ce39056338a699c0a51e7134461c082ff083d34260f192409a0f0e0417f841c9a03533c4aa888104a933de1f182f5083933d619b833d08164644a674ced86e2102c8c8939c99c731cc26c8c6a99bf0ddc3f480cf29822174433914b12b21434376875882ab52b40aa8873115d33763a5834311f214420abc155026a055a43cc10f10f1336e8c5875a96af08245ab4cd586d252ea65fc0ab014e260a096d1c3026a04b46f94b4d8e5608245a6412d825a378265bc749196d04ce0998758996f08dc5974cb59a6a18ca659c721237532be06688a699574fbc8c480ea99371ac412286b69933543c9e34c8f88ce14547194c898f961b64972852b107132066fd8c7f811231e60198e20888712942214c77848218f421a801a988f0f3c119836d26b90c1e12d94eb23be0c1a059c0d301651bae843913b2021185e11091408c27184c3758616988b01a45f3488d8ea62232620c553027e0a0c7c4857c983708ec5b34c159922324c3fb8c4e826b04d40a58c15006601ec7404c178fb620d260ac14b1823021c81a4c0d829a04d40438f6f006601ec7434c0b9eee041483d4bd581560c925e7c7f50ade384a5e5c0d307e643925e3c3870712153227ccf9b24ba12a427c932d0b2918de14781fb0c6e352a5e2c01323d12f0e20e924123312efe2438019177b0f841f1827097730a4c5dc4bbb802601225dcc47900bd2ed63cd87a124992ece29e8a6497630f84887466d9196442c46685c5029e1e442bf84730cd92ebe39d832e920f02442a984eb262a231446590ef10b2442c4834ba9846e1a7c4a14ba78e3a46125cfc0b928cd035e06b93fc90f30f5c8f181870ed721e445746f787ca06ba2fcc7230ed617e437b456d891e10ac322856c91ab23fc46a93c30af919be96b82b1276a056c120866e973b0bdc0384b9b8bba175c7de4b978bd24e2237ac25b0dea43ec02682270e7e47da5c7c27920692e368ec868c971720543ea4b878ede060a5c2c0871bfa09cc166911d1f9e)) (q (ReplayFast.packedGroup 6 0x4244358877522f24bb44be89e91472299c1c38bc5130d25f6217801707020e0c4f289ed12fa2f1606291c0923f27dc1c08a7092133a9c217903f0c362f14484867f0cf6418487983f9140924265e289090a8a247c783d5031e0d247e30d8ea7085e40fc508891f1bee0dec8728a39140a0f0c83050e58fee0b9450b491f94ea0b9450c4909978a2844839865d0c3619f448f838906f6370c8728ad71586292c39085f7121143965088bc50cfa247c1c4861b21ca449c539913b8fea29aa893c7f70ffa2ad2872c61b178a284433e891f07120dec753842f207e43947095121932e1fdc4c350e5886a10bc21983f90f1e29cc51c90850fbe0f141d68a771352293c2c38743229d384e21790609213183c484894f27dd247e508836320e63a9c217903f0cba186c4fa8df713d227ec4f9916b07160fe43fe85f70e4627944be89f10c1e14cc48f89ed108647425e2cbc5142341cc753842f207e186c709906107f2439433f867b21e627845028a111f1245548d5909113fe1a7c50d50f3885e35d46bb906108fe11e421a8487247a3a9c81f801904ea0004116907121d31dec8bc50e58c363a9c217903f20c20fe48728f598da229c2709c61b1eb2384c8728d649eb33d6487486ad085e3a9c81f90eb19a3004c66850e9885e43a47ac90731d4e40fc6ba8d77017a441c87992e321f702247e650f3885e40fc875c0811db143a6753842f207e186c87289e907f24182872cea7177f2efc20f50dd87c209c2854c7f313f141ce3178ea7085e40fc30d907320c20fe480750878d5218e2839c435086218f4819c349224140b621a8431159a471c4fe500f886a10c453791c713d1403621a84311576471c4f94fd3802645ca625c487086a11fc2188c4a9f9f0e247094f9b8e9e1dd49264f99a06a021c7134b5f86ca2d7a7c4d155235602f27b7c38122420982076ca4315262644550836901d93c860548f2081db02a40764f69950a2a1c3ef8a8c9eb33a9c3724f5792ca28827a3c43508663d5c5308a75076a1fac5258f4715b53d5e21a843307860ef43ef8a39149e29dc7a3c73f229d37de6fb89fa9e0f10d4217801927f21cc43144ea7885e006414c8e39100e472a751c54300893a7600c916b1d2b540c1134e8795921f9c5664e67945e28c43f98a329cb3121c23c868d05ea3592326c479086a10bc21995190c521932709c48708f2455c8db87310d0d383e1a28701236d382e03d8edc9b87370c5654e0188ba01226fbc9e90fee27e26e1cac90fee29ba6d4c44d20fd366e5328a850fee2a1a6cbc61b22f2523c3ba8d6c9acb35945688acf0fee29c26cac01308fe0bd40384d8b9b162ad455b87f31565364e146868c9b1f26f44dc87f3137524d6242801703ae24d26c5cd8b15a21ffc56b4d8b8ff21fd45674d7d94821fc45264d6d9ada1fbc4008ad89ae335c43f787fb15b535c656a87e515a135b653b87e714e535966b28a750fe629ca6b2c8010ff62b5a6b0c8011569356660c806e9aab35543f987fb1376079c5394d55937a2b5c0f3880114e9338e1c0871499a7004c0234ccd890a11fc83985c2848b10d40098431238e18f40228355048a51141864b15808a01a445889d890cb08fc320461b90ca186c58a4c818e7608aa5cec01308fe2e7258acc81162a00cc82c8089010e3802640c07b00fe380263fc2990845258651c83ad149d2196432896087630ec41d183a714310ec650283b114e931d65dc8a05075228e25dcc3a3074228025c1c987074625fa432cbb9059a186c21780891fa6022c0408ea08c37186c82c847911a6219430d9059085e54d24b0d05908f2234a46ac5990a35219600992fa90a753241bb80cf2315186e043842f212611e42188e5f2152123c8988cd900ba44ac22f90b91f3204ac7a8861b20f91a4638f87568cb304dc24b861b804a241a2e0c7370c45158624d91d689f326a452783b314e91306252856088834534a5f8cd48877033c1bb919d0eb10e766fb8691011200cc70e431b8d961b1482d419b80020a141418e2e822311f432c409d82960842035c0991baa188471c860500d6392c0888de9013a0e748384111a56a2e0a04ecccf199a51a430280991baa188471c806b1c9646fc465910b09f238bc21d809d1ca6064c0a78e3909d6125c0648e5f0bd6144c4328dbb0102484c71040c98bae4d2204ed1bf1196442c0a784eb092e15442e5857a80d713e404c8dd5199e1884666861b0c3e181492e80c900d6214c463831a80d70574667861b0c3e333492e9071228e0e7414f809d024654740bc8dbb00d6258472240c9999e186c30f8ccd24ba13e471780991baa18843028de9012204dc95a843b0e1a1e7c22088c521de04440bc80c90335110671c8dd50952235401293450881066e87788d124f2155c72985e5246e066c2e084c11b76142472289130575235627285ef0b1910ee30d861f0c4207eca1693b286374d1471c8025088210fc27289130bde4d6c08393ba860f163405f85928193453c83840998206026427c85e9269636ec6678ccd0102388414b94eb060e0044016802f245e54f41b040998c4238e430280991c96125c18d8c7f0192139421d88c911ca32040198e211ca6333c666951b25c6119472e88b70b961b2426d40c998fe00cc710802b1ca6026472585510636188471c8497020610ac6678ccd1902) (q (ReplayFast.packedGroup 6 0x1e430d8a75085e4b7684792158f1a4182290c5211616485491b8a74a2e30c043734521885e186c03c94af0a41284600985410089148691b85211422455a2e6d171156e07942e68998a57f186c56b87eb15b62c2c6b2848700324a4295ac079086a10bc00c822929ea089a94bcc1913b9284630d8ad70fd62b6c5858d65090e00645089291a38209aa103c435085e08141038a4b1586493e39f862aa383121c00c927b0f0209ba508c61b15ae1fac56d9171156e2c2c6b2801308fe47041808a1107e21ab411d8c191aeb01bc1654a118c362c2c6b291c1060245c455b842f002611fc4b28a1103b601c44ee82db1ae92846180861b085e284416d9030a383186c56b87eb15b645c455b8b0b1aca01e42e6899903ca3c84809896523d227741f9908781a616cc0d7501385ee421a790c01308fe01bc03886ad1831173607285be8a5f35945cf852f0b7f004c022452f973e266423c842f2afa0c0414e912b039e28447dc4521a2ae48dc9278b5d291e2d7452585210eca10bc00b8733153614bc4cc82b9238114be21a842f0862150c29791c7150e2aa46d48aca8a43292c03c925d15861cac21789fb04124044290861b090a10bc23f8541156e14bc2e685db20263e840eb85be8a4310bc21989991e42148439985071552028406792be9e432664217801715360ae4790525d886a10bc92e4b5d80f210d42178b5d24cb1cc43114b5d84060064561916b149608ac3959265156e14cc54d854113322d2c44c88ef0a4e2d7455452658c3610d42178431100a1fc45688adb0eca471c18086fb0e662b2c9658a3324ca150c2978a871b522aa2932ca9b149610bc00b8999018a02a416d8f26a49f00649278e9d22d608b2927c079086a10bca47924f24bb1cc4315524fa46e2b0c50c842f14960ed41059004a46f01e43d75213818603828abd1572425485603c861b085e52ba8f4c1c100d23a828abcb0b1352186c242842f002611fc00b921522ae26ec40187eb100226c44df89b90e9e4f8c8738775034a01d44d18123133a4934871873b134e26941d091e8a2af2c2c4d4921500f2186c8ab89b10fe22f344df5157961626a490a872f0e9a10bc00b85850a82030c4d689790bde084c92680e10ef626948ab89a6a42b186c24284790b2626f42ca87f70a6626ea909c0790c3610bc3d794af1379482e5678ad50fbe2b42655c0a9195547f63f48acea3f312143998b20a3ef186c00b80c1018e07a429d8d8aa3d301a47634c8180321cdc64051d78416252a8e6c01924d1406e243847f07c6406a0b0c665141d057e0af8161084252541f09516a38711e402e51bb87c609aa8dcca1922cf285c3f98a14a10f1ab43714afd885e004c024845d15fa515280cc4790ec2017a7acc0cd16b53d1e87182709d4f16cc8af4e3b890e0064137412d8de617bc0964d97802e030429a80c6962b150429e80469617121c00c8b0b162a334618182fd04d5303621a8431210d2c5603c86e71617186c03c842f12662c2c60682f5145e365417f842f00262c5476c4c0d80f211e4217805f142a423c83082871c712c2e03c842f2522108c5858013281233448aa917296a3021c71d4b0b80f2186c21791310f5e52bc56849338d96423a48cc9fb15864d845254909957e19ac56846f3981a2c2a03cc07912120924753801322e6108a363c1e300891aae35586c715721f7c55b46c78fd21fd456d46ab95ae2b643f18ab484d3004c23f82688c270334379460f8fce2b02171ca4714921f9c52642e195322a5c3f38a9c85b3272c5988a6884ab0b845024079a2ce242412a8079140a0b8c53882490c36121c217801920c209d400093f9045209bc539867b071e3d1a03cc07905b20a44a47861322ce186c53a8a730fea29ac38d890906ea1d148dc8a6d16a2359432e826508e20fc43568a4f14de1f648398313046a17dc2d789cb0c1e29a41eb891d01a22282309d16704aa242416b8a2088e310d421886ab21ad0b6603c825522ce242432e861b086a10c4342867f14da29c416c86c71b2e2884101861312322484499934714dd01e6149825522ce2424124861b090a11e4217801914723d64342867f14da08ac538820905b21b1c7038a212032099423880791d593d668b38a3904aa2424124861b003246ec115867d1eb146ee8b3890923724d8453651b98c3610d4217867d1aca1cc4a164d978c36121c21a847f062a523c6b28d6d0d0a365c3a7932a866f043c7bb42559d4e10bc81f424f84aa0cdc12741f983f208141038a42a35b29d430d84311aca29c48b687f914de29ac226852714d1467622e8bbaa313453c1375167885e459c753903ea2f345e456d87f1156d45e63fe87e5157145c63fe880315ad449e8938ad710062ada8b3c2e91211459629d8537009545664f888050fe227dc9f189fca2af0e840548f32a22314c454b50f395b21f9456b50e58e9a121c23c843508fe1dec91e911096a329cc6b68a7716a229c2854c61b224e1fdc3f28c1915b141ce30d8a7514e61f7c3fa8a77183229aa7e7ca2105de28ba6bac0691d712f16508903108023ee2508c3f907f63eaa4bec5e9279d242630d8a11121225f45e283f5070a0e0448f90a913f52f1630d8d651f9e27dc4f487fb13f525f64848a1120e63a9c217903f1aea35dc30d848708f210d423f8017247a41841fc891f0d8e) (ReplayFast.packedGroup 6 0x4ac242842f002e1734873812321c6185c19b8a370156294a19bc3a5066d185e4e380ab139d173654e80ab149916261db852181563cca276c61b01da2c2c539824b0b0a2a6403c842f1746297c1d284ed0a42265c0538f328a431cec9b744ed8256005c061837d0e76092c095848508f210bc00b812714be0e941968f77021e276c031c1df178a3ee4031812f1c4d0b6602e86f2849704ac2428479085e005c96e8ab50e9e1dd47d081a5249a1ce439d858f018e2a64524857101563cea076c5cd09da03b410182d9161601e430d8487086a10bc29086230df61cdc6b2858914922b5c879836516be303493d88971b862594440824b0c2e37da125c23705aa092a2c4c079085e186c2768b0b0a4210d431187371aca0b6437d871901da080c3fb87eb257e2b6c110927b1bee4c4c4b245218b9a13b407682d90a42455c58580790c360064115822d16ba1cac4008803085e1624559830125f641825aec5cd01da0064116822b09da0b6429091570c36121c23c842f16ba16242c592dd156a1dd47d0927b06022f149dc8f4696bb03b42e68019045613b41168b0b00f2186c395d1711ac9173603c861b085e423c90a85cc8dc710d421794f48b9b186c276807922ae148416c86150dc603b421792b50b9a0a245e246e380f210bc30d84ed22ae148416c8615211e03b4111821f257e1fdc560866b142d13b60768079003213b4338c6710c1310d421792648a5f497440287ef157113b616c861b090e10d400c84330492182484d8d7109da102439a918889db186c30482d90492426ca8180ed040614842b591570a5e2d743fd87fd09d9182607682d90a42186c2428479085e4a548b587650a5e1ccc180858d0bde2f12276ca4715662afc3958b5f0b0e149c44c8a97154a23bc26e84ec8a5f006474a822c81db03b4a4780ed05b214848ab8b0b00f2186c24380190c121fdc3f586151aca14bc9488ada8c2b185430d460981da0b64290915700f2186c30486158b121cec8c392dc8c13186c03c8b0b05b203b42909157173e16fc2178d65211e2b5ca37861502ce19ac5e28301142d03b616c852122ae2c2c03c861b086a10bc21980ed0c0a18243718d65224e423c2c3874320262b5c52490f30cd61e348a78a171e4240141048df7090e006498f50138c1203b430286e322ae148430d82d9224e161c3a18b0b1aca01e421a84330fee1fac5258adb229e29841d09012a63f0c0497c8270a02710bc8028209041627ec98f8a188dc7182416c852122ae186c2c486e31ac33e846b08ab29f4320144018ace8dc7186c16c860922ae14842c4858b01da01e421786e3100629247d082090416404c50b931f86020a740b48bc49f434b7423c842f200a0fec1d08fa114be4ee487146e3834a186c96e874f0eea493438c93e314822ad451486e313e20824989c2d52a0d1b8e9f18a29034a1d3c3ba924d0e3201e421a8431238e2abc11b86e2a5f70fe481f52ed87da09c2371c4350862471c55783650eb625344a789211126250c86686930dc6283296ed2dd15721fac55a52dd90061fc456c501393e2200c4fc460985b214848ab80790c3618242c4872f20262f343b289f10fe227f284dd1570a42162416c861b235e426a92ecad50fe22aca84dc9f7100a27c2809c6090e5e455c290858901da0b6403c861b20261c3c3d550138e5e1d34217924d179a1dec6be8209200a0e8452b88eb8fe2298a304c0ed0c0a182448c90130a41182607682d900f2186c21787fd0c12423c3c6909b11d6290284dc249142140c61248bba91d710bc10490048c1303b439182d90c361ff4290856b22ae01e4217908f0f12404c4f289f10622161c29389ed13de1d2c26e84ed11d623c442288430c122d7a809c48508f21d94399858d1abf14f4499c54119a503b616c852122ae01e430d85c101d91856217842715861fdc56045c1886a10bc2c485c121362ab44018ac08b83497455687f1179a2b12076c2d90a42455c30d85c11586290c3fb87fd0e4e2b0455685870a4e150407645c180f210bc21342d980f210bc2e084270b8214842b59157161601e430d8435086229b449982d914ea16242c58a6b14ce1ca480989e9238e4a545378a730fd229dc9f18a211abe08dc51c93ef129a1854490820b1286281434986e386021b8a809cb0b14da2c2c8ab852105b229d42c58a670e52162453585c10ad6357c51c820920264bb45395013885e170458582d914ea455c290858914d6357c51c8209200a24cc03c848700321cbc3d5877b149e31d413882f7053a3fe40b480891f41357e58580790c361ceca4787ab14e61dd4597c7e914ed0b6603c842f1266423c2e0852122ae2c2c30d84310e461e343c4866b140a4b7453987450fbe1fd453b8a6b0b0e299c81889e920260dd45108233200a357c304820914722e7c4c3875b129a253c5978b6905b14be61f886ad110d40c618085c10a42455c03c842f20620a7479081691d8e01f47dc52dd961601e42178933211e19ac502861b0f1a170496e917113d14b7621790050412523c51c45c1961601e430d842f0b824b7453a4933961629c403c861b085e24ca2e0c5c10a4215ac8ab8b0b0b12162c5358a67161629b4101801925f229cc8d78670a5f31ca458580790c361fa453b87750f561cec51c92ed8c2a4fba2e0c079086a10bc2e08b0b25cb)))) (q (q (ReplayFast.packedGroup 6 0x297c5538dc319063d5c6018313074e08dc0a2899706de033c44f88ad295a04340d4cf210351051630d83f51aca449c19685b307e6034c79081ae80f301e40958017028a07248b594c28393051405083bf0c361fdc1fa843508663594893832d181a370c3a485050a6a14748a78997154e297c1b781c9019e0c4c1e680eb10ba22a48ae8b87046e276c7ab86ad215105561f981df26d5054e1f9930e828b04ac30d87f707ea121423c80170b2a031c061916b1aca449c1968a9906fa30342bb8dc3025611e4218853f0a5203fc6cd8aa7089a01745874131957e10e454b407980f20efc79c407980f20384095861b0fee0fd40319127065a0df409a8131028a2a64053912126de1cfc56084390a7e366a0a2c42f086604ee3a08506826304ac30d912707ea121423c842f086216542f785350a62265c6cd81c900ba467a03cc12b0c361ff40988079025e150452080ab152104c63fb83f5224e292405280ab224214d454c412f997e28f4052898a81db2a5c0558a4680f314cc8fc40638c3610bc03c8b0b01da04ac0318131025e051409d81550496423c0a98adb0f163cec29985cc82a701e4031861b02760cdc304842f01da04ac0a28155025e121400b87e507a6292c5618365076e13b44cc81c9014a3c4c91f8899112621cc45d82d908060434091818f1cde054a276c0630c3604c409d8b0b0a82092a19bc0ed0256018c09d814502aa04bc58580790c3610bc53a8a39211e1e2c79d80a50156261c29d8a66849745e453b8a750fc629aa0d6c52f14ee1fb4538413b80c61cbc0a280ed025601e42428479085e005c3d5877b024e017409d81351c4e04dc6f0413b9e663c2c09d8dcc828b04bc03180ed0256005ca6180c682632c2c0a2813125c9051603180ed025601e430d848508f210bc39787751f361ea418a834f034a35e45b981ad0bc20c6467c858f0d9a14ec125413180c603b40958079090a11e421781310a7616540a280ed025604bc00b8063026214ec0638479090a16542178a4b153602ac79d8571156e0df416c4131826203b4095806302aa01e42178145828a423a125ca47014a26520aac48508f2164c2998594828b03b41df842f20c904c6076812b025e005c060842f1332292c0528fb8825f45ac031412d825a2b444028ab6825b1fec3fe8ab280c703b40958b0b00f2186c242842f002e1624093812f028a018c52f8313079a0e941258d65224e2b5c8478c0d02621e2c6e18749025a028479081cb02aa043c4ed83f3183216cca1981b10d5a44840658f5706de08dc16d862c84970514076858900c6297c1d2861b09da092a031c145025e0cdc0318617062a148639d8f9a866f051430d87f7028a03b42c48a61074a384a0a2c12f002e03b409584850b12049c58580790c3610d4217843114e6293c3a28313028a359453a84f9211e303438d87890f161fd46e18a6b1e12272c83983f3166216cc34986ad14d21f5c7ab86fb046e188c53685f7128641fc84589230a16246a0a2cb0b14e604bc03c861b16ba3e6c39d8b5e80c703b4095801700c6365a097c01701da04ac2428589024e2c2c30d842f066e29cc53b87df14ea04c40978145165e1bca0a2cb0b066e04bc51c8a730c3629dc3ef8a751eee03b409580170b0a031c0a2412f8c362c2c19b813114e629dc3ef8a7500c604ba098c13101d90cde30d8b0b1eee35b400b80ed025612142c4812700f210bc009832d0a421fac5318ad50e560cdc4ef85e10bde1b9c36e8ba3a43206a2395c72b165e185a395c01701da04ac2428589024e10bc09880630de5148630d832d16163ddc076858914be0e94276c0ed025601e421780170f5e13b42c28a49018e148454c458981da04ac58580790c3610bc00b8f471eee1cac196877b174650ec0638617153216245244fb9876e3cca395c61b16163d1c7bb80ed025601e400b8a7314ee1f7c53a877b174650ec51c80c70e553dde96e92309e8f2c2c30d84350866453c7a38f77224e29cc89d8a749eef03b40958079090a11e439c858f0f5d3d1e076812b06fa438a784ca4f0256121423c842f021e060c7bf88af0b2a21cc0ab81b51d2b14d44c3437d890a005c0938ea702450cb687987f70fd62b6a098c12b238504be585861b062a1cec7cd8a770fd229ac00b80ed0256121403c8ba3024e04b6217812c80c701e45d180ed1616186c3d783150e763e6c00b812b090a049c0318a77149e1fa45358585018629ac095847900ba10bc09780fb1e1237cc0988de0825f10bc7bb8e27021e04bc4e581df1f71018e18a873b1f36005c0958485024e11e421787eb25ba298c2c283a501860df47bb8337065a018c4ef4b5f81da04ac00b8b5f1b2f031c27f8b2e978b1d3c3ba81a524992cbe076812b002e031c39c8b0b00f2186c3d48d970eea4b745978a6a96bf2c2c03c861714721cae3d781458c3601e458580ed16ba04ac23c842f0e5629dc3f48a6b0b0a299c0558f330bde3c4c0a2805d1b992d7621781a51af229c44b2c6cd06311cae3ba874f0256121423c842f002e493439c8a670b1e02ac8738f3302460eac8718a4e8c2f186c21a842f0866200c3f588010c2e1ce4283858525ba2acc3a78775034a46d230bc617246d0b66217812b08f20b6230bc0ed0256186c2428479085e163c30b8f3307f60edc1d28f13149a28dc2f2915e8c2f) (q (ReplayFast.packedGroup 6 0x92c53e42eb8e9a121c24280170a821cd4926878507c24fa4909424b80c610e427287230c36005c2a0916b0a4e262451d80c514f602a412588f1206e1e3c79c424b86d2018c21c884310ce532c0e28a0703661d82096c7b500ea018c30d8a7504961f842998a7114ce04860e4853d14da10e4532407580c6186c1fa80750f6a1f94125832d1ae214f429981c9150e2a6c21c8ac280eb01d456d861b02420fd456b8371025a2b0c38e82eb03a624844a6875a85d701d456d861b0242449c1fa8ad706e204b456182eb1b361494554871d0e8a30649c089dd14c20f4418980d1113a186c6b28435086208c416a86411bee370c11b86e505f63d5a175cad700c6186c21c8a9b297225344ac89212296074c60c89dd27022984175851d15510bae3a280d1114e0b6630d8435086208c43208dc3046e11347ab85110b3252aa0e9cd650d261ab43548f571b8608dc4a1412d8c360fd4090807515b6449c56b8371025a074c5dd42d59aca08d41198dc308e23d5a0e9c61b1aca10d421891c71b86074c11b8f570d5a470417d867d0dbd074e56b861b1b36359421a8431238e370c16a82d903a62a6a16cc71f0eb62534490914b0a522aa42268635128e1a4c94b42d595ae186c6b287451332074c54d88ed12b2152c21885af1662457c4ee8caf14c1074e21a842f08661cf4897914f0c5219f4530820304460ec44a58a4a825b01d40908ad706e2186c893853f0a4a14c44cc8aa91536033c38f81cf19b5048603a8adb0c3610d421984310242540c398916d039227ec8a78acb025a2b441b682eb046a29843a485270a820c4c1e68aa91332033c9ae412180ea018c30d8ac30242074c096412180ea2b0c0318121156e074e29e8a87087214cc54d412180ea2b6c6068acb0e9245ac525831106ca01e454385371536027c3b2852b0a861bec55489992596033c0e98a3309e60f3c11b915a813f292c561801913f608ac9b04079a2d62b0c031801908722a6c39987650456246203ac61b0ffa01e404f8075024245e4096927b0df61d9416c412180ea01e404f80630a66048416a853d08e213b429383f10d5a49ec60c87d90df61d9c3c085990a821d941df818707a214144f68a9513162a3c2788a528a0b10e44f98abb13222a8452c84f186da08d4067844d062633721dfc9eb14f229fc4c48a7b14a22a041b682350e4a033c3a584dd06260f3487e42d58242186c3fd8063017304c405c41218c361fec21a84330862540c398916d0a8207246b88a9713ee26545638527229e1c941b68749046a2a9452e80cf06260f341d3915d112247448b58a4680eb01e404f861b00c601d4090853309e20b546b8853d039213b216ac61b0ff6018c243847f0862149c7538c1902a61d9c2a0853d05aa45b40e486b485ab1a4c16a8a8313d629e453f8a7b14a21aa439284dd06262c9c54042d582621aa41df8439145627cc55d899115420b5452c43bf944a27b454a898b151e294c16ac2d50e92033c1df44f180c6540c29e84ed02a61bec3b244ed951a2b1421c8a9c8243186c3fe8063086a10c48bc8a2916620f3c54f874b0242540c8b58765238e2ab45208733155e0c441b28a91046e10e453e8543131e033c9d541218c360b64096407580f2027c30d87fd00ea04b451489d302420b6616c8aad0393072478343bf8626311a16cc60513e200648b5822b037b4d845204121879e186c3fe8063086a10c4a81916b0eca471c5568a410e662abc188836515221d2411b843914fa150c16c898e80eb01e404f8063086a10c4090853d00ea09cc78385450a6606f48b591c70a820efc335902b144627345408a3b13121d2411b8365041603345bb43bf952628ac4ea8abb148626441e78749046e0c441b282d9a7ca033487b41bd80f2284404f4121813e186c3fd8435086635c451789d90a66149c1e78a97154a1d2c0908abf2a061cc44fb8541229e0db411982d5132a29740de8313074e13c48a941218c361fec0318439017314f4541407580f2027c03180190026005c29e8075134226ac0e48121087214cc4d6407580f2027c29e80b900e9072633e860880eb004c0a28049002611fc03a80632a0614cc0c391e9145610e4512418793aa10e44e74145802611fc03a8a2323d2273205cc079013e14f400981e5008d027e30d87f707ea004c23f89bb1aca449c196814513b60f4405c8a5f0f02457c1f6927b0b3216bc3ea8f5700ea2a9c34986a901a2370c11b90ab021a47a40d9818710ee0b6c04f40b9828a186c1fa87f7090e00641c7876f074e072489082d906da0d946fb8a49017255f413742d98c3613b4893831307ea0cb416c89db07a23594009847f077e0fc4a5585af154e03442828a1705ee0e4c456889f046235d2282c61b065a0fd46b2827323810efe89381e513b60fd4009847f077d13b689381e513b60cb41fa8d65002611fc35683bf9eae01d48f441c9874e1dbc18983f50c361fdc893832d05b205144ed83d11aca0dbc0de80cd0392227c19bc18b0d521ab46e182371ead062e118861b1aca10d421886411b8608dc11a8f571bee0fc4a5582fb0b320b2c032818b0ed60e4a16cc61b1aca10d421887490e96370c55386a90c8216bc1aa87d88393186c3fb814513b60e9c1e888ad2299051630d832d224e0fd46b287f708620fcc0ed90a91d4e16cc59893d90d5a) (ReplayFast.packedGroup 6 0xcdc42e915d04620b544f4837b0d450cde1bb80ee854b03341bb876f0e8a0a9442e80ee854b03341eb831300f201d453b861b1aca45740c586ad0d523d5c65b8dc282af005c242812900ea272c527876f0c361fd453589a909f2060c08788ad115e21cc0ab857714ce3a541eb831300f201d453b861b1aca033419b8bdc825f186c04f87f5002611fc09782a5072a1aac6c589b107ce0764037942b0d5a40cc16543958e8a01e430d842f03c2079c0f4899d137e363c4d3897907ae1b94220831306ee033434986a9134626d40348237195e447c49482d305ae250c4d0899f136619f41108426854b01e4242801709e60a940f081e70246438c4df42a58e8a186c3558d8b148226c43c0938106220dac0f181d924f61aa44c789d31f1228a455780cd13e201a41ed823705ae0a92097c61b013e1fd403c812b025e0f8427983c70d5629041e28394878f1d140f081e9097209940f484f30e8a078425c861b0fe606cc27883c713bd13c60f4812b002e13cc060826908f2017430d844122ce291c4ca8057014a37221e3ca1b13360f1c1bb80cd09e113ce1f0919489e3266c52680a509e512e60958017090a048c243801904d60f848ca841f1a22438c1b189fd149a277c4cd8a3504660b5c18880cd00d20f6c152412f8c36027c3fa87f300f204bc52b8a5d14c607840f483e7139226141bb8441143e1b943548a5b232a28dc18883c5014a32dc4488cd488830f9c13481e900261ab4165823b008904be00b812b090a049c30d809f0fea121c00c83b304e20f8c8ca812f0d5629041cac39520dd04be1d9812b0c36027c3f981b300f210bc219801703c207a4060844109e2043c5c384b9115a22bc4ca8983112a21cc93d836b2976055c37d812f0ad6141a278c1e113b21ab42f4958489730ecc3b7842f0866043c5c380cd115e21e4439859902ae5614586856b0aee1ab437d8507152d11061d98a4d13be266c05283d708810e561b581b308620774598898f19662a7a04fc07900ea29cc56c83e7013e0de420f807514e6027c1bc831500f22b641f3874f0c360e540f381e30972362a1cac07514e601e456c861b085e26ec8e183f51b160784134837d13b6438c52f810f07663a046ef806918163964733409f80ea29cc30d8a490e4e027c1ca89bb23860f1427889bb149201e456c807514e606cc30d8d8b23ee07840f4837d13b6265c871811906d2029452f856b021e3152278ca4900320c0c1828a1713f2089c02b82051c090e5616681e703c6362c4cb830305fa0c1450b8a3113f20f0c1198b64813f186c03a8a7300f22b6452485051b16004c04f91ab0089047639e868e813f01d4539807915b20f9c836407980ea186c3da80790d560474905809f0fbe29cc1ca8a4909e214160d981e103d2079c4ed89970c2626ea279d169297513c621183f5890e0064668439580f201d430d809f0fbe29cc3da811d24161aac243801906f20e545898bb104e10e561bc861b0fbe121c2428019002e06cc0f081e903ce276c0918997137603341ca8a5f07c2334420f43958ed20ecc0c1810f10f222bc2d28873154e055c2bb851d1531027e30d80790f6a1aac03a848508f2005c53a839507ea14fc04f81e103ce01740918595137a030c08c409f8c3601e43da811d24161aac03a8a75013e121c00c84f127d247741f0830304dd13c630d80790f6a01d453a809f06f21aac1fa8395090a11e423f85950bea1494a4a85c689730c1496043f5872a2a6c03a8a75013e0de430d80790f6a047490581a50d56018c7b4843915861cfc19693e907ea07a421043f58026005c061949900950e563da861b00f20bac355432d890e12141ac83e11639027e03c861b0f6a1aac04f8a9b05d714c4125c0130a6a011a096c8812605027e1258a4b00ea29d430d80790f6a047490586ab013e0bac196409f84962b2c525807915ae186c3da811d24161aac21789fb013e08d40968203040a109c33e8a18825b292c1b587210eb6253c44989fb238a5194166812c865b01d453a861b00f21ed408e920b0d560e0418282610406108c0d981e103d227747ac899885d7121c23f82eb060a08ec35d86e485d70d541a480190026091c17e83950089092e03c8ad714961c8430d87b5023a482c21a8431238e11c44fd8a3304660b5c8c2412d80ea29d405580a9137a26640f28422823b1f9c3f08ad680f31ed430d812d00f20474299832d05d60fd452580630862149c29e854115522a1c4cc843906d22b0c8b6824b15950bae299831505d50fd630d87e100f20474299832d00c610c452385270a7a15045528a83132a04c41b4916d04962b1a196ca9b0fc22a5a08ec11d0fc21f8c559411d95a21fb455b40798f6a186c242847908fe005c08e80790a8614f429b89990a562adc8b58a9b0b1a2aa42de8a4b018a167406780a906d225047a188fb0bb64c0203cc1c9023a01e4543411d8392069409687b50c361f8c08e8aad0a660bac2a081c9148614f42998a9313220da453f852715420cb4806824b889a2ce208ec61b0fc604b41c287b5090a11e4217847f002e092c2a1853d0a6e263c295916b1522163454f85bd148203140548f491e8a1ee42d2811d0f1648947a789d313621b5c915424b8c361f8c0968013049624cc548853b0e660efe25c804a865b004c903424b8c361f8c09680630872))) (q (ReplayFast.packedGroup 6 0x18c21c8a6d2a0646b44f4854106ce2ce44c341218a66299c090806282a701d409d8a390e4e0c4403c8a770c3610cc2188d6514e61fd41b58a6b02a6457c52783ad02aa29a4598851b0a52272c28e8357130e299c3ec93d923a21ab46e18891196e3d5a0aac61b00ea01e453b813b14721c9c6b28a7306d61fd4535815322be293c1d6876f0316055c83981550d5a04347ab83d5165a478a0abc18b00ea29cc30d809f00f229dc09d8a390e4e35941b587f514d6054c8af8a4f075a055c6cd89cb0a6a299c6068dc3089a251c479875a8317186c03a809f00f229dc09d8a390e4e29cc1b587f514d6054c8af8a4f075a055c4c3818b14ce06a42fa41b5830a3d6a0d4ca390b0e13fc69989a883171424272854a82af14942fa8a690ad614fc298898714ce02a48e8903711de22620a9c0750c3629cc3fa8a6b027628e41b58727062201e453b85990b5e16cc53489cb01a2055c52783ad02a6261c0c58d9b036a25040d441b580ea29cc1b588f5112647440d4c53114cd062e03a8a7306220dac0ab8a4f031623e44ab93ee831701d453980d10e8a186c6b2807914ee14442268a6f19e61aa416c415781a201d453987450c36359403c8a77086a10cc3c0914f270249ec34986a91eae370c1ed823711420d0c49388f912862504536873d14cd054e03a807914ee186c53987f514d616bc53485b3139603442cc813b14720dac29a91a714cd04ee03c807514ee1d3c30d843508660c548b58a730e361fd4535813b1352054c926914f0ece293c27c818b14d206a42cc85b31396055c0c180d1036a22b44c388f70a6a250453341a980ea01e453b809f22d629cc38d861b0fea29ac09d837d1aca074c0d489ca83a710cc21a807900ea29dc0a9914f22d629cc38d861b0fea29ac09d89a902f206dc0ab418b886610d403c807514ee054c8a7916b14e61c6c30d87f514d604ec4d48431166214a44e58157036a261a0a9c075013e45ac539871b0c361fd4535813b135201e453b8063090a11e437d87410e7e054c533859514da272c2bb84391b3614942fa8a690b3214fc068935f014e261a09dc07514e6186c03c8a7701c6299c09d8d9b0a4a29a40c586fb0e7e054c53689cb01a214fc4c3837711da469c4a685991242074c3e9418b9b3610cc21a914f149e0c4c3a78315249a1d9c2928a691aca29cc3a28c0d1b8614fc4c38377031629b42fb88ed16d2253a0c5c377085e543c10182231bee0b549e28250827701d40718a6714e6186c6b2807914ee018c21a845d087229b439f8b11040608941118a051bee229416a8a21238a1ab416686e481c710bc21980bf0b0e04ea04fc0750c36121423c81b3013e038c0c58a6b0ff229c419b81ff0b2645ac07341ff813e45ac03a809f01c6186c0c58a6b0ff229c419b81b3147207fc0734337839229b4031853b14ce10e42a18a6481cf28e430d87f914e2005c4c380e714ce03142b780a91e89039e0e48a6d085e10cc39985070eca028407389e883ff01d4071809f0c36062c53587f914e20724536872300f229dc6068a6f090a11e42c6815d0a761ccc87189870eca293c1b489e9075a2d5a0c5c07501c6027c2938a6903fe14cc53381e5130e137439281b30c3645ac51c8369038a02a442f818b11261e3c8e841ff81c601d404f853314ce1c942938a69036626a42bb85411352299c26e8987014e062e2ba84ee81c7027c03c848508f2062c29981e70b2a079c00b81e9018611e402e848503c2048c3a68013023226fc1f391ed0a4e0b3407183192631062e04f8079090a10cc23f843103160d5c1a783e707ca0f841968ab914c6277c2e187350a36293455583ad2015062e0c5809f070a107a0c5c18b0c3601e41fa812f081e027c1c28013002e0cdc5c587d9072a07fc5f24395890a11fc0cb94d6866f121c8e682f5284a062e30d807907ea04bc24280190026005c871915f2702064c934812305fe1b1a097cad50ff22ae2072c1191341027e30d84870032027c097818b01ca0cdc6688d8a866f186c3f98487003207a4668899481cb186c097818b059a0c6404f87f3066e0ecc07283b1072a03344ec40e5802e004c072840f082a08c41fa920b0e9e0d840718525253d0ece1fa8d8a8763027c1bb812f0316186c3f98745066e0e546c5920b13b2079c1be90e31b1e297408783130ede0ecc1eb9550872b04bc1fa818a866f039400981e11b160a961828044831704bc30d809f0fea1d1403c8075086a10bc0098d6514ee29ac152898706ee0e545278313031641cc0ed83f30b66054c34986ad0d521b5c90c837d03621bec7ab8dc30c46032c1ea823714da22844938942831701d404f861b0fea29ac1528987072a293c3b7831306ee01e453b8d65025e0b343a281b3139603341eb83c5066e0b540c589e906020ec219bc3d7019a0c4c1bb87450686210419b43c59aca1a4c35686a91eae370c0348676872b01e403a839514ed0a9630d809f0fea01d4535807914ee06cc0ef81e506fa438c0ab412f8c36027c3fa807900ea04bc53b8a6b054a0e562f4915e854b186c04f87f500ea04bc535807914ee35943a281b30862293c18982a520e62cc40ef86ad0d5229a44c38f571b86033c1bb83d5046e4b0c1a142a580ea04bc52783130c36027c3fa8a6b0e8a06cc4e583d702ae07944c38377019a0a941d683b11472) (q (ReplayFast.packedGroup 6 0x64103822b06fe1cd4114832f040627ec21a843122d604ec568816f14ea0c341269347159505be416816e849b08d405082cd06da093444188411a8a040c4cc4309885e004c23f8431053e1a640389091214e16ec72e413b8fba0b3421a84310db220a441582f70c722adc53a8a3302760f3c0ea887e840f04b456b848708f210d42178731040e306c31193711d39081e0968ad7025f1cc421a842f0c5104b64fd82cd06ea13e409687dd025e28cc1198207061a0c2420b93911496465c90b42078fba0b3421a842f0db6188c213871904063482097c12d09f210bc00c812f0db60bdc3718227084d04be09689fb06ea1d541668435086204bc17a88330d5e2b2c11a919713f61f74a63412f93f604b43ee84f906ea0b342438479086a2864346812f040e2c6438c8796840f04b418789fb08f2121c3468a19025e1f741ba8755059a081c41883d515361c7c3cb43d5802614d490d420795a2060e40d816f89b22ada096c4f913f60dd43aa82cd086a10cc00984310c3601d403c831914ea2b6c3a783e7025a0bf417a86af1b16396450c8acb046a04bc0b7887d110a22a44ac82072a321cfc9f48717229e26f41be876714c20ebc0c189dd03c216cc5d18c18840f121c21a8b190e321d6a097c203040d04b603a8a7500f22b6c1f3874f09f227ec1ba8745059a10d42178019002628cc097823327021f5453086fb06260f540968629060630341019519048e361c06590f502dd04b6519807915b604bc9c08a6107aa0c4c03a8a7507ce1f644fd82330c360dd43a287551b1630642d789dd1552034409688a089f327ec1668ac309f228cc1198ba689f327ec5618755059a10d421884f90fba533c4aa893f0a0a08c411a8acb0c8211c4357869315a220cc36982f50cce2862282cac313f613e43ee94cf12aa22041ba82cd04a513e656189fb003201d453a82f5143208a458244f39a5e49aa128c14f04a10cb61f3832c835b17240d644f1902e3c82277c7e317590c6e368831a870f0e1c5e544c38e3e40da250c3770eb5126636c860088832ccc18c4035857a00d2206c467271d0f6e3a0840c848b1fbc12243d7834a34321e3c021279505ee3f1817a878b0ddc47643bf893212821d9c82727050ec639785468077130c01d439587ce452204fc787013d0d0e17d92f8822b014c08a42d98aa241da058c02501610b5624b92de854b00748114251893a22d2122c6bd194d07fe144867883a712fc2aa418b9f5251d2097c09f002601d453a807915b60b3418c812f090e11e423f818b0d1a0bd435a91730489062e04f82b11466004c90c818b00ea29d403c8adb00c60b3418c812f15a20f9c30d86cb09ae16ec0e991c303ce3f620e9cdbd289a01a46fe81a983c227720c5c09f00ea29d403c8adb059a0c64097809f156e13645684157886a10c48e3412f87ce1d3c00c801305fa0c14354824701cf004c90e409f81ce186c09781570d56027c7e180e7013e186c09781571b1606a4355415782ae14fc0c541bf84122b120c5c18b01ce027c2118013054906a60098aeb0089062e30d8079025e062c073809f07ce10840e981570c3601e4097818b0fe606a422e80e7013e018c00c838306f2265452393ef129e224c0ff878d07860eb48dc8a5d1b2a4e0496b828d037d07fe59d911083a706a424384791b2611e4469815708ba018c00981d308fe01c42dd861b013e06fc3c68e2e83a704bc567861b00f2062c0ab845d01ce027c0318479002611fc0d482f51cb2459c02f8669037e48646ac41bf8b7651420abc12f01ce027c03c861b0026055c0c583e7037e10941c08383009506fe0978157037e2b3c54280e700c6186c2438479086240c44fc82ff22ce1a34334902a837f055c073809f0c3601e4097818b07ce01d438d87f303520b3421084350862247c8c28233046a399c3578ac68353039c04f842283172b643f98ad482af04bc073809f00f2018c21a8431034a2eec1c0830515d6471c38a842515b22b3451a83e507c20cb43a2871b046e277c531818b09da1d04526836b19e6055a0c5c30507022c6c30f86e682af14d44cd41538a7a13b2097c12f0a7a054a0aac1f913e6279410589e082a724cc097c0e7070a027c30d807902a60554097415381ce027c03c861b090a11e423f801702a6055c18e818b157206fc2a18537133614ac2c68a9d018a02a42de856f1e2e17547a1418b80262bac02480131d45055e0a980e7070a027c58981c900f2018c23c8019002611fc0c5815723ca0c0c2a2822900be01c48b585bb2802290a0abc07902ad062e5758157a2d629320a9c0e7013e004c22e815302ae2bac0244157839206943a680e7013e01e40318487090a13b4526873317622c720a9c45d01ce0e1404f81c900f2018c0a984e502ad054e22e80e7070a027c0e4807900c6054c29d815789da05561f3842082a7039c04f807902a60c7422e81c9070a018c00c84310e6613b48f28aeb060608ac4f681f90c15054e22e80e700260efa09dc233046a28b2073c07900ea018c30d8435086629dc09d8a3902a6055453587f914e20724606833714da29bc4c3836901ce10e45338733229e1d9452789e9075a08d45a640e780ea054c30d815514d61fe45388337130e04ec242847914ca14dc2c681d101cd05560a98075027628e45d980750242149c534853314ce) (ReplayFast.packedGroup 6 0x5ec564899303a20ddc3cc894d12ae25a4420890b168a032c19f8aa311aa1f020bdc043013e20ac1c0811d0ed21f740d280e70686171c0bd83dd13b628c42a391b30d2616bc55345c78086027c415899703a20e0408e87690f6a039c4b6886101d202842f085c70e321c9c1988a488bc325b443080e90142039c2438479040617845249499043e2b0402f8a170d1e19aca0845e192da21844b5889316960da454c8b450a3e2a9a2e3c4310086027c415899712da218407480a112d6243c1c087dd086a471c243847f220e1aec370865d0f2615bc1958a991492147c1b48b45154d0d0e1c085c703a20d0a2e3c71b013e1f745c98769013e1f740bd897b07ba26042a391b30d2626342d7c59d0f790f7634f83dc86871da404f87dd086610c41bb8799129a255c4b4884112162d14065833f0f824f9c2cc86930d3e146c513823b29f5047604f87dd01ce10cc218811d068620ac417881915b22ae42e385af0086266c1bb879912ae210448a890b168a032c555851f0a362a742cc856f0bbd0d0e08e80e70686171e0d98b708687047404f80e7068629dc2e3860116e229dc04f81a501ce178450d83bd206918060d28a7701ce0b9450d8b710bc3121c2428435086617cc41a82650e9a1d7ca4945c7885e10c451a82db0b8e472454645c7946a027c3ee804313360dbc2ea8d3515b222f42958861168a2aaa1a1c09f0fba204440b83430b8e010c2f08a73130e29ac38d83770eb2255c4208b450ef229a428e89ca8bc3027c3ee85d5156a28c44cb82db079e0dbc20588bd10c22d143bc8aa70a3a276a2eac09f0fba0dc438d875912ae256442091751a6a260449780e9077a0ee405089ff2afa28722e3c0e70b5f004c0238587820e2dc21b1d3d71179047604f81a501ce004c23f807100de161c08e83630b5e1d3c5ea80468b5f11fc009806f00e20924218902d151a0034023825d17aa46cc55591b1089a347a1b1c47f002601c40d28249085e10c40d98363205a2a340068f230ea61bfc55590791b510d8e23f801300de01c40d2874f102e2f542ed411d81ce161c23f801300e208ec037809f008616bc40888170d5a14742a486e10cba0474838826106c6171c2ed85d514d22a9c4608a548bb7176c0e781d114d5176e4c381d5131d17565a28987130a23044cb45c7813e1f7442e886711522564a5e8a730aaa297a08ec48708f210d4219914f04ca04722d7c043013e1f7453b899b039e0dbc2d788290a4a2b6455585778e3615da2d7ca7708fe004c03880431336073c11d8143013e06942428479106a2ae43a683890a6e4c1c2c68a9d0b1315bc7f1458788fe004c038806f013e1f740d28381105620bc40c91b315722b64555871b09aa2a34021899b06ee07442bbc0cf27bd15d623c805d134a087c14e45558ede0f341d383928a8f08ec9164545a322102a293c45f1d71147603a84330862037c28d85e72aad0c265618a6d15822d3c52140e78612039c005c301090e0064005407580ea027c53a4505813e01e456d412f890e11e421a842f025e1cc4110868d0c450bfe17f92ea8613121c23c85050d0e149c184828b0a390c2607385270a0a0c2455f828b05e611fc0098071085e15148e58e388a8b096c46c430988fe121c218843501ce471c29382f30d6a14142a28abb14560a2c1844545886210d407391c708f210bc3328acb14661a64848830922322362293c505090e11e4343805f0a3a05862938a1902c22852293c9090cd2199c561451d9cb600cc21890a5085e3d8c847450581ce121c23c8435085e11fc21885050fba01d404f807914ea2b6c17f82f907ce1a348e386230d6a1bec3ea45058c36039c2438479085e147434685048a3b039c217801308fe088417f82f3084e04bc41d8071053217cc288d5252a2602146dd450584b6109a27cc0131d4601221eac1d119b50c1e1839185019a276a183d185156a265c4ed81c310c50c0e0098b170b7d091e17a8a2883f3034c37b416f813e1f745528acf15aa276438d94cd0ed20f7c2d2876d129904b61dc83a7146d039e096809f090a11e400980e702de1b6c0198049008a14fc29c958113e227b42b783072232017402f8b9f060607e480489e5077227a20b7c0e7002627dc02480450a7e04ee26c89f081cf039c14c842f002600cc024845d2a46004c8b9952481cf04ec101812d013e0b3421a842f003210cc0098431084e05bc1ea83190092011407c85430a7e14e441d883105ea104401e874f0e86039c38b82470f8a18e21eac16f027607e62188435025a027c36c86390026006417b8247060606942178203084e10cc02480450a72040c08585430a7e20d43a780e70f921c5c195874282df10bc09d8203084e07e4009804504065072079c0f3007904ee24384790032000409d816f0452089c34686e2840f51ac0d7416f82760004019829708f24464096809f085e004c218816f060e460c1034307885e0f520b7c48508f210d421780190bda05bc2c9912f04560c1c8c080e1107504ee23c8001223204b404f8435085e10c436d813b0dc644bca8c8b9d02de09348c183d587aa38d420bc07b1da90f56009804922e60e7422e85ba849b10bc0098431040f423c81585bb289a45cc6fe416f890a11e49b1413ba53a0002096c13b000204ec1038ac3025a2b5c4fd8209291e292a09dc12d15ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502a0c4c07901ce2b1c11b847f002601c4760859908fe004c0388089010e0a8c750942b2156064c4ec8ea1090a005c08681231e7e06240f18ca910ea2f744ca435b88f210bc26a835b1d8a3b7404480871d4236fc02e913102b644ac7688ef31d1e196473c435b88f2020403f806900f63edc4ec835b1c49109623f801300e2039c23c82dd09b22abc34c8ec500f601fc0348e251f6e274c1adc1d900b90c6e21a843110c9060e03c810f013e060c2438435003211fc2188271261606be8e386b4830701e408e80790e9e0c6421a84330f8e1c5c2f39426823b3f3c16d82dd14e1043e23f801300e201e45688a33021e01d408e84d90be62ada08eca75079e01d43ee807915a20b7421891e913ba047426b84d9150e2adc29288130b66010c5548ad7035e26640678ced06b610ec5619163159504760e781d51332421c55b410f80f22b440c1838100f22b4423f801300e2039c24384790c3610940878ad702ae540c35a86870635043e30d8a3315a20b743da87550e8a362c0f381e903c235541be89dd097201a4530810f1cfd01e608e85870b5e047428e8aa900f2162456b84350862471c56580cf06ee165c03a8a750fba073c21d8a330d5a171c2cc852a8b8f033c21d8a3307e2073c1bb8487086a10bc00c87db26161bec137942d15861c7466d443b839e0ddc3a4823705b634d489b88bd0dde254421d4597a35601e22c4c8110b2d01e608e851d1552161c0d2843508662b6c03c87dd0b1229d41e985c715ae1d3429e85370a861d7c55b8a9b13321c5c2ce80cf0ece25044b887c08b8f29d456d80790fba1d541b888350a6214fc54d89992992033c0e7918a8b13047456d80790a3a2aa42c3882f10562adc56b85890b5f010c4cc45898b3a01e43ee81d106ee14ae5a280cf10ba219c8a589590a1a1bb421d451d8b0e0474073852d0a56149428f899915ae2adc54d81d106ee1624525837b0a3a1aac30d94c9106a255c420877901d22774053922b1379147608e85870a5a26642958ad706ee147c54d8525156e165c3ee8819299214744ab94a513b9165e8d580748b132b5c1bb8ab7015203a44338959287a52c435591ab14e9161e08e8a870b0e135455b4587823a2a1c21a8431238e2b2c0d280e7002611fc02381070a522aa42268b711b1251622bbca6b145247a44e9454786d650fc90b40df886610c406f851a8a1f2a8c5558a9f144e274434f85a3217912be56c859d156910ee1bb875883bf0ddc1b78a7282f71c9c38d8a48823b027c21a8431238e06940738487090a10cc23f811d0f6a05ec0ef80430a8e10ec0d985f3106a07cc0fa83890a6e1d7c29587170b7a1e141f5811b0a1e032c1ad82610406027c3ee84af131a29a4547836f07a62d6c51f9283043e102c1728a0a895f171c257859712da218447b894113160dbc5a2450f802611fc5f281b1047601c2257c09f0fba29ac533856f09de24442ef443b8862077c021817b023a027c21a91c701ce161c41485250a6217b428784af087629a2257c09f0fba0f4c0e781cb0382265c4bd897906e21c6c3ac894d115225a49f386930dc24c9c2aa84af130910ee3b4809f0fba09248078a73130e299c38d94c9087625344aa80a1015225a448e8a3907ba0decabe94991442441c5028a6d040617dc37e450f813e1f742c4850f14e6261c4298a668a1f0f4c2bb850f132e4f441d385d50b5e26122bbc09f0fba2a644c583710aed16be1e9850f132e4f441de826512fd143e26e83d30e8e027c3ee836f019e2d1442e886712d2452c4ac93e70a1e53242d78ac88b13027c3ee898d154e29a41b785d5125e0ef41d38a0b04ca29522c3c5470862077c021817b023a1ed404f8435238e06940738487090a11e4219847f106a176c1c485370ebe14ac2c687170b7a1e142c385c7153e162454745c78bb61da404f87dd0b3a29ac557898f07a60dbc5a2885d108225a445f83dd081628a41728265141916be3188d2522b9161e217801308fe256c7e58fb1010e01c40458df9224a441a2a3c17b023a1ed404f80e7069a0d743a68261106a17cc23c94870dfd077e0bd811d0f6a027c21a8431238e039c00985870e9a20d4023842f0862355c6c48d7708be02242a381df1a51161e0d280e7002611fc023810728b22dc22a3c7b50866004c23f806f199a273406b8a7b0b4a41440408ef686870b2c10dc3e920e105ee0bd821b06850f7e0ee86ff17a9086e1f1838104350d0e0bd801301ce011c23f80710b0d086e07380130436011a19ec4791a1201720bdc0e70702027c415882f0086004c23f817b02860694038806f23660cf4242811d0f6a16f411d8343132e2a9c0e8859d1b3247fc7f4434381ce0e0404f882b105e010c009847f02f6050c0d2807100de46cc2a4833d090a04743da85bd04761f7438d8343131a16741ef894d0ead0f7e04f87dd08f225a4a4d898504ca017c82880871ca50d0e04f882f034a12140e883770f32255c420890b01d2032c05083610df248ac590433d813e1f7455a898f153e1c6c1bb875912ae21045a281b3083905ee21784310086027c417882b070204743b487dd086a471c0d280e702f62abc55a898f0e360ddc3ac894d124225a41ee8a2904760f8c16586930daa4f9c19e83df1286274c55691b3225e15220bdc4310086027c415811d0ed21f7421a91c70866) (ReplayFast.packedGroup 6 0x532406a899483c3027c3ee8669043d039604f8485002e0d6c20e866903ce07a40f085f10182048c072432d8406027c40d832d06b619a426c8a0c86b728541e18a46865b027c3ee821f0cd20c7e5238f35159d087e5008f35142d04b615182030352043c041809f0fba01e40968161025e087c3348a71148e55ec567421f813e1f745008a17043e3cd2096c1a9021e020c03e807901ce099409642a3821e197403c80e7085e0a8c14e842702c10c6e1f1833c854711e402f807d021e039c13281a9010608ec03c9353025b027c3ee812d206a1b3c0448a71148e29741b283cd256215520d4c079021e06a41514309886a10bc92742a3890e10d40b082230e7e2c620d4c37b00fa08ec07386a2821f039c0418079090e11e41518687025e06a403e809f10761a34196810f264e10bca878265013e0c2409690350112021c2f98df0861310d421983151a090a8e087807d0476039c130907b0352043c041807d01ce11e41bd812d04ca017c0c4821f940a0ee4500412d825a25820d4c10f00fa08ec0739352831341ec7fb940d17e1043e03e823b00f2039c2438479021e088402f868d03120e04217831b2821062623c8079090e043c110868d00be020c04f807d0476039c196941104ba0a8a087c0790106027c184832d0352121c23c8687040601f411d80e7063e087c087838905460622087c09f086a10c441986af021d0cb63a6874f10650c7e23c801900be08b4a08837b05450c26243807908f21a1c03e823b01ce10bc1c0830929f60c6e0458d7b05450c261c0848700f211e4343807d0476039c23f90ed0546521ca0842a386a210bc009847f00de022c8ff893d208106a6243807908f21a1c03e80e7002611fc0d483e3067a0a8c037941085470f8c19e835107bd06a623f8013090e01e423c868706a201f40d4874d17aa01bc07382a307d24264a0842a3835201f411d83510e9a4dca0d4c07906a2020c04f807d002611fc419874f17aa01bc03c848708f21a1c073818901ce11e402f941083130a3ca08410f86121c8c04f87dd021e29bc5398a39219e510c59f410f8e462b8c0878ac914920ee418f410f8e46027c3ee8759169e2554522891d219d020e03c8ad100fa06a4073808303120bbc53a82a323da2b5c1c080431332043c18a8a4b0e420c6c59e844086370ddc1f180e708f20174915841d13ba06cc0668cda821f2b5c021899906ee10d41f1838108fe121c876823b08660d8408780cb0f8a206c38b8ab70e320f52151c07915a2135c54341a980fa01e423f8487010608ec21a843103510626041807900fa08ec243843508fe10c40c481a98c7a1ac2087c3f10c36362c292810e831301f4073807908fe121c04190ed15a206248aa8074831310bc18c8693086a10cc3ee87c50e2e1c643af8ad70eae40fc4aa84d9127e2adc36985f30cba2d4a087c23b0026005c03a8ce3070207a40f09150810701e4568807d01ce121c23c8435085e10c486b8acb01061a5c56d83f1110e043c34381890116501c82041898d922b42087c0e700fa01e4568823b021e039c03e84350862435c565807915a2020c34b8adb07e2221c217903f1a321b1426c93270c362adc2f98b008107039c82b808300f22b4403e823b01ce043e17382ef143229d41109352810701e4568807d0476039c2438479002611fc343810f05ce0bbc50c8a7504ca0e04a7d8a6100de48ac4de805d0106141456d87dd0d720eac14e821f1495020e23f801300de1d3c3678da11cc247fc0418ff2821f039c82b407d80f2039c243847f021e1adc03e8ad114662b6c16e869b20ad01f6243807908f201f4097868708fe043c35b831b01ce062408e81a915aa2b3451a832d158906a603c810f08fe121c35b831b00fa04bc0c4811d08f21a1c28287dd01ce1da40d482a3158e2afc11b869f07ba17dca95896c8547039c03c847f090e043c35b831b00fa04bc23c8687031204740d4869b24de416a0d4ca2f145a28ac34b84b88313121c282847f0d6e20b40c482a308fe004c03880e7084a2b1c559869f06b5062656a84d9157101f6087850500f211fc24386b70636004c03880e708f220cc41881890d0e06a403e8ad5159a28d456282dd065b1a6425c407d8fba11fc0098071065a28bc5168a2b0be61a5c3328f0120b601f47f9432d8ed20cb45638abb05ba1a6c25cc66520b50cb611b869f07ba25b4492832d12862afa196c3dd12da249434f82dd29a23b1403489d503c206be03f8fb6835311fc24386b715a228cc5658adb05ba1a5c762807f00d206a47db418980f211fc243810f0d6e0c6c07381af15a228cc0c48aca835f043c03c88310fba11fc24386b70636004c03880e7035e0d3c1aa83cb065a0f841f2873f0972147456a81891599147618d851d158e275c16e869b0a5701a4762451d8ed20e041ee896b12de224c444851d159e297452383ad1a6d147616e90d4897328bc51a8a31145a287434b93e70877259c90b41af870217cc20e418985ba1a6482b410f821e006424392ec821f01e4243843508fe10c40d7810e8307060c55984d51505060e26b84d914f9043e087930b2855043e03c810f013e060c40d88150f8e0624151ca2f09b228a20c4c31b00f20e0423f801300e2039c2128acf15660d6c0c4808100d201ec4ec80e7090a11e420e922b032601744dc85931bba)) (q (ReplayFast.packedGroup 6 0x3654887864c83bb0bb435e82490e3e00046408f9b05fe4e1474341bd80f20bb403a831903ba0dd438f81bd07121e5c35e807500f20bb4217831903ba06f417f83890e3e10d410194b72a120bb41298abb041229121c4c7e70ffe2ae20dec249101e3e6c30d87370e7632043ff81bd155907760ee84d915690bfe21a843101ca18e20eec079049213e203cc07903ba1f74243801905fe0e221eac69b0d3e2b1a1c4c381177d0d765678ac915b228c44ed869705ba14aa19ec01310a1077603c8075086a10cc0ee89fd0e9e1dd41ca830306ba069419e871712421cbc39d894d13f24fbc4f2435d93e227dc3ff84f913f10cf634987750e9e10d421981a527c61aa438b89e313ea1cdc11b894313e5077603a807903ba0c0c4f842fd802611fc03882fd084507763f483b113f1039e1ea85a3138101e603a861b104a209c23c801308fe01e420d841101ce341c17c805f027701c428840e7827627da03cc0750c3620944138821101e004c03c8419082645cc218843501ca18e430d84e500ea1214217847f01ce03e40ee822f15aa2b3c5638abf0d2225344908ba9145e221c11d9307011635da117d2a124de41520eec7010e1e1ec49f9844081f301d432e80f906a22ed207cc35d1aae09840439125199d039e03a8435085e1cdc311812f0c521a143cd8d0300fb2ed403e80b3a85e338403d8cb880fb121c00c847f280a4bd203cc01308fe2dc40a1841d24820e042df4075890a11e4009807900fa012402280750fba077429f853926c6150c08380f90a5a02cc4f789f113f227b42b7849b084a27c2059c0790026012402285430a7214fc0ee80750fba01f40598835181a039c54c8a67152a1c6c1ee40e780fa01e40098045009214fc2a18075016620d460681070a72121423c936303ba1f740738725045e0f7c2b7817b14de094c0448fe2845f02cc03c8013008a041c02485430a7201d4242847926c614fc0ee80e7156a29cc2b7817b85d20e22059c07900260114024852d01f2042c08385430a7e077403a87dd00fa039c23c8819007a05ec25c80b3154e2b6419e8b4300ba48ac4ed40b3890a11fc2de83750eb225344a7890f045e02cc51f84ef149908be54f8ab9168655144e940b38ae62f3c0598a55045e26ba059d14b29a613bc4ef8a63137e046c05944b980f2004c02280490a7e14b403a807d103203e401e810b020e150c29c81dd0fba039c5488a8f15322a7451e859d242e25344b494a70796107224dc819007a27f44f284ef129a485a212c9e903aa3f8a1efc07d00f2004c02280490a7e150c03a8835181a1f745578a6b07bb0ba4129438983aa3eba19ec07900260114024853f090a11fc29685bd020e150c29c807508f24d8c0ee8ab5154e15bc2578b2884a70dd411a8b5504a5077603c8013008a012429f8079002601140838ab703ba29d40ea807913f60ba403a8013008a0124073848508f210bc7d5853926c6040c54d8faf09d63c420eec07900260114073838303ba107455b807500fa206456d838900f227ec0738485002611fc1f1814307ca28cc2e189dd05ae01a475f41dd956e01d403e881915b60e2403c8013008a039c242847908fe005c0ee841303c6170c091833d137a164c7c6407580f2004c022807d01ce01d42828383020e47921eac5990b3a037c4f743898b32168c2ce89dd01be2aa2151d03f0c1a415203ec07d00ea01e40098049008a13e4151430983b6523c41d4225844a0c22196ca67039626b20d4c98b039e299a03ec07d00f20cb403e837901ce10741ab803d03510d6e55a950714510cb6009804501ee00f218fcb0320810c6e0458ec482df07a487f416181163862096c07b1d51043e3608e24813f3fe47ae8ffb15ea3c7a03ec07901ce121c23c801900fa1a1c115800102aa027c08780e700f201f4217903f003208ac000848708f21a1c82a860d02aa09cc095831b1c4204b481a410f80f201f400c822b0002055424384790d0e039c0098083008a043c2f1409f80ba178a03ec16102de01f404f416f80f227ec1768ad080fb058403e831f00f2020c009804507063f4c073841d24560f8c1f388310a520cb44fb816f15a10cb617682dd13c50c7e03c801302c201140248fd3090a11e402e9581020605044cf82ed13710c6e009849b0042016442588c91c020f1a0b0c16101ce01e4009917316010a8e29f883a843f28c453991e913b505862178161264e109a0d4c0790b7d058603c87d0825f10d42178629224a188a096c0e700f2121c23c868700260114087812f0092117402e812b085e04b482080270116123c761807f1f6a03ec8988cd91e5e413c4838f74825b04b41048a470cca292a097cac314860ee4536412d93f619944fb410f88f2017424380191a120c6c86e40e5890e004c23f80170862326c63b86b08107020c4fb82e914e1020e17682ef13d101f627c807981ce121c217847f00f201f411d8083013e043c32e81a90546080c09680e5044205840978157102a1ac4a7d808b051e3e620b0c1610cca291c1d681e184ca29720b0ca43075a099452c412f813e1f7418f866515823cd452140e580fa04b41f183810546080c0d4810f0cba020c04f87dd047601e4073848708f210d4217847f0862017c0b0812f065a20c407281e1148e2b3ca5488930c4644bc633894f0df21c0454b8bc129f6) (q (ReplayFast.packedGroup 6 0x1e4242801308fe057c4d88a91141a1ce402b81e9038e06dc4c781bb13a507a621a84331be232c41d787170ef6295a0afc2cd00ea03e44128319083611e404d805d00f2057c0e8c4d9137106fe03c809b135a03e420d8075104e203c242801308fe07440e18979133a06ee29185bd127607e20afc1cd02be015c26c8a1482bf121c21a80190866005c65884d9152e1ce438b856723b103e6243801919a203e430d81bf02be06ec3f687e7156906ee8fe8ab282bf057c00981ba837f03e4166831900ea057c39c8f9b0c36004c55c8ad50ffe2b640ddc53b0a6e011a0afc0f9059a0c6430d807900ea2a441fa8a970fda1ffc54e8a9902771cbc7cd40f988f2026c02e807900ea004c00b83f501f20bac54e89ad07ce0e549e7837d03d248640638a3d2826046452985e507563ffa07cc7b50c3604ec3f3813b0c3601e403a842f0866004c0af8d5f01f20b820afc07900ea161454c853d09ae29e209dc07900ea10bc2198013152e161407cc7390a0e14c48e9409b80ea004c04d815f059a06ec18c80f9076631fc09d9445037d03e60af82cd03760c6407c809b00ea01e40098a910b1602ec3d78c7f027606fe8cc84208377057c07c807500f21f74412880f104e20845598ab915222ad48c087390b1603b405d8a410142263c1b492170e4225344a7854712d2224c10183250376295c544828d0d1506ee3b983a9007e091c506415f81f2026c03a80790026108c3ee882710422a4455a91810e7203b405d8a410142263c90b8957108203a40dd89d3233248aa07cc09b00ea01e40af80f90846209426c81be8277121c2428479086a11fc1ac83e107ca48f4a8b40f9846603e404d801308fe16fc17c813a82bf057c1178e3a82bf01d404d825301f2162c0b9815f104a1ce42198233045e10d400983170ef60f845448717069a107490d868a82bf1ce407684850c36108c0af87ed0fd20e141fa8ace84a7026c03c82530c36108c3f687e9152e2a6418284f884a701e40de8074846708bc04d807500f202ec0de8487003246eca22422f813601d403c822f0466081405dc0bb019908ce04d82330b7d08be412876081f311e411780f9225216fc04d847900be08ce24380190702341c67b90dc837f2b5440781be81f3026c03a807901f108be04d807900ea033407cc22f037a01e430d901901f108be04d807500f22a74407861b203231fc0df87ff179a2a620dec825040903e63f68a96819b1ce4076409b80ea07640f181e7036601e404d80f915662a444c789d323021ce42c580ed019a2904050836901d6219c4ac822f0f5a1dd40de8ab8845f1f744109217156906f603c8a910c361f9c55a8537067903e604d81e703b2078c03a8079037a081439c80ed01f2186c3f687e907622b3a07cc0a100f211fc009806f090a1ed42e18205036601d421a84311042106c2098419067a011428f91c701ca221c287835d01f208bc2ce8cdf1329081626c8a96837b01e403a81bd062a460439d8f9b153906f603a81d903c606cc03c82050fba203c4108a4d037a2dd456c420580ea01e426c81bf952e2b543ba8ba4837b2a744ef899b0e7203b4066836922dd026e03a88250c3607640f181e700f2026c38c87390e5e2a444c58a990fd22a749f191ab144a27b416b8233060d026e03a88250c3606940f380791f36026c0768a91153a1fa454c80f3a52a13e2076c42f0866162c283409b80ea2094243801902b2059c0df407980f20924009809b00ea03b4a82804481db01d404d919b09ca005c07980c281370814272807508f2005c04d805d1136031c07681bd04a60504412848700322694054897907062c4c8c9826a84a706f407684e5002e026c063847900ba01d441282fd163d06fe8c991d8837b01e41248fd281db139400b809b018e081444d847900ba06f403c8075002626e40768ab3039a15c40df8dd10b223c5c67d8cfd00f631bc20a88b31ce5026e0de807900ea11e412982690fba209441081bf148e2b3c1b380a9173226544aa838303c6220404d805f19ee4c0c517409b80ea20940de80a9132a078c1c181770f3a1e8c04d922b02db00cc288409b837a02a44ca81e302ee05b41c18205156610d4219801308fe005c037809b13b23ad47ff83e103861c5c190841d03fe343a134c253002e09a4171838303c622c4210901907c2026a171c079049216fa134c0790492004c022838303c622c421083e7199a09a20dfc435085e1f744128821148e2b3c39685470406055410481bf157d09a61f383e306aa08140de8435086228bc4ec901b15aa2acc0e1864107aa3fd2129c0171b19081603c8249060505561248019044e10d421781550e6e18ac33d8a47040a2852127cb4b112e220412741e9a336209c00b93e9221e07a406141dd840610d42178a49041208145608a17037f1cdc67241bd80f20bb403a81bd104e0c6430d83b103ba080ca5b82530e6e06fc5248209158106fe10194b7104e186c35e83750fce06fc1f393cf21ce44b42cc826904122754a1a8aa084d3271ca1a8a3e837f06fc171425384061af421a842f1f3618a417182090c1e2b120eec07500f2092417681bd104e0c641d8861b03ba1af403a8827233a0ec418c861b08f200046408f9b15b2039417f8e870d2e415c88c8e5d00ea3e6c0728d9f104e018c009847f1cfa16ec862814304d2) (ReplayFast.packedGroup 6 0x121403c951702be03940f48173021a01d421a84331f361c5c3b384d914e2297456a83cd072e22ac4b587c10b32167406f8aa4844b1a4c34b90d714dd07a60248075086a10cc0098a6b156a1d3440e8ab305de0c6481a87170ef6295c1d083a3148228340ded50527520112072c15f00f2012403a8755032a186c0de82131f3620e40b9817703d2039408680a1141a29ac55c867f06e20f4c54487b1053a295c3b38203072e22b444a895128ca4e7452082251559039603c815f032a186c0de821300921d5403a8f9b107208bc21a843303d208cc0728a03048f1dec37f871681cb286c1e98177014205cc086837100ea12141c787732a2e039445593ed1772541405f897f14124f84a1e80cf129a282c4b480df0b321f02119c07902ee02840b9810d02be065430d81bd042601243aa80751f3620e411784850cfe2a243d8829d2a2e1d9c10180e5112622aca328233079a0e5a119c075146e02fc9d4822514a6279c52c871f05d233d469040e586e225ac4a7943d01ca298c1e987c10b3216740d1c0df14a9039645d896b00ea0f34203840b0742068c119949b0b3a039451f4233949a02fc54e41a381be068c5ca422f80ea3e6c30d8049090a29dc0b9810d03d2281433f8a890f62545c527876707b20e5c455896b293607e62cc80df01cd07a60f48d131bde40d45da82871f6907a60438cb11be22ed413e8b84832b1d5402480751eee06dc7cd87ff100606520dec07500f201242ed80bb2a0a1f740de81d514ce28e40e1871f06d6485c4e5894f0cbe224c52781770142151c192820318ea0a740e3c67f037f136453841bd80ea01242ed950514d629040e0921713a6253c4ac865f112645d452b891707420b9417794a9141a2acc101867f053906ee9f1826a82bf01e403a873b002e1ce407ccd8302ed01e60248075085e005c03c85db03ea057c3ee80f90e321ce439b872f0e764d3c3d0814112f226b44d989bb134a02a47898f1d0c1a151a07cc1bb009201e42ed81f5042601d47cd815f0fba121421a8433002e03e44d48979137e0dbc1e98147176a1c5c5448767024e269c7ad81bf037a1664a4d897322ea4f6c205808707460e845458575134106f67ad804913520dbc2178433002611fc21880df0a3601bc4ce80cb1eaa168c0de8b58837f0dbc4df8485085e11fc2de89af019e16745ac848d037b3f2c26a86591fc1051e242847f0ea6487c691859d135d03e60af804900f207d41098075028e10d421980f88377057c024807903ea084c03a8435086626c40a380f981f21c5a0afc04900f2176c0fa821300ea121421a8433002e186c085815f14d626c40dd81b71f361c5c297877b252a049c4f88f5b05d247d20ddc9b1009207d400b934f0281057e30d804900f207d42ed8075002e06fc0e380c302be1cbc39d81bb1eed057e3f8821300ea057c7cd80e1137e2a742e681bc838f06fc30d807900ea10bc21980170e72141c0af916b018106fe30d804900f207d42ed8075085e10cc00b81bf038e141c06083151f3607368b58f76838f261c4d480170186299c2b880a71e2d06fe02489a900ea005c39c873b269e2b7453381bd8ae23c5a0ddc017018e3e8440193e3153226ec5248a310ae202ac16d8f28836f012453580751eee2ad47cd8801034a2aca0bdc04900ea186c0bd8f7714e63e6c3ff8195834a29c20bdc61b009201d419b81ad1f3605be083821282bf012403a8fa1178a3dda085c74d0e9e3dda03cc10700f2005c03a84850ace547c21a843302161bfc38b87390e76031c0a081d11361042e00b848500f2049ca8f80750092121c00c810b0c361ebc8c990e504d64f8c7bb410b802e121403c8127009201d43ee880b103a040c0858141175e26a44d889bf137626940ea83d306e2485c4ac9175080e34d41da89a304ca2682073ca690b3a29da072c2e905ca02cc9d48a0b0b3a286a059c0e713f9026e03a90710f6101e6083807900861174024842f1bb626a44d8899f05d207540bd90351f563d6c32c81031e2101e600c8013002e041c6ed89b109aa03c2024c48700322ef40248075002601e4413816f2332107a03cc04900262f0c024807900ea02cc548809b153a03940de841e81cb10641c2861b0fd22a6204dc09b0166226c03c89ad009201d4009880f279e107c83793b10326057c73240b3809201d439c80b3101e3e6c1a2841e8167004c23f80b301ca1e5405980e500ea026c0af8017018207b499f818f282641c427f8195062a11fc009807100ea44e438191f082bf005c93140e580ea012404d84870032004c00b80fb018201141bc93a9083e2094072888704d502ce03a8739009211e404d805d086a10bc21980130a0e041c0af9423008a0e0420f879d01661c5a0afc09b085e10cc03a8739020e07b4283819508fe004c038804908f2026c02e8485085e01141c09155047642541308441011635dc5e040f9890a005c3bd879d024e376a024c07501f2209c41284110836203c23c809b00ba01e4009815f1a0e365417a8045009206ec750807b09b206da0ddc4790136017403a80f9104a203c413841b0822057c6838d9505ea01240e681be836f121423f8a9715aa26e429181cd0b7a2a942ce8df88093004c024845d08fe121c35b8ab9156628a434d8afd1a62254a0afc2cd00ea03e441383190836203c23c809b00ba)))) (q (q (ReplayFast.packedGroup 6 0x3cc30d807d0eea44e406381190409031e0af81d500ea01e416683191f361cec079861b00fa1dd489c8017018e03e4166831901e6444c30d40c788fe004c037815f00ea01e416683191f361cec39b80f30c36012403e8775227220242428017018e07c409181411ffe438c7ad89bb1366269c1c88cec8233057c0ea807500f20b3418c8f9b0e7603cc30d807d0eea44e44048013002e0fcc08c87db243206ec06381e1028207420f0c0750eea0fcc3ed82cd0632012423f81f5056236941c3830c8377037c0dd81d70a9106ee10381768233057c03a8079059a0c647cd873b0e6e03cc30d807d0eea44e440480170b72046407c801703ae064c86f41198b32005c06381bb0282064c08c41bb937626cc4d7837119da0cfc8d3415f8092032a09dc10302ed03ce024807502e604ec0af407d809201d427d8bb480f3012403e8079019706fc5354079809203cc30d807d09f601d403c80bfa06a10bc04380811976389c6d88bb5011501e603a80bf009203cc30d807d09f6032c0dd8bb5053a01e452b80e589b2297203cc04901e6186c03e84fb00ea2ed407280790ef6197c544925103e632041f6825721e106f6024811d05de0782065c04901e6186c03e84fb01ca06cc03a83cd074206240658bb503770f5c18c418980ea1cdc397873b1486292452382ef19d9032e1d08075017e01f4079861b00921ec43ba88390196020c20482ef148d032e079861b009201f403a80790f621dd441c83a1079a03940d980cb019b291ca8280e1132a028461f40cb817e0e8403c8075002613640de8a40817f0124079861b00fa13ec03a8487003208bc18c8bb5017e1cec0dd40bf80fa08bc02480f30c3613ec03a8319206a2ed407281b300f200645dc80cb0e5e1824544822d017e280a065c22f0092186c27d8075063240d45dc8bb5003220e47cd8737045a026c05f8a0f017a0f4467640bf876a06245238667148502f6501865f1385026e52483b5142d01f6079861b01ca01e403a8487086a006421881a5103a202c03e80bd019a471c04d80bf019609ba170c0bb035b485c3ac80ed8e3e28f2065c04900ea1214219801308fe197c0f985c3206a02ec06b81ad076a29245268a3d138e03b451f40bf809201d42428433002611fc71d865f03e6170c05d80d705ca06b204dc1b3009201d439d950506f64bfc05f81f3175e088c32f80a104d20b84065870301350b8681a82e114be33b452c42e187462e0c50b8a0906de1514a64426987a60f3453140cb83660b9416d8a17141225fc4ff93e1047648bc0658360835b285c50d8a091386282c076c37116dd03367e980e4817b01d421a842f035a01d403c867f053a080c03e80f30c36202c40e80e50366121c00c80bd190208ac54487b104e21d9c23880bf019a2b2456c89f9046a0f4c17493b6819b0dc406680ed273a255412a8881159a4fec4fe40ed86e22b144f98a9304aa2e6205fc0bf01d909561e9894d12b225a48ba87c10167102c17480b2819b0dc44f88aad05d2340205ec0750cfe0a74101807d01e6186c405881d086a10c48e393a9017a2ad455c8aad14822abc1b8939d1e6a25341d0892114ae2ea41328a28817b01d49d484350862471c03c867f053a080c139807d01e6186c405881d01ca06cc024848508fe03343bd839f1512099489c81f30b861c6405e825314622b2456c89db05b61a7c2d1905284a7004c23f8433090a170c06b83710eb225344ac896922ea09541298d351469094e1b883d30b3a094c3e18a950d3e289212acd35144d094e2ce8b6f0f86275c34f89c4819b06cc1298371019a290c52c8ac507424f6c8b094a884a7292456c8a5f06ca0e849ed810da55e16c2066c1b306e21c740668acd148a296c1d0836327b5033638e837103661e1c21785f7273a25344aa894f12b225a448e889322ea18441df810d146e519405080cd126a294c5a58984821b10a41e6840b080e0e844bb8a4d0ee6526c3df85a10b364efa03ec0f30c3601d4405881d00f2012421a843114e629dc03e867f053a080c1298a6d04aa471c9d48a6f1472485c4a6894f124222a44498ba928ca2884050826502ea293c08683d90ee60e5a12ac04914da080c30d8075103a29cc2438019190227a45448375299e09c44aa847111024fec537425380ea10d421781ad8e6e50b203ec1a501e6186c0728075035a1e6c03e41ad81e6186c0d68075090e00640ddca8904dd06b60248a0500ea006439b873b0f4229b451c822d0312385c7fb820b04fa380a079c04900ea121c00c87dd01e63ddc0af9193037505ee243801900ea01247bb81bb02bf35845358a730ffe29c2079c7dd009201d439780f3252a45dc0b940f380ea1f7402480f30106091c8c9815e81e701d439783191f3603ca0afc04904aa27a2079c0750e5e012408587dd002603cc535817b008903ce397843508660c6438b877b0fba14bc1299193291e40d46be83b51772280a072c04900ea057c07281ad034a3e6c0798f7684a74a5400c919327f1091e16d82e922b2278a0f4c013066e01120d6c04900ea084c7cd8173835a14bc53540e582be01d421a843301ca0c5c12340e580f205cc086861b01ca012403a84852a2e07a440e880b14e6297c56c83cd0ee60e5c455896b0f821664257823381be2a9a0f4c21303d108be17282ef142907a6024861b09f6) (q (ReplayFast.packedGroup 6 0x4a44a6895912d245d4203810d074229343e094970b3216744e380df147d043653187c10b32168c2ce81a3139103e607c80750176035c3bd82690ece186c03e81d508f201dc02f8bdf025e0d9408c81bd05de0e8456a810d080d04661b2807508f2017c5ef826903aa10d4218815f08160e8445c8a5d14c625a408c87be825f291c4c1813b05de527a07cc0750176035c3bd82690ece186c03e81d508f201dc02f8049025e2f7c08e815f01f2260c50e813b06de478469a40f984d20d941d080f923c205020afc07508f2017c5ef842f20f640d426c9119168e4b2455f414194ba298c01f8a1e827704ec523412f80ea035c3bd82690df602ec0ea807715c6034c07c88bd12a204a63ac92170e3a04bc52140f9880e34d450e83a1143d035e05d861b00fa01d423c807700be01746a187b10e321cbc06b8ae303aa03e41328269081622f44a8875901a503e6571812901f222f2094c40b1a6a0f4c51a40f995c625444308759153229244cb80a91a89035e30d807d0092494421a843105b60ba406b8471238e278a06bc61b00fa012403a847900ee017c02e9251059a02ec6a186e10102005c06281d5090e11fc35d826501ad034e52480d314bd035e06b808b01f23b3c52983a11479035e21790850b96035a07cc08b1721035e21780131f9a422c9d88ed88177186c03e80d7017501f603a847900ee017c32e867f06a201f206bc61b0092035c07c883882331a4c34b90d714b503e62a1818281af075403a847900ee017c02e8bdf01ae03e40698a4881f31dec134870f0e0607541b882e1129a25644b491751a6a102c20382e901f1035e03a847900ee017c5ef877b04d21d9c0ea84350866004c23f843114be28dc5318371242e253412a8969238e1f042cc859d01ae295205dc1d500ea11e403b805f00ba1214009847f0f621cbc05d8a4915b2034c52f865f04ca01bc2e189db146201a42d182db05163afa069c36515b20e849ed88b912d2526ca4b8599095e08cc4ed40bb8e3207541b88759129a25644b491751a6a02ec134840b080e0ba406987010df203e61d089e5149a2874a4b8bd5138d034e4f3804309aa294205dc37103aa01d423c807700ba02ec3ac895922ea34d402f84350862197c1328253138a471c86c82e913c5031e3b3811880f30edc19a407780ee01e40198249002645cc288407780ee031c03c80490026002c4f481d5006645cca894077818e01e40248075090e0064535807701a6176c0e589b10cbe541405d8a57148203844f8830104dd03860248a6b059a01d412480e109f201245358ab5036e4e1c48b40e195221cb439b872f01c22ab2069c04914d6031c03c807501f2290406687190e6e1cbc55680d313e2038610480e081a70c0417d8a0d14520f3c06940e1956a0b348be835b05ee2832066c04914d60d940d282cd00ea10d42198f9b15720f4c06687170ef6295c1d08403117a225409480e10c363ddc94a81c913e22ab41048d3a825319fc33d8a0d219a2ab207cc0c7034a01e402480750e763e6c07c86db039a186a07cc0c700ea1cec0248a6b00f21ebc070c1a51f362ae41e982cd086a10bc3ee881d0c462ad46768aac819b29ac1668435085e1d340858ab50c360dc436d840b0c4622f45568951273901de0248a6b018e01e403a801308fe01bc4e981c107a203343bd80e10aee099417d80770e764ce4544407793e228340d286bd086a00642198a41044e055406980770e321c5a070c0750ef6012453589d307a2070423f801300de10bc00c81f103e602eca828a9114821cb40698a0d06020bdc33f8d47045628a46228aac81a70d941668435085e0ed406940cd809229ac4e981c10199034e20188bd112a43341918aad04065422066c017090a04a40668ddb2a2e26c2066ca57009229ac4e983d100f20b3403a81f103e624d405d950501422a44520872d06ca0e845f68324818f005c242807500f20b3418c80f30c36012403e80c724a21dec066812908fe004c03780d31bb6545c4ce9513038226a2069c04903e207cc07f8934819b01d403c82cd063203cc30d804900fa031c928877b0ece034c0df8079018e0b3418c80f30c36012403e807524a21d9c3bd80d301ca01e4166842f063203cc30d807d086253fc03c80c7059a0c64079861b009201f403a92510ece1dec06981d504d220e41d283a10746038406689b881c301e406382cd063203cc30d804900fa01d492887670ef6034c0ea826901c2269407c898306de102c45c896902772934091c435086200fc3df8a1d0d261a5c86b8a4481f3075c09d40e180f2031c166831901e6186c024807d00ea13ec92887670ef6034c0ea826910720dfca47820301c254144d093a9133e0c345b3823110fd038603c82cd063203cc30d8049018e20e4a4780132435034e03a82cd063203cc30d8049107213ec03e8a6b15662ae452b826901a6046452080e1014203e41d289b12a0a30fc4c740f981f20cd208cc3a1122e03e683d88b90d825282069c04914d60b3418c8075002611fc0d985db03960e2c06989b124fa54147ff83a11481031e03c82cd063203cc30d804900ea004c23f88091f361cdc39d815f018e2ad45598a41155a0dc459f894d129e2564490889322ea433448b8a0d14ae0994038830d145234d4a6881b30bb62abc1c38576818f01d403c82cd0632) (ReplayFast.packedGroup 6 0xf6421a8431007e1efc1128a2080ef01240058075101a29dc4118a71090e11fc3a890ed14de1a5c6cf400b809201d400580b30c3601f440e807714e501f6024800b019501de024800b0166186c03e8a390e420dac03a80770f3a1e8c535856b090a10d4219847f08620694405871714ee1d4c3a8921f14d2039c5378d8501761d64226894d12ae29944b489150a72031c2ef889b149e070c32f89ca816702cc024800b00ea1f7406681a5017e3ddc53987751f364f8c8bf87390e7628845368a671472034c06b89e90412512206bc00b00921f7403a80cd034a02fc7bb8f9b086a1dd48bf8a6d0e7628e453993e3144202cc21891c714de08dc9f7894d1242250c34986dc81a729b4539843508620b3416b89e9238e29bc36f85f7046e1a4c65a93ee817f03343ee80be819b002c0248a7101e625941a840bf8092002c03a929503d102ce0058077009201d42438479086a11fc3d287a70c3606540858a731c1e48f2005c077009201d4243848508f210d4219847f0166042c05f83f9063203cc91e800b00ba163c39c8f9b0e2e3ddc3bd83db252a18241e080cd0bc5002e21a848700ee0124059810b08fe11e403a80bf07f60fe418c923d0fba018c005805f2262034c88c93750b81034e1fd83f90fba018c570828f0b8218347ce400b886a121c03b80490166042c23f847900ea02fc1fc8319247a03cc3ee80190026005c00580d31eee4f8c03882710cbe457c8718d6b043e200c2bb40d380ea006494a86708017002c21a848700ee0124059810b08fe11e403a80bf07f20c6491e87dd08660a74069817b18ea1cbc5e687171afa1dec1da8a02801710d42438077009202cc085847f08f201d405f83f9063248f407987dd0032002c2e080d3019a3ddc9f180d7060209aa06bc47f002601d49f1807100c6236412640cd886a121c03b80490166042c23f847900ea02fc1fd83f9063248f407984330e5e2f3438b8d7d0ef60e8447580cc81a7523c30a400b886a121c03b80490166042c23f847900ea02fc1fc8319247a1f7400c800b19023e6c3388f76801702cc05f83f90632002c07940bf8166012403b8075017e162c06985db080207540e09505063229044e980f30cbe40d452b80e1001627c2069c0bf01661f740318049021601dc03a848708f210d423f843101a603cc91e907b01ae40d406f8fbb17de37c488c8f9f0c1a170206fd07b0fba018c0828077090a01d42c593f31c5d035e059804900ea091c16d92951eee4f8c51488031461034e03b80750b16121418c821327e62d2205fc049017e084c0b781f4817f01d403b848508f2163c39c80490166004c7cd80f31eee4a548b240b380ee01d423c8435085e10cc30d87a30f3a1e9403e80bf1f361c5c059858b00ba034c07280d720f632f46b181051821035e242847f243e1d343a9856b01ae03e41db80df199213fc0a58cfe81f326ec4d289bf135e0dc4390859d02650396242847f243e1d4c6918d1701ae037c1db8147137d037e526859d147d035e52083b71361034e0e581d5136102fe03b80750f4a11048988212816701dc44d861b017e01f403a848508fe1d4c1af83590e9a1d3c90f80b314822a4455c8a9f156a0d9490b8b6f129a274c454865f03ae295c0d583a1043102ce30d874f0ea602fc03e80770ad601d40ea80d306e20b844ab8959122a45d42ef84d501ae2aac53d83d3008602ca06bc1d50b3a167c54689df0086197c4fe826905d2102a069c48508fe487c3a7874d06b21d4c00b8ad9154e034c2ce865f27461ecc69140bf817e02ee05d9418817f02ec03a80770f3a1e8c242843508661c5c18c8213059a0f5c9f980be817701242ed807700ea1e943ce8479086a10bc2c5805d03ea084c8da888d196234b468d845d1cfa2c1a03ec07500ee1e743d1843508660c5438b834d175e01f427f941880fb121423c9505235101de03a807d08f201dc02e950500be4ea42df407d809201f403a80bb14ee035c3d7880b0195035e024807d00ea11e403b805f038e29aa05dc04900fa11e403b805f00ea1ed405d867f02e6186c06f88388177012403e80bb149e28e453580750f5e1f74063896d12a2035c06fc04914d601d423c807700be2f7c0df40d7a42e29ca063c77307b21ed4a4b87c103f2272a05dc04914d601d423c807700be01742438485085e004c23f877b0cbe09946a3806f1396288453681c300d23a840ad90e314ee170c92493270b463b5c77c860d1d6501f603a847900ee017c02e80bb14820d9406b861b00fa2f7c4058ab515721c843ac894d12b222a48ba80c714ae197c13289d31452070469a40c7874216c203ec0d70c3601f41b2807515660bbc06f8a57079a0e849048ab50e5e20243d880c71571037e06b861b00fa01d423c807700ba01243bd865f24a2274c0e080de81af01d423c807700be1f748c980f315660bbc18c40bb80ea11e403b805f01761f743f88803100a464c56a9143159d02ee0ea807508f201dc02e861b00fa02ec3ba88091016350c3d880d706ca037c07283cd0742101c45e84d912a206b456740e580ea186c40580e481bf01d4405847900ee017c02e8487002611fc1c790e30cbe09940de939302b601bc924828b1e223e74190856481af01d40c483d1079a271c32f8a368177075403b80750176035c37d87670ef609a407c8ae301a6))) (q (ReplayFast.packedGroup 6 0x484539871d0e8a186c009853114ce149429f8a69130e011426e80cf03be128412491a7129a403c3dc87b7124217dc19d884480ef01240348a6d007e018c0058075085e10cc0098a650872299c2c291d30a0d01a602b8075086a51fa02bc03f00c6002c024807d00d229b402b853314ce10e45d940578092015c0348a3900fa29b403b803f00c6186c00580751ada29cc3ba90e706d601e44e58a67087229942928a6901a2469c2cc91a318961f5a034c07d00ee015c01f80630c36002c03a880105de0c64041877521ce3e6c03c872f1532292456089db08720c441b281c107a22a142928aa70e96034404d8157159202e451880bb00d2082c0598a168177292400c822d0167099452f83a105e640d2034c075007e018c18c8f9b0e5e2b0421c847f0026002c873806f00d216ec05940b9846e1a648c640b3958201d43ba803f08f20fc417987d500be285c98286671c2101a603a800b21ce00fc18c8f9b0e5e276c23f801300de3aa47ce806914620fc44be409b80ee00fc30d880100ea015c03e808305de0c647cd872f15822924640936113f1020e01f861b0fde018c00580491ada14cc0a9407d80ee00fc30d800b009201d4009873700fa0c647cd8d6d0a82540c022407d80ea1cdc0248435085e020c17782e70136281203bc03f0c36012403a8435085e29c403b8acf0fd62b5403e87371f360c64041822f01370884672407d809229c403a800b007e186c03b8acf0fd62b5487389d907a207043ba8057148e0d940318079152e04c45418525154a03448d393ef0b3225648af87d722ea29741f883a1023a100a03cc03f001601d439c85850f5901de01f8063001614cc05c8075001615044ca803f0a662a5c397874d00ae291c0248435085e10cca81808313ee0c641278717040605543428ae680af00fc30d804900ea0c5439d8f9b00ae29c456a87eb22d62b3a02bc0750e760c547cd803f0c36002c0248013162a35b201fc0750016208c03b80790e7602f418a803f01360dc423f8487101a18bc35887dd086a10a4219805707a601f420581cb039e02ec059871f0eb225344aa8969127e02fc34b87bf0f861b4c3b387730ee2134426980850e2e045466b865d0f624e2c68540bf8816032c063407d917a254403e40bd80f200fc03a800b1046012405f405780f200fc04d8371001601d440688230fba2b54177805700fa25648ba840b0396073c4df9505133501f603e809a80af01d403c873b062a00fc005880d08f210d421983d1079e09a44ef8a350ef6197c132871700ba26fc50d8057077632f203cc09b007e002c03a880d10461f7405e8ad5149a0bbc90b895922ea245c53180cd07a2277c32f89bf039601e2066d21712b245d448b8a6306e2482420583b7038226fc32f89de817b01d40058823007e02f411781bd0ee60f4c04d87dd05de291c1d083931a9e22b205ec03f07a6026c3ee80d3019a10ec05e40c7818e297205ec03f07a6026c1b8800b00ea208c3ee80bd14ba031c9c3840a818f072c0e089b90cbe276205ec09b007e0f4c1b880750016208c23f8487101a01dc31786b10fba11e434b87bf242e4824378894d12b20edc18c892122ea18cc2058235046e073c0e08085017a01744bc899f133a268c66b8bd4817b00fc1da800b00ea02f406b80c70a7e261206bc65f04ca2712066c03f01360dc40058075101a208c3ee8a37019a04ec374875912b245d420581cb0382269432f89c6819b0dc44b6897312a245d406640d3807e0f4c04d800b00ea208c3ee877301ae291c069812281af0dc41d0920881a70dc44b6897312a245d448b80cd8816073c4c187590a6a03b204dc077007e002c03a880d103e208c3ee8acf15b20bbc34b83d3019a292404d8a5f0ee6528c48b409b807e002c03a881f019a29241b2880d15b20f4c03b8823159e1a5c177847f090e18bc35887dd086a10cc00983170ef6026c1328071146208dc06987170e6e2b04a68892922ea222c205807f0551034e21784310ea635746bf8d91154e113414585bb19ad026e3bd831714920d941e987dd086a10cc04d8a17080a22f444a90cd15821cdc6b78716819b002c03a880d103e2b6403b8823159e1a5c01f82ef08fe121c31786b10fba012421a8433062a1cec0668a5f0ef61c5c1a68d5d29e252d2066c3d30ee61efc4b99175019a0db41b789f9132e4ea4a828a1713760e8c6a54077801601d4406881f104601dc17f8ac8819b101420583a5039e26eca82899680ef002c03a880d104601dc17f8ac68197101420583a5039e26e4a828994818f0e8426b8a50817f020c9d4822e8177038c29a89788167012403a832d2a0a06a203ec03f06e201f203bc03f06e2002c03a880d10461f7417f8acd05de0f4c03b8a4500fa25648ba840b0396073c4da9505132501f63ee875c80ef0dc490b920912b20edc1d09175136a296c205865f0382275a01fc0490fba01d4005882314e2203453b8077103e29cc03e8435086602cc38b877b149e00fc4b689510f3a121423c8017242e28e43488a6701c601744d481270be6376a059c049001601d44068a77103e29cc4118a710fba1ce439b873b14ce29b451c8b3f129a25544908969123a00fc52780b314de53445108265140a082c87040b3801601d4411880d05fd01f618a83171472293c1b58721007e4f5c4b6403f8ee6) (q (ReplayFast.packedGroup 6 0x5ee27981f482e703ec447927082df0b3c602415f801647c20abc08b1df505563d294d5109d04ce099905907f640d20a9c7a72651043e367810e81eb145c07a41479d5a00cc7fc41459d6e346480b41418506189209dc0190c4a40d2099c3f7259904c6162826a825f09d4190878f0791031623380c48207215485640c58a06040c8fd804d25b2088c062400b80160d0206ec00b01b9036e00580da8253002c9d04127801616b2091c00b043904860059540823b002c99b411980161dda08ac00b2799043600593a68217002c90040f98016122a079c00b042d006e005801a81e3119c99840ed9fda3f9a075c00b005607ec14891472a7a3502073d46f1a4d02f605e80e70066544a073c0bd1bf6021c7d940c788a637bc0408daa817b039c95b80bd1f8e039c14c8fdb04263eec0638fa322324ba414a86f5095604ac22e8fd501e202d478a40c7817a039c0638d3d1fa9031e05e80e705323f6c3068493018e3c540a784eb237e039426b866c818f02f407382991fb61834249828b257655fc0958f5b01ca135c26a8082817b039c95b80e7042603ac14592bb11a604ac25580bd0dea117405a8fc11fc63c6c0788fcc816b07ec469847d05160a64abf80c7016902f60758fcd01ce234c2558477257604ac14580bd08be03b4079957f01f2124c78b8fa506420a0c30691051e0a07dc96b8fe481e7039c05e88d308ee12ac076845f08fa4aec095828b01e603e6072800081e7117c7d2828329ce3c144628fe511a24ed415884bd21c618bc35d40ed88be124c25b80511f7a0004a73860d119a231446485c511a223942b684bd1f8a18bc6d280ed0d7a41f45cd84da81e31e4424984eb004a4c544658859221619542c0860509b219b2076c6d91b4903ae07382991fdd03963c8828301c9039e07380bd817a3a82073c0811f65039633a84d919d502d600592bd051e42640fd805f2a7a11f48a092f507d21bec38592730c4602d2071cbc12581038622f8af481af13ac2bd40d382065532066c6cf04fa1e4457240c78e064bd205fc78304dd02f62b19235018e033405f8fad1f76034c36792b90256447413980bd0f22119c57240bf819a128c21680cd223a4ae40958273018e124c05f80d71f5e40d43c892a3125624c4609910b1eb64dfc59294e11f61035e06380cd017e1b0495c812b09263f7406b937f1fc63f046a687911262442c7f480df8aa2172c2be40d7885a447413984931eb6014c7f18553277e1e447e040bfa57204ac88e827309263edc7f28fc50d9e1e4405f937f1fd615442e58ae50afa117488588e724d9034e2518fd4819b031c32e808b1f99032e00584ab00be13242ac94412489031e9938fee817f4ae425392cf02e102f62a985511eb64dfc7eb40bb8ca22e3205cc75117f902ce0a8926681571e44249867308d2099a053c74106f60cc204dc23f22c5020e3c88c4080fb04e44834079aabe067a03bc087010a2de47d540758e62140422340698ec649ca031c01d026a016202bc07b1d75012603d8ec0807f09f4802401985062e3a00bc2831e09004e22f906a801701dc02b81a5007e186c005804900ea005c009853d0a6214fc54c87eb153a439c9f184f11f36273c51287370e7647a45498a3d0bd207ac8af8d4914a628245dc91d68027002c00991eb002e01dc02b803f0c36002c03a801915321fac54e90e727c613c404189cf144a026c2a540198496002a00bc4e500ee00fc031861b001601e403e854100d2005c27687eb150a10e4560401780f201d4005807d0a8201dc02b81a50032004c00b90e727c63e6c38c873b014e2a144e68a23028a28ec1b883d105b6079407883b70371029e005805709e201d49f190e709ca00fc031807d00d201dc21c81871456026e08391e880d301d439b8068810700fc0058075086610c43ba91bc80fb334c03cc077001614f4292853f00f20dbc1b8899680f301dc02b803f0c36002c03a807900fa1cdc0418ac113222a8418881cf0fd60714562885d21ce4f8c4ea8a2b181a32dc55d407d80ee015c01f861b00ea10d4217807d0fd651dc56040838e6e1cec521407d80ae069403a8f9b00d22b1203cc72900ee015c005807500f201f405580a912f2265c6a4875b12fe253c44990cc80fb01e405087290c0a015c0058075003201f452489970e76029c4dd8d49175e0ccc1bd822880fb01dc02b81a5007e186c03a87eb0eb6255c420807d01062aac2908a3e810701dc0e78b4480fb015c0d28075130614844cd40798e5201dc02b81a500ea01e403e875b12ae210404d8f9b0e7628fc0418982813700fc30d80770fd62aac4cd8083839e48ea03ec07700ae069401f800b00ea292455389970e76073c0678f9b01d62b6442e885f10820f4c8a591a1117e250419c90370b32276c2b585f503b626ec8c98a1705ca51ea03cc07700ae00fc03a831d00f22a9c4cb81cf019e2d6c10581dd142e27e433f917080f31ca403b8057007e186c00580750eb6253c4ab889323422104866923f07f60edc03c89af1a92282a03cc057007e01d426181c50ad6464c4bf407780ae00fc031800b009201d40908a7300ee1c6439c87370e76299c5368a3908720dac53285250a7e1d6c5348987129e033c05491a1234e32ac2618599036615ac2fa40778092015c0d280751f3629dc0348a6d00ee012402b803f0016) (ReplayFast.packedGroup 6 0x1f741668319007a089c121822d00f63bda116c5d10b76135c116928e8487090c03d8ed684871f7425482270ba2382c118c6c5045b1ee478642278efa1f4c8d18da6828f051c72981471c96015c3ee82cd063200f40a38e5d0f72174436287dd1c5e333c3c7828d044e4c2ca559376844f3254652822703ce13cc1018b88844f3004187822718b9051e03d8ef700f61f741668319007a051c777800104363b3a0a3c07b03ca051c20b8ec7003e0a048864227876a4bfc61d421b850248e20a3c14700f6381a0ebc07516d5048e94681d68203015c0848101048a1f641aa834704c24aa2080c05705ae0b4c299853d088500f601e8057020241c4148914707d2221c165924726da0d24017873f02460bf404b832e82df32545d585a518f90556271826502aa200c3f88ca282ab09942718c5d0fd23162080c15502020a5c93f415582aa08b401e4155807a187c23a90708097175c2e89082807b00f4254865105221a3201ed125009600f4819805729f6451a01ed28d00960a5c344803d0c4201ac03d8204807b103c20a823104b600f2025c2910095042636886c520ad012e02b868900964c2c310861f2679012e92b804b00ae091482c8155021209b20aad2570096091482c805722e609b412183428213086c443404b8d12187c8db810905b6015c344861f236e0d1c3ec83492a0645ac16582270022012c29e8155049605bc131903485af1f643e983470df646da154c4770905092e154824b05ad05561369058807b00f4960403f859a00fa05dc291017504862f681548167127405940eb824203aa03ec02500f90aa63fc82a883d312740f441fd8aba07f205fc489017d0bfe09092e284a7131412941538952054a03ac46700e90bf639d93ac85f312a491e42f78bce3222041c49d01050bd624e866c85df1b0441f42ed80ae3d9a175c05726650ba63ee94ae8193124406442e78e8a2da213dc3691671018625580608363127c9a040dd81ba06c2021c4230702010c13d425d8bde0b82116d07121d208b2086c25d24e60432171c5430ec64b02170c1070a99092ea9c83f9056e316c8af87e318b905be170816f04950b865fd8be90fca2fe2168ce431c8215448ea416f85a205ba15bc3f9056d0b76043905885b72dac16d40db81b6146a07bce450b7641fa076c2dd01d900f607b803d28da43c2167cc91059e324a16ec5dd1fda17447f042dbaa060c3a16bc5d70ba2412a163cb250ba60b1a169cc9519261f94627403980724e541b042cf8fbe3252162d28d018d0b060058174856f30f461183ad18b5080ea7782031baa053c72542af982a0abc64b880118a50abe3fd87f90fe63142154c8050fda318a13dc1ed266a07d213bd0590102021c6e0426f87f2313a136c26d05ce0b941698c0684db09b45ed82db17d509b617782dd17ad09ae81a8081010e36c2063c0c708a602245914269983a30e41d08c48845b07ec148822c827b542c7c78f7d027a41d2133c3f307de1ada0f2c49503c904663418119231d0996271913519221fac627424598be2cdc65082450fe63182131c26304ca30d41da8c5284cb0f0c1de8c2084c72f845fc83b917d103b669c80ec84ab053c06b4253806e30c4292845a8497092c5e4424fa06a0c84735424d829e047a06fc49101bd092e5e887e517a509267fe827b0919035604280bc80df035422b806e848f1174a8d4057a46a015a06bc49701ad015e99380570a21090603f80851b6908fe03f80bc80af4c9c02b4235810239c20ebc10708ce0634954931d005e00b4130851b178d035e8df890301ad01ce0408db880af4a3403981d700ad08ce1408277206900ee23192e7253200ec880405780ae36d40408e1a80af021c02b4231998a01ec6734073a46a01ca06ac02b02860d2c06a82612581063623384f7088504c633e81e080e701cc5b8807305321442080c25b040d038e04b810103da53dc0c680e2823f13ac01282d480e708c4265864b058a047c91980730022063c0988681045108c622581d7045503d60cb80f4845f1be47bc422ba64e4d9a0c3c1871d7108a616288c32466438c9114225811202f20c3ce7f1d7a061c735412f84c604ba0dac4a906661d043d38594830306040da42238bde469460f80ff09fe1e949a1421f812e056499f421d89e607aa04cc605013210fc0138000843315a407c4217a18a1b14863420b850e09fc81a4209a07e022c76041bb88ba117c0dd420789fe33ba102c0332a46117c76c4203a03a053488141fd8f3a4d8a0fcc7470e9647520fbd3310a624b820f8c5f320f907be225891283d3154caca41e5891e124471a41e1894a07f20efcdb7094636ca0eec0331b7d060e25484ff2166060a0ebc6d705620a3493493b506160904207841b1b4a1acc26387810fad0756083931c83a3024409b80ae80db0a3403641cf80663aca0d0c2cd06a60682036c2b7100e0abc008807100da54040c7934c839b3bfc3628efc83970a341cd826c83933b6c9a5908c838f0b040e2c199034d070e0bc9226837f0ca46dc41bd82b64ba20ddd1b11db100fe00c803e8373154c06641b78aa62b920d6caff1d85045632b8114835751bc19980450df6004497a41a9a23a119c954822121b5068e2ec80bc833f00cc77741958cae0ac476641899b0245ca05dc1fb0175061e32c903483074d640f791f31be9))))) (q (q (q (ReplayFast.packedGroup 6 0x224712406d80c2015c084406180da174402b807100c21ee4067805d0fba03b625185f480c301b402e805726220182038c7dd00ae1b1414c8070819f1f7464a95852346033a036c28d00d903463ee80d080db1f7402e80ed094a01b4a9784a300ae046498b84cc81db1294a7c40d185a6033e16b82ae80e3397403d803303990186030808500f600cc75240619bfe01fc0ee405d819e03b43ee803700e203442ee805d0d8a0184097405d81a201c402e80570112414a076c0d10bba01c402e80370fba015c2fa80ed0d8a04ba076c5dd0fba414c368812e81a3033c038805d006e1f7402b8feb1f621b14068848d08460fe4076855f02c60a6c7d3816b1e3206d4a2940ed891a12b414980bb17d609d47d340d180e200dc02e8fb10fba03b42fa848d084609ba067c07100ba033c04280891c3d033e01b807100ba37e40438fb080e30a6402e80cf00e20214067c03700ba37e403d80331d3d01c603f80331b71017602e808900e212b402e86d10ba200dc3ee8057017a033c3dc80d1098a03e464a80610be903e63be87d30efe03e2068c0cf0f7200dc038805d0da20b343ee805701a20fe42b240d1859a108c25680d118b9033e01b805d019e4e3405e40cf80ae01ce0408ea480e3017401b8089010e37ea02ec03700ba01c40398147019e12a499240cf8fba015c7128def0f72033c063842302663174a558c19034d051e019829900e601c402e8037028e01fc6dd40cf8ba21f740674147851a1f7402b89530f7237c405e84a90cc62dec5be84651bda37140738242824b09cc346407180ba174401b87dd00ae17d4039807100660494097c4230266313a092c5d10fba015c7db8b010f7212b464a80d18526198a067cc9504c61f641f981c1175501c62e887dd00e21ee464a82630fb24c2c3e991a307e6310c3bf8c9317560e9c0e0903517563a5c0c08299019d01c603880d080e700dc02e805700e600cc08440738d8a01cc068c1af1d8901ce36280718532254a02ec03700aa01740198b0080bb01c401b805d00e6021402a80c7017a1ee425480550fba3ffc03d828d00ae051c1408b7b1d25017602a8037018e0174362803700ae2bea038c5d1006e1f7402b85f500e21ee43628c9504c61f6498587d3234652ac1ab835507960fcc621870d0e16324c6078bab06260e9c06890cb017a146c32083ff02fe05f463e8c8d295a1d2c11b954e81a317443628c4319260e9c3dc8c9507e62eac3bf8055019e06040428e96819f545c0924071806e015c067803300e1033e01b807380ae02148174071810a3eda02ec4d70b7500de038803700e601747294073806e05a4039407180e60344a46803700ae033c0388e491cae04bca30905f1ba504be0c7948d08be258c721407180e600dc06880cf00e200cc0974071810e063c038896300da4114a02845f090251849598f2a825f021c82540cfa91a38dc04380ce81a300dc039805702d2066406893271c910346246816903b6123c0979327091a1e3c2eb84b5091e1b447c68de70aa615f488580d111ce374c12384da825f0fe472b90b11f2a347489285d70f1e04fc2a98f4b205204bc2be41dba64e38da0ccc073006e05a4993806d1c3d05a6043803320a1034607082f1125a390a067c033207901c602b803320a501760b493a4806f086c3dc80730fba015c2e886c5019e00dc03887d926161f4ca5583570796066438687672196146c2f7805c80e3076c01bc0730fba015c0e2803680bb1f741318c43181e2eac63e83f907fa0c4c150874b01a220f201bc05d019e086c36285d10f7201cc0d98c950056041c57c8071006e12b468e91b100be14c429280452afa31ec642827b187501c636285d10f72325422f8c730a7a14c42928ca318f632141bb8b4510ce25641e240378d8a1ee404385d1192a041c57c848f006e2b4c21581b3198639047068c7305a251845ec853d0a6203a43238649194631ec173885e806f12fc01b84c504a608b4038862f09b60a7c22e86a712c6115449c81790a1224342d5405d80e61f7402b81c500ba076e868821a80bb01cc3ee8057038a033c10d86c50ba21ee40398c95010e00ac0838af9044e12b468e91b100ba017c29e8531008a076c0f3957d194631ec5db8c5d18760fe45b642278d8a4a341668e35044e38cc46e88e903de1eea116c6a10c5e094a067c21b0ba21ee403987dd00ae033c0e286c51e19051e3318c00819f08b40a3821b00e61f7402b81c50d8a17443dc8c95046246c4083853d0a62149457c8ca318f632140678326838b1f64a5581c4846346c422e9461209908b60398033207d086e10d8057264e021c72e421b80ae415c0a3c03300e74c9c0a3821b045a01cc0a3821b010e08b61168ebe8437086c3ee814700ae174411886c50f72092c13583f90bde098e64a9585189d092e0a38e21028e0122096c12d1c05086e0a3821b04963afc0438db884970204116c07b1c3d086e11681470496098c10d80871b75086e6d78ebd043640d2131c081028e01ec710424b828e1f7432e8351007a092c75480871b59092e0a387dd0cba0d4401e808100f6380a118c2311d8a021c6df423180f60204712422d828e5022113ce351c4e522c70c4147a64e08b402b81470fba0b3418c803d09521f741138e530ba208c472e41838bde060a121c321187508b602b81470952) (ReplayFast.packedGroup 6 0x123c7b980eb000208cc10881b1273e211c42486050f0e236ca6e88e3055249b49138695242101b604380571c1a01b403886c91c96025e729926d11c6231cacc40719bb238c472b80711c9d01b67228e0d0be6015c45b8107036602040368e5d0d92392c72980a1091e10ac2e5855124da2bbc55881f911c623840748bd911fe231c46d88671b764dec31f8c8d0d3a332c09e80990b4e037c643850b0bf101b62f9810702b201b40f6818f195901c62e58551049901b67d4809702b217cc08380e31ef64cfa00dc071003601b482c809f01c23ed408c807f001a3b0a08cc07f0359038689880a7209e0c640d6904101c24a3482440e180ca172c2a8845f1ab617cc08381191eea03847978165213a016c7bd81f501b2025208cc1071ab6056c02d8f7b01b240d410f824d1e5d027e00d80711c46408400d807100f30c7c7118329281d01c608c84a300da0464038809f003600ec00680bd00fe124c88e8273257204ac2538ebd08ce3a6c96790db09ca39ac30292fd120a240443d8857051e40d47548023049e01e208cc01b013e3ecc03f8208813f01c400d9059014e01b400d9059013e01c2086c16501f6198402d409fa51a44c404f810d02fe40ea087c17d02e5043694691c90412014403285cb0aa24a34823903f1aae10b42bc82ef1e5a043482b409fa06a041c94691312392043c89882730506016c7fd816502b6172c04f410fa09a15442e58001206a1e4481f88d904aa19d4796812b027e3dec10f8f72814f4474147803b0be6041c9548467263a4e5c0178fbf01b501c600d905900da029c03884a3207d040e3a8845880e304640998e191bde40d470e85cf11fa236c48285c50aa2052416384b3018e00ac0568e1b020601c408784bb027626dc70180c502ed04ce229808500ee02b405e4119826638649468cb9023104ce0248329207d046618c81178be6119c08392a9263a4e5c017802d01b6483416f876303ea49cc1308191018a05d2053c01b011600d60248e208037029c00d8119006a2d44898893c806b006c01a955b0232029c037c0871c7100d608c801b014e0554015811722624e2c10980350112346c05e84c500dd045e3678119014e04cc043925f022d055608c801b014e0554898808902d7020474c41558232029ca04413384f209fc7034119810204cc00d808b011244c47504117884e24da00dc0a70036423c045801b01e7020477d40d9820e17cc7bd81ed03ea104c93992c101e603645e0401b814e01b408c816b0332006c0448fc88037020476a948d1efe155c029802b0d9e083c259815520ba422413e8645034e0a3c0fd9099257a284c00d838f0256237c0468116834f417413e8155211252347bf855700a61b3c10784b30dd6109c55e90f8833305ac05390fb0232069c0538198834f05ac05390fb010205ac053806d023205a69468169291a48d483f803f0b961b3c0dd926d11c623fc8f381a70d864b2496341a79f0607a48314169884e2f9c0b48ec683330a3c0fd92bd00be05940ad847d25ea062637d870b0c4618da0b1c28f04fa1e445fb816317fd05ae08c816b0116029c5ca8181a51a05fe0be808b02e70a3c0fd92bd00be056c23e92f526ae1bec385862303110436083912b02ca3f7c23b847d00b605cc330853101c642748f98267021a4b020bec28f03f6426495e865700be05940ad847725ea438c37d8c670c6d05ae0b5808b02df0204777416b96a601b4053842711b21b3c2e58c8703e205a636785cb190e1e4464e81638be61eba0aad48d0451036e2a780db0a99051e12889032629025610f933f0826025206dc4e101b504663678119014e01b409980871c7e38d46608e330b9615442168089281202f42f9814715620bfc0f782ef1c79051e70382790d9e17cc14e8bf68267022ca104119814e046404582c482334e34a0440a7814e0464040800d1df504be471926c814f046409780a722620892053c119025e01b409984a70d9e119c74d84f721b64b4c2ff80db044a129c23392d30e261c1486d8711001a4b3c74d8d15020e4aa498e92d9014e04a489e802d04c20d1c1c091f321560b7c83e87d704d231745d085a5189904ce0d48224825f00ec08c412380023d141909074823303b411280ed015a031a084c4370102077a076c3292841034623b8460816f0ca4a08403b894e1184a76911d253200ec869400d88ce436c74d911d257200ac329931d044244040068129016e4ffa01dc2210075026e8b1809b161101b60369050819f00645bf406d810201b4066cef70116422a036c08100da03341948ef8819b020403680cf22624ae468a812b091a03447768e890aa6119c06640d1865201b2067c081010e06fa036c06d0112256a036c08b00da02247e5406d815a0892030c0af10b615fa02ec05d0fba0184076806101a2017402b92f70bde1f7402b81e10652133408c406180ae1f7406891a300da01842e8805d019e447495c86850892436c29b81550846076428f816e819f015c2e8806d019e1ee4030805d00e20406078812281f3063430c81e081a301b403085d100ba1f7402b80f9084603b406840f98ba20184036805d00ae0404084403d80ba12943ee8057048a1f6407c81c506aa0d1c266803d04c24a62080c05d0fba07dc0808f6f255104263ee80cf01a21ed40eb82ce80e3031c05680bd010a)) (q (ReplayFast.packedGroup 6 0x7b407581fb058100f637c87070a0e506201bc037007e4c9c01e4037865200fc993803f008600dc9a5803d806a0124194803f009203c401f865d06a2015c02187dd00921294083846703c20634221861d263a4aa4017876526a609841a6834724ea221c1368685048a00f409384c10b6a0b82024c03f264e0122025c45f28c101260408087008600fc0718036807f00fc251804900e200fc02581a900f1012e0248071209e00fc02187dd08ce01e483d87af00961e3c26b806280e300fc251803f013a06a4038409d80861b44024803f00e202043ee87af20f60ca4031878f1de101c602480b7007d012601f8049035200fc251803f0652010c0248071020e4aa406291cf0d96124c710904d0f161f743d7820b15ee2ffc04e957d015230e2038c0ed007d012601f80430fba012489887af0d9601c481a878d00c5027e24980ab08d211cc6b384da80c700ec7c392b90fba119c954806321b6039ca8185e923ba091462d915f04d101c6021803f009244c495c812b1f0e3454083832908ce4c7495480e7005e01c2031c46721b61f749549503020e22342a68063048a2cc40f94071a1b61f74365911d04e61ebc9a982610e220d1c8558081056e3a0404f81b71d95018e95c81e3223a3a6c23392a90a0213dc9cb91551a220d3c1f0865a809300fc2518071007e0ca409680630032010c3658048819b061435293f501bd018e01f832900861b2c03887dd050a01ec0318ebc80e300fc1948087285209e403840c1896e12cc6dc40498fba0304024407180861b34043803f09460ca43ee810900c71e2c024c29d01c100fe01f804920a9012e8009131209e1f7483d87af021a1e3c79780e7064230aa024c03f207e012c68c8049251a043a025c043007e012436591310fba01c481a403f807e423c01f808102ad00fe021804922621b4401f80cd05d21f743d781212696012c08f8062824344c436880811daa3b1c2eb8162823f0a3c95e8bff23ba0b9462d40cd8092060401f40638fba0ba43d78c92807f012402180630102047c8d8845d2262083c368934b019a31c447191e7007e0ba423581690dd5047e94686d12262083c3ee811f1daa3b4c2eb878b0962048426d88e323ce2f9c96d412188ba3ab48988ec70f5e0434073886f1e79018e68c808100c5027e3c5809e81333abc7708ec91ce2183404c4063823e4a34368811900c5047e13e82791d55018e89887dd023e1e2c3d78062823f3ac4675809f8f1a3b2a024c09f207e027c710809f1a320122070c7af17fd027e04f806e81831e2c3c68e2a813f3464a10409d829a1e2c95382a5109a11cc26f40718f5e1e34031c8d9084e3272021c06301c2010c0389059257204ac68a9131269606a408385e91d36119c954931d09ee436c446823d1f7e153404e865d06a2098426085b72235027683e80811dea3a440dc8f0280e3018c07080430bd606a404f809c808701c482c80e12262018c9a5928d020e17a49e080811dbe3bac77a8e91091e117c0218e7b00fa41f2021c5e9020e059484e81f5033a4654060800f25b2010c8b9407181c24c9c0384101891e047a038c0e100c617ac08393c1251a44c49a58599041e01c40808119030e048495082c9023e07247698ed51d063b1c76e842d1ec9048603187cb098e4d2c070928d226201c40808119041e17ac08393c10b32047c0e48ec70d9e3b543c8817d0cae109c5f386b11936495464e411f9dde04767458e7500fa3b3a08cc1bb1dc9040603180e100e217ac08393c1251a020481f91c92262083c8268f731e5a01f481a40e181c23884031934b00f6038476040e3a69636ea070c0632696508205dc0fb08ce140c20680c525b20ae204ed1310139027e256805f224a041c0f0846725524b6434281291f7e480c130409d820e119c954931d21b608f47df8261227a480a04cc4eb05ea46fa038c1070bd64274695912b226603d40b2810d033a11dc23e922103ea3dec90692c1047608e413890e3269a4fac834883080db172c2a8845f023d018e00d93270036018c19482770be60402031c0631cbe0b74031c06300360264710805700da12a43d28071283501b602b8b7d00da506a04cc01b0cba018c1a88465020e17cc4468057092a021c04e84a90f4a088c09094fd00e2181404c84e509ea13f4327868d04e6027c81e8f271d724d547b6409f965604d48e7409d80ae2df4036804881331e942548465111a16342a784810ab61d7ca3c85fb023901c6232932318624454604406d88ca00c4262932312c630c4a23818f02860af4384950d02ea3dea031c06305ba397a031c01b00c640fc037806380ae01b403891c91c4219741a881210c0a17cc25487a529fa4694247842b078e231446784cf013241447b98f2d200e018c3218124813340d4798809d0176400a038c0570cba0d4409085f309521e94a7e91a5116e021c7068e5d1c8a394c003c6c90c0a123c6f48e2f1baa01ac2ab8091026e0094000843f04ea0c8446288c9220a43bc46888e5000e044c26d859f289d01b60368e2100da01c482391c900f6413481a848f0cba0d4404c8d531e563afca98807d00560a041248f71228e49640fd815e81334984796407180da411c8e485f300ae22dc03d904d20a2008481a81070b9605442a882d509ca506482b8c65206a00840a885cb0aa20b5427292a5009e) (q (ReplayFast.packedGroup 6 0x72a00ec003003a4c9c063401d80ce02f4042800300320a646dd401980ce08fa001c00300f23bf403380bd00f6002c95b8e5c8007019c03c80bd00063bec005807b256e396a001c06700f202f400582b300063454253937d08ce04445cb92d3099a0862001c03700ce01e405e800b000636ec5a0804f085a0acc2338b971d9e00640a882d9003e073a001cdb51d92013c3c88019050e0544001801d25460b64738892b1dc644cc6098e84806f019c03c80bd00164adc01b807b00ce01e405e800b16820acc04a85c9012f041c23381d5111a4e5c088929f23be0ab485183eb04e1025602886c10c8a12d424880011c5e050449585c529ba23a472984db08ba2e5a01bc06700f202f400592b700f6019c03c80bd00162d0421b80bd0566025c66286c1096a124401b8e290f22050449885c5221623a40f484db1bc611740c58dcf029e037c04a40978b96390c6478095972e390a03cc1b316e24adc0d9851080e31b247d9406788c64b9c0338da321a60342034c62726a218ea033c03108c63cda01dc0ad0076031a00ac5ef02ce451427f80ff018607b4864801507ca0372024c049073235ac00a85e503263d7c0ae855928e24cbc15590f106c21054a4e4063850633aa026c28d08361b6c2f984fb06160aac15690f1009a4a140f9405d8db61e9401f40598bae322a026c349069617cc3b1804c80a74a74a7a9246809b1b6c64f40498326483a023c07f1fc501163a9810280871af4729805d1cbd006e35e86cb003500fe3288d92806f4adc704403582720332015c791029e0a0c04f40258db2397a010cee900ae3b9a00cc6c12485004e3c884970c1a4e6c00988cd08e65552009c49700ce4e6a005c007262e002c00380370dc2004c098911c8017001c25180370086015c00381a5020e119c2f980190f96131c00581a921b6011c04d8111227a10643b192050d75006601b80430be6041c0038467111a06940538116802700dc0038043034a002e23381070be6223425181d5272e02ec017802d241a0b7c0fa81750326064403480da800f002c003903e80170064993800b271a004a005c0071c4200dc02180072392004c9a5848f0032002c3d291a500423cb48288037034a001c009801900861e942f984a929fa40d40a581070056011412b92591aae3dcc8ff8557244e41c41489515071e181493c8869078d00860038013269641440039035006e010c2f980190f4a12a48d28f2d00260004a7e82810ac23dcc24081c322f5002e01b80430be6041c00391c9206a0064009802b034a008492c804504ae002c6a8803e8017041c015804504ae496481a934b004a00d46a98f2b23fe196416f81fb00163dc201ac5510b96093479640258056011412b905f01d60d7c0264021806e001c8e4801326961af4000904d05020084247815100b24144424812e803301c4009c0070026009470c9327000e004c0128e1900a644c481d8eb9006e010c35e86e1003224ac2e290ef11a223a4936903d251a01244a490391e4e3db415d86a50a1205e44514019a06a41043c886bd00c63fe400c82a308d5004e01a9327002500d60128007006a44c47104035806e1b84009806300a6001c01b86bd006901be0738c2680a7001c94691c8806b40d40009055019e4132012c055002700d4003c007002644c40374007802601e4003808700490136015925903f6071c328829117ca4bd2012c08b22621944148806b05d5001e0098037034a01e4015934b2466071c003945b2646131415e8043012a1b82003c013010e44c471c80132262021c7178001002644c403c802b2466021c01b86e100861e948d28dd51cba0c8401b8013226201e40159233010e4d2c37080430f4a123c8d28dd5004a071c2f881071c1a12a4a7e88b7034a39146678e531bd2001c2ab8137012201340298c2f0c7e180caa38097106a10649a981d9220e4ffa04bc5370ebe4052029c5f110321f6c0f981fd02f213947c8404d80a64d2c2f891a5012e041c2b581b3009a30946158099185a0a9c34e811310e22fca04cc1070be24d2c40888190fb609740f9870d2245025e199948f06560de437d8c16809b039c026863f1851025608593070be21e942ae84190fb6419a03cc01322625082009c079264e004c038d583006d004e946801280c74af40b28070802743ac0b78079002612b4861912b00c6020408c406381020402009c079009200dc37080430d7a041c2f98095278201c424780630026020408e4095806e1af403c80490dc201c4031809501020264773401389d6182c81580130c1a0bd49cd409588be020498a88c911ca49b477b4063846a117c0408e6d1cee25747344049a25611ec23b816501f600dc02180630be6487c95e804880f301bc03c80871c9501e6a10938d010e383401b804328424d2c045805703ca1af404b85f3020e4d2c0d980a11bca417c31f8ff11cba394c35e926d11c2172c2a881f90fba10ac6658de9027a014c8038b8103a6191c27384e91236217c4a780e90eae2bb4578869d10222bca038d09924964af4161807080c700dc02186e1020e06940b2805b01b2018a023c047009a00bc130407182b606248554063809200dc02185f3020e195c0d2912b02ca427407a92211ef6067415f933f2582445c17640498be6059484e8f7b012a07d2021c6e700ae1b9201fd1ff05be) (ReplayFast.packedGroup 6 0x8c68c8511003a008ca00801b1ca6005c7068e4b16fa15442e58dd50406035a00bc01d00463464a00801b1ca60c6400184270182124c00091091192239426d8c7124da17247288e2b0836444c663801700c6393c3c382b10db238b441d92ab0616315c3e687c508124a1c8558c1c8037008ca008d19003a007c00d80190a2217b40008003084e0054a0191131c5e37540ae91f306420cac26c8c32803f008c68c936700463464288802b0046500400184271a3200742f7801f08ba1354962819b17e9007e00a81070006007c9de8e051b62372c232910900de2ba446280a5014643bc5b1894502ba377a00fc0150926007c3c68c7100c6238c6e388c72add007e00a800100c61e1c00f80251cbe3754a01911308360c841848c368057007472940238046014c9c682cd001600aa029c2cd00160892011c01d004601d201ac25b037a019c8b94023800640fc02980350066008a01ac003000e01648309085006a017c7c040358f22000c00380331db200d498d8f3c80bf056c95d40598006422a029c0031a7a40fa027c1f502ba013a01dc28b29e500de97482950de900ae044800302d5007600e802b005b022c0058b708057007428a800b017a000c044903e803b00dc04b801d005a000c7a9802b0a2a4ba414a8095017a068c03f80330dea117473a80530f2231aa015c515012a00ac05e402d803a025c01980370a2a00b401d80bd034600040068053806600f603f8ece801b1e4414181490cea117c006403b8006109c46c82cd06322e5c08385e908ba4f04000803b0516017c968847708f611f4910803d25261ebc02c907c807b041c1668319172e106c88987cf032e235c4ba801124e60b8c1c68c6d066500ee95d802f82560392016c515059a00dc016802b80fe067a00ec097006e007401580330a2a025405e8079017a4ba414a825b00061e44017957f213200ec0ff80530236494c56f402fa5d20b3418c8003016a05c2015c03300063b5403f80951f91007604b8033006e026400e80238006549c76c401d820e17a4011912b02ca0072011c02f020e17a49e080330a2a026c1668319172e117400180231e7a00ac830402f8bd20b3418c8b9700061af436086cb2122424c01787cb0836496a015c4930006136c01588e31ec223fc0f4402380063cf400190610bae041c2f493c1059a0c645cb845d0a2a00cc001802309ca00f4a47832b06661cec2a484150a12428c0bc952d106a420476f8f85057621b4352403d8006041c2f4803d059a0c64849841b222606740cb88d724e625d4aa140238f22000c249814f00023e0401183210aa60244030409b800612c425b8ed28133000c2138097059a0c6401980371ae63b54375807f1f9200b40189281013203ec0b288d704390266001901120ba0a0c79d832b06420a2c5f1409780ea00cc01b8003012e0e747ff87910a2a02f40d182410292117c0728c6b12be3d4c58f40978a2a025c03a8003059a0c6404c8b970bd211749de9183013502762f48107059a0c64001803d23be428c94481f4813700dc00193f1032a500421387af0032322c03185d71c29026604b81b3059a4fc4016409780ea0b3418c8b9708ba007c04ac5e9000607ec7a9804f03fe064c8514075800638e2039c193222500de01b80950956045201bc03700ea025404b80990116026c044807281373edc03f831a8133000c7e880892085025eaad8097011612ac02f82730a2a000c05e808900fe3aec75485271e09025e00180971f5602040658e98812f000c044807f01963ae204ac03700ea025404580c6812b000c6f98003018e02240b04075806e01d203cc00300fe3b1a03acd3d02d900de28a8036803f007c00040378006001c01b825b22e6003c6b580678022013e12d80030d7e0a24029870b0bfa4bd201dc25b0d7e0a2493b9246806f000c00382cd036615ac016c003017a001c01686c10d96136426b80370076065485c403b8bca44c42ac8003000e537c2138019005e31a201bd0b722623972016c0bd005a00dc0008e4b0006001c2639085007641d4a998ceb0f1a1e1c24c90b8807709cc02f805b08fa19ba01bd1310002000c0038e39122606549de819b166a397a017c41b05ed00b605e8319005a00040019085216e41d4a998016805b000c0038b970002117489880031c72007e72e819b1e090076910817a80070074005803b003a002c05e8089003e48d4001401f803e0074760401f80fe0074005803b017900760018057006600dc00f804f003a4f2200fc03700aa00cc00f93170a21007e0168003006e01ec24a803327e2552c767800100f205443c8801f109a442c06f8ef7032a3bfc36585d716c211cc059402d806e03540278003056600cc02b84670946041c0ea92c50c0e33a49cb802d04be4a7c8ef82b5012e49a491485f306020fb477a87af005e0912027c07b006f4adc0199417003b4a345a0801c805f01d43b2401d80060acc02b82b1020e119c0ea92c5012e2e5c9cb802f0be649a4914830122be34fc359847722c6111200cc6cb1cbd003603f8ee48007128c0018033001a019c0018033001602f40448b008007000c777807b0006006400592b71c95000e001801d009e002c99d865d06a233c401b40799d9e4a2c000404f803a002c001933b00f64c4432e8351199e00de146865125e2078407c81a1055a)))) (q (q (ReplayFast.packedGroup 5 0x34726907b002a02840a7806d013a3952004c25b020e17bc1038018800b0074006907b003e009494680210046000400280090d7a00341a8912b021a0594968800f08ee500c1798041042e02e400b4009801a3d32002c015004e00348158d19091e0c8498a84eb029e01f405888cd118a232c43d88d110b202bc0468009000a024c047802b06e603bc42e914b09b2093423685510a1a00b42278f3f03264282012c00d1fdd0086006907b002a3464247928d2056008c012802f007a00ec47184db096a12c425b802080770054013928d00460034815810720f6123c43588c7087a3d346ce84e502ca00ec27980d3018607ac2f48f97011a05e485d813f26c900f6083800d0b923d3401dc10d02ca4b4410a800e805f0054013800d251a40ac68c848f064213ac0a7931500fa02c446688c51196232443d88d110b2442c47280af019249b404680090126023c015837301de21748a5850d005a056c79f940303264302016cf8b05763a32015c027041a09cc7cb815b00b500969468023001a0054815810720f6407c012931b1e490096001800d028a12dc00a848f029e006c03e806d0b923dac9e090268047003489890b4803f003472d401d801a002c7da401b891e47ba00bd281225603ec0b291db08fa13cc0f5933f04b2099c94d4015801a000c847400d801a021400680170036346400a8ea08037000c0828006802f003400180170066002c03b401780063b6400ac07b0019004e0408fb6801b00740118015005a346400b800d0026009488c84ab059a0c64001803708ba006c05a803a8037051c017400d802e34640068013807a3f02006cd19002e00ac69e8001002600ec00f801b00fe067c5be800c80773c6c03f8e7480270004009802f808e067a015c0171a3200967f4807f1ded007e2e9801b96fa02f200bc017006a44c4001842711b2006c83a85510b96007c98d8f38803f409406b401ba636000400f86cb251a006c0098f411ea2117c017940280371b2c35e91311ad2006c85c4013850613ac0a78012803f000414188d92262234c14592bb08fa056c08381ab17c6048c19085cb01063c3a007c0fb24e2476c298800f01fa4cfa00bd131092612348578017037a4b5401b8f931e92117403e4017891a44c48578001002e1af436086cb217a42fc00dc41b0075005e3c8806308be4a3484f4015804634649b380231a32144400b860708ba4a340118d19000600ac00a8dbb01ee425c02885791ea6375200ac017020e008c68c801d0bde005400cd21b002207fc027401780463464a1080231a324d9c00d80231a32005c72585110002006401194030256135c0728e2e802f) (q (ReplayFast.packedGroup 4 0x213c20d9113193220da008c00500ae019426685ef0006001c083800509521944146810b0abe02fc0089173002608bc2c1941880270014085855f0006001c14680bf0402157432885ef020e12a432e835105f24c8401f941505f64dda004c5150011003e9938004801b001402b8012801302f40028003000e0a6472280050006001c14c80571cba003c899800d0012123c002865d06a2000c0038b9708ba0a646678e4b1c5e04f46f48553051a0054a418e5e802b001432e83510006001c5cb81070db6444c9d7804111ad003e0068009091e001432e83510006001c5cb845d053212dc02b800f1c9e3764718801b00fa175c6f580731cc5003e0028003000e0a646ea848f000a19741a88003000e2e5c22e82991c9638bc025807d1cbe01cc6f4400d801200140a984a900ca060c32e83510006001c5cb845d053219441468049199e00047178dd51bd2009c190800f09ca4de4006879f23b2144c979400fa55a44fc0e8400d800a12a4001800700ba19741a88049051a19442f4810726f215248ec91af002245ca004c0050006001c14c8e38800b003400a8d1901e6001403f80151a32003477d4005802a3464002800d00f63bea002c01d000a002401b803508ca02f2004c00d003a001412d80031bfa2dec72391730012003c7a98dd6801f) (ReplayFast.packedGroup 3 0x964156927306c24c34a47817510a214dca354009800a000c003829900ae397435e86c5000a000c003828d053219741a88ccf25de397a000c00f002a00240008065018d00560048001000a0a646fd40018006001c000810708ca004e962939704b2097c0188465008a001432e835100ae1944146932f05f60ab401c897526121464034846e8023000c00380050cba0d4402b80128003000c00280070532015c72e8003000a001c14c801100ea38340008e45004e10ac0018005000e0a640f284b700a200a47298e4b17b2172c2a8926d0036238c4708dd5118e234446d843d08a2139434e92a50b5206146f440138db6))) (q (ReplayFast.packedGroup 2 0x4c9c63c8007800e001414c822a800f36ec000c07f00f600040328005224a4d9c0008005224a096c14b8b7b017a45cc0358d80800301fc03d8001000e00146fd829900e20032003c6bd00ca00140018007053200240218003000e17cc20d84fb0022500c8898005053219741a88057051a01349d7830b23e6) (q (ReplayFast.packedGroup 1 0x2c02000c0050002000c7608c6508ba0024000800500aa000c10280071dc9002600280550a21001e0838012800b0014166800b000e4e341124005800a) (ReplayFast.packedGroup 0 0x28087000a015400080330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37615 : (runProg 6 (evenMask 217) (s37615,get4 s37615 0) p37615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h40 h52 h66 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37615 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3282,Z7509,(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4320,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1626,Z5505,Z1626,Z1626⟩,⟨(R u121 Z2529 121),Z6945,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3512,Z7740,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1112,Z4572,Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z5825,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,(R Z7057 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u68 Z605 68),Z3745,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1240,Z5063,Z1240,Z1240⟩,⟨(R u108 Z2157 108),(R (R Z6218 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2934 121),Z7170,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,Z4068,Z733,Z733⟩,⟨(R u91 Z1425 91),Z5181,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2355,Z6578,Z2355,Z2355⟩,⟨(R u121 Z3144 121),(R (R Z7358 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3303,Z7537,(R u1 Z42 1)⟩,⟨Z922,Z4380,Z922,Z922⟩,⟨(R Z1655 u94 94),Z5601,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2586,(R (R Z6978 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨Z459,Z3575,Z7788,Z459⟩,⟨Z1155,Z4628,Z1155,Z1155⟩,⟨(R u37 Z1915 37),Z5869,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2827,(R (R Z7078 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z665 u69 69),Z3784,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1324,Z5085,Z1324,Z1324⟩,⟨(R u108 Z2252 108),Z6328,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),Z7205,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,⟨Z1501,Z5264,Z1501,Z1501⟩,⟨Z2390,Z6702,Z2390,Z2390⟩,⟨Z3195,Z7401,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3337,Z7649,(R u68 Z177 68)⟩,⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1737,Z5685,Z1737,Z1737⟩,⟨Z2646,Z7003,Z2646,Z2646⟩⟩,⟨⟨(R Z506 u66 66),Z3619,Z7847,(R Z506 u66 66)⟩,⟨(R u85 Z1188 85),Z4684,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1995 101),Z6064,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u40 Z2862 40),(R (R Z7114 u52 52) u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨(R u27 Z1374 27),Z5108,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2268 108),Z6390,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2982 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4192,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1517,Z5333,Z1517,Z1517⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3234,(R (R (R Z7440 u52 52) u94 94) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3434,(R (R (R Z7693 u52 52) u94 94) u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1037 u116 116),Z4508,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1846 108),Z5751,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2755,Z7034,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z558 91),Z3689,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1213 8),Z4980,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2093 121),Z6124,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7139,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z704,Z3874,Z704,Z704⟩,⟨(R u91 Z1393 91),Z5144,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z6494 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3094 108),Z7310,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z813,Z4256,Z813,Z813⟩,⟨(R u91 Z1580 91),Z5436,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2462 108),Z6922,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3266,Z7474,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R Z7516 u94 94),(R u1 Z15 1)⟩,⟨Z898,Z4336,Z898,Z898⟩,⟨Z1630,Z5550,Z1630,Z1630⟩,⟨Z2548,Z6950,Z2548,Z2548⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z3540,Z7757,(R u40 (R u8 Z373 8) 40)⟩,⟨(R u85 Z1122 85),Z4585,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1901 101),Z5840,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,Z7063,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z610 108),Z3750,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1250 u72 72),Z5067,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2170,Z6286,Z2170,Z2170⟩,⟨(R u121 Z2938 121),(R Z7177 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z748,Z4084,Z748,Z748⟩,⟨(R u91 Z1429 91),Z5189,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,(R (R Z6588 u52 52) u116 116),Z2371,Z2371⟩,⟨Z3160,Z7365,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3307,Z7559,(R u1 Z101 1)⟩,⟨(R Z932 u66 66),Z4396,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R Z2591 u116 116),(R Z6983 u94 94),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z475,Z3589,(R (R Z7793 u52 52) u116 116),Z475⟩,⟨Z1173,Z4644,Z1173,Z1173⟩,⟨(R u101 Z1939 101),Z6029,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,Z7083,Z2837,Z2837⟩⟩,⟨⟨(R Z670 u69 69),Z3792,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,Z5090,Z1347,Z1347⟩,⟨(R u108 Z2256 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2954 57),Z7232,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,⟨Z1505,Z5291,Z1505,Z1505⟩,⟨Z2406,Z6884,Z2406,Z2406⟩,⟨Z3205,(R (R Z7407 u52 52) u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3373,Z7657,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨(R Z1763 u66 66),Z5703,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u37 Z2714 37),Z7022,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z511 u66 66),Z3635,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1194,Z4700,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z6084,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u40 Z2869 40),(R Z7119 u94 94),(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨Z687,Z3841,Z687,Z687⟩,⟨(R u91 Z1380 91),Z5114,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),Z6454,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7283 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z789,Z4208,Z789,Z789⟩,⟨Z1526,Z5366,Z1526,Z1526⟩,⟨Z2435,Z6905,Z2435,Z2435⟩,⟨Z3241,Z7447,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3441,(R Z7700 u94 94),(R u8 Z308 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4524,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1873 37),Z5768,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2768,Z7039,Z2768,Z2768⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3694,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u8 Z1218 8),Z5015,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R u57 Z2915 57),Z7143,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z712,Z3881,Z712,Z712⟩,⟨(R u27 Z1397 27),Z5159,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R Z6512 u94 94),Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R (R Z7316 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z822,Z4272,Z822,Z822⟩,⟨(R u91 Z1590 91),Z5457,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2468 108),(R (R Z6928 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3270,(R (R Z7479 u52 52) u116 116),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,Z7525,(R u65 Z26 65)⟩,⟨Z907,Z4352,Z907,Z907⟩,⟨Z1641,Z5571,Z1641,Z1641⟩,⟨(R Z2563 u52 52),Z6956,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3563,(R (R Z7764 u52 52) u116 116),(R u1 Z411 1)⟩,⟨(R u85 Z1128 85),Z4596,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u40 (R u37 Z1907 37) 40),Z5847,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨Z2805,Z7067,Z2805,Z2805⟩⟩,⟨⟨Z639,Z3758,Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5072,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2195 u44 44),Z6302,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2942 121),Z7190,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z753,Z4100,Z753,Z753⟩,⟨Z1450,Z5194,Z1450,Z1450⟩,⟨Z2378,Z6596,Z2378,Z2378⟩,⟨Z3178,Z7386,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3311,(R Z7633 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z936,Z4412,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5623,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2613,(R Z6990 u94 94),Z2613,Z2613⟩⟩,⟨⟨Z485,Z3596,Z7835,Z485⟩,⟨(R u85 Z1178 85),Z4657,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z6044,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2853,Z7089,Z2853,Z2853⟩⟩,⟨⟨Z674,Z3814,Z674,Z674⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨(R u108 Z2260 108),Z6344,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2974 121),Z7236,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z776,Z4164,Z776,Z776⟩,⟨Z1509,Z5302,Z1509,Z1509⟩,⟨Z2416,(R Z6890 u94 94),Z2416,Z2416⟩,⟨(R Z3209 u94 94),Z7429,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3380,(R (R Z7678 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4476,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1788,Z5735,Z1788,Z1788⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7026,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3642,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,Z4716,Z1203,Z1203⟩,⟨(R u40 (R u8 Z2021 8) 40),Z6090,(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,⟨(R u40 Z2879 40),(R Z7126 u94 94),(R u40 Z2879 40),(R u40 Z2879 40)⟩⟩,⟨⟨Z691,Z3860,Z691,Z691⟩,⟨(R u91 Z1384 91),Z5129,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6472,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7289 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4224,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u40 Z2443 40),Z6911,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3251,Z7451,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3449,(R Z7704 u94 94),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4540,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5782,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2776,Z7044,Z2776,Z2776⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3715,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1223,Z5039,Z1223,Z1223⟩,⟨(R Z2141 u44 44),(R (R Z6156 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2923 57),Z7160,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z720 u94 94),Z3885,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1401 27),Z5165,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z6546,Z2342,Z2342⟩,⟨(R u57 Z3116 57),Z7338,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4288,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1597 91),Z5469,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,(R Z6935 u94 94),Z2477,Z2477⟩,⟨Z3274,(R (R Z7484 u52 52) u116 116),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3299,Z7529,(R u65 Z33 65)⟩,⟨Z911,Z4364,Z911,Z911⟩,⟨Z1651,Z5587,Z1651,Z1651⟩,⟨Z2573,Z6972,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z441 65),Z3569,Z7784,(R u65 Z441 65)⟩,⟨Z1137,Z4612,Z1137,Z1137⟩,⟨(R u37 Z1911 37),Z5851,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2813,Z7072,Z2813,Z2813⟩⟩,⟨⟨Z645,Z3775,Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5078,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),Z6310,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2946,Z7197,Z2946,Z2946⟩⟩,⟨⟨Z758,Z4116,Z758,Z758⟩,⟨(R u85 Z1487 85),Z5218,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2382,(R (R Z6676 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3183,(R (R Z7394 u52 52) u116 116),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3315,Z7643,(R u65 Z129 65)⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨(R Z2641 u116 116),(R (R Z6997 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z497,Z3614,(R (R Z7839 u52 52) u116 116),Z497⟩,⟨Z1183,Z4672,Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z6056,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2857,Z7108,Z2857,Z2857⟩⟩,⟨⟨Z678,Z3822,Z678,Z678⟩,⟨(R u27 Z1365 27),Z5101,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),(R Z6360 u94 94),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7244 u52 52) u94 94) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,Z4176,Z780,Z780⟩,⟨Z1513,Z5312,Z1513,Z1513⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨Z3219,(R Z7434 u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z272,Z3417,(R (R Z7684 u52 52) u116 116),Z272⟩,⟨(R u68 Z1021 68),Z4492,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1815,Z5747,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7030,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3665,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1208,Z4728,Z1208,Z1208⟩,⟨(R u40 (R u8 Z2031 8) 40),Z6110,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2894,(R (R Z7133 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z698,Z3864,Z698,Z698⟩,⟨(R u91 Z1389 91),Z5135,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6482,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3074 u52 52),Z7301,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z806,Z4240,Z806,Z806⟩,⟨(R u27 Z1566 27),Z5421,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u40 Z2450 40),Z6915,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3262,(R (R Z7457 u52 52) u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3465,(R Z7725 u94 94),(R u8 Z356 8)⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨(R u101 Z1890 101),Z5804,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,Z7051,Z2781,Z2781⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3722,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1232,Z5053,Z1232,Z1232⟩,⟨Z2150,Z6194,Z2150,Z2150⟩,⟨(R u121 Z2930 121),Z7164,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z724,Z4052,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5176,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2350,Z6558,Z2350,Z2350⟩,⟨(R u121 Z3137 121),(R Z7347 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4304,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,Z5492,Z1621,Z1621⟩,⟨(R u57 Z2493 57),Z6941,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3278,Z7502,Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3283,Z7510,(R u1 Z7 1)⟩,⟨Z883,Z4324,Z883,Z883⟩,⟨Z1627,Z5529,Z1627,Z1627⟩,⟨Z2537,Z6947,Z2537,Z2537⟩⟩,⟨⟨(R u8 Z367 8),Z3514,Z7754,(R u8 Z367 8)⟩,⟨Z1113,Z4576,Z1113,Z1113⟩,⟨(R u101 Z1896 101),Z5829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2796,Z7058,Z2796,Z2796⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3746,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1242,Z5064,Z1242,Z1242⟩,⟨(R u108 Z2158 108),Z6222,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2935 121),Z7171,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z737,Z4072,Z737,Z737⟩,⟨(R u91 Z1426 91),Z5182,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2361,Z6580,Z2361,Z2361⟩,⟨(R u121 Z3150 121),Z7360,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3304,(R (R Z7553 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z924,Z4384,Z924,Z924⟩,⟨(R Z1656 u94 94),Z5604,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2588 u116 116),Z6979,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z462,Z3577,Z7789,Z462⟩,⟨Z1157,Z4632,Z1157,Z1157⟩,⟨(R u101 Z1936 101),Z5870,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2829,Z7079,Z2829,Z2829⟩⟩,⟨⟨(R Z666 u69 69),Z3786,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1329,Z5087,Z1329,Z1329⟩,⟨(R u108 Z2253 108),Z6332,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,⟨Z1502,Z5266,Z1502,Z1502⟩,⟨Z2392,Z6706,Z2392,Z2392⟩,⟨Z3196,Z7402,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3339,Z7650,(R u68 Z187 68)⟩,⟨(R u91 Z979 91),Z4448,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u66 66),Z5689,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2700,Z7004,Z2700,Z2700⟩⟩,⟨⟨(R Z507 u66 66),Z3620,Z7848,(R Z507 u66 66)⟩,⟨(R u85 Z1189 85),Z4688,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1996 101),Z6065,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2863,Z7115,Z2863,Z2863⟩⟩,⟨⟨Z684,Z3833,Z684,Z684⟩,⟨(R u27 Z1377 27),Z5109,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),Z6394,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2998,Z7278,Z2998,Z2998⟩⟩,⟨⟨(R u8 Z786 8),Z4196,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1518,Z5334,Z1518,Z1518⟩,⟨Z2432,Z6901,Z2432,Z2432⟩,⟨Z3236,(R Z7441 u94 94),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3436,(R Z7695 u94 94),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1069 85),Z4512,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u68 Z1848 68),Z5752,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2758,Z7036,Z2758,Z2758⟩⟩,⟨⟨Z560,Z3690,Z560,Z560⟩,⟨Z1214,Z4988,Z1214,Z1214⟩,⟨(R u121 Z2100 121),Z6130,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2909 u104 104),Z7140,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z706,Z3875,Z706,Z706⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z6496 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3097 108),Z7311,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z815,Z4260,Z815,Z815⟩,⟨(R u91 Z1584 91),Z5437,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,Z6923,Z2464,Z2464⟩,⟨Z3267,(R (R Z7475 u52 52) u116 116),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R Z7517 u94 94),(R u1 Z16 1)⟩,⟨Z901,Z4340,Z901,Z901⟩,⟨Z1631,Z5555,Z1631,Z1631⟩,⟨Z2558,Z6953,Z2558,Z2558⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3543,(R (R Z7759 u52 52) u116 116),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u85 Z1124 85),Z4587,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5841,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2802,(R (R Z7064 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3752,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1251 u72 72),Z5069,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2181,Z6288,Z2181,Z2181⟩,⟨(R u121 Z2939 121),Z7178,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,Z6590,Z2374,Z2374⟩,⟨Z3172,Z7367,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3308,(R (R Z7561 u52 52) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z933 u66 66),Z4400,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5615,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,(R Z6986 u94 94),Z2592,Z2592⟩⟩,⟨⟨Z478,Z3591,Z7794,Z478⟩,⟨(R u85 Z1175 85),Z4648,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1940 101),Z6030,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,(R Z7084 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z671,Z3810,Z671,Z671⟩,⟨(R Z1354 u94 94),Z5091,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2257 108),Z6338,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2955 57),Z7233,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z773,Z4152,Z773,Z773⟩,⟨Z1506,Z5294,Z1506,Z1506⟩,⟨Z2407,Z6886,Z2407,Z2407⟩,⟨(R Z3206 u94 94),Z7424,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3375,Z7673,(R u68 (R Z191 u66 66) 68)⟩,⟨(R Z1010 u4 4),Z4464,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R (R Z7023 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z512,Z3637,Z512,Z512⟩,⟨Z1199,Z4704,Z1199,Z1199⟩,⟨(R u101 Z2000 101),(R (R Z6085 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u40 Z2873 40),(R Z7122 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z688,Z3854,Z688,Z688⟩,⟨(R u91 Z1381 91),Z5115,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),Z6458,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7285,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4212,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1553,Z5378,Z1553,Z1553⟩,⟨(R u40 Z2437 40),(R Z6906 u94 94),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3245,Z7448,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z326,Z3443,(R (R (R Z7701 u52 52) u94 94) u116 116),Z326⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4528,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1876 37),Z5773,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2771,Z7041,Z2771,Z2771⟩⟩,⟨⟨(R Z588 u44 44),Z3707,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1219,Z5020,Z1219,Z1219⟩,⟨Z2135,(R (R Z6153 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2916 57),Z7144,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z715,Z3882,Z715,Z715⟩,⟨(R u27 Z1398 27),Z5162,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z6522 u94 94),Z2329,Z2329⟩,⟨(R u57 Z3110 57),Z7317,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4276,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),Z5460,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,Z6930,Z2471,Z2471⟩,⟨Z3271,Z7481,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,Z7526,(R u65 Z27 65)⟩,⟨Z908,Z4355,Z908,Z908⟩,⟨Z1642,Z5573,Z1642,Z1642⟩,⟨(R Z2564 u52 52),Z6957,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3564,(R (R Z7765 u52 52) u116 116),(R u1 Z415 1)⟩,⟨(R u85 Z1131 85),Z4600,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u40 (R u37 Z1908 37) 40),Z5848,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨Z2806,Z7068,Z2806,Z2806⟩⟩,⟨⟨Z640,Z3760,Z640,Z640⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5073,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),Z6304,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2943 121),Z7192,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,⟨(R Z1469 u21 21),Z5204,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2379,(R (R Z6658 u52 52) u116 116),Z2379,Z2379⟩,⟨Z3179,(R (R Z7388 u52 52) u116 116),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3312,(R Z7638 u94 94),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5632,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2616 u52 52),Z6992,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z488,Z3603,Z7836,Z488⟩,⟨Z1180,Z4660,Z1180,Z1180⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6046,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2854,Z7090,Z2854,Z2854⟩⟩,⟨⟨Z675,Z3816,Z675,Z675⟩,⟨(R Z1358 u94 94),Z5098,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2261 108),Z6354,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2975 121),(R Z7238 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z777,Z4168,Z777,Z777⟩,⟨Z1510,Z5304,Z1510,Z1510⟩,⟨Z2418,Z6891,Z2418,Z2418⟩,⟨(R Z3210 u94 94),(R (R Z7430 u52 52) u116 116),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3384,Z7680,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4480,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1811,Z5736,Z1811,Z1811⟩,⟨(R u101 Z2738 101),(R (R Z7027 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3645,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1204 8),Z4717,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 (R u8 Z2027 8) 40),Z6092,(R u40 (R u8 Z2027 8) 40),(R u40 (R u8 Z2027 8) 40)⟩,⟨(R Z2881 u52 52),Z7128,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z692,Z3861,Z692,Z692⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6476,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7292,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z796,Z4228,Z796,Z796⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u40 Z2444 40),Z6912,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3258,Z7452,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3456,(R Z7718 u94 94),(R (R Z350 u69 69) u72 72)⟩,⟨Z1095,Z4544,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z5785,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2777,Z7047,Z2777,Z2777⟩⟩,⟨⟨(R u68 Z593 68),Z3716,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1228,Z5041,Z1228,Z1228⟩,⟨(R Z2143 u44 44),Z6158,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2924 57),Z7161,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z721 u94 94),Z3886,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨(R u57 Z3118 57),(R (R Z7339 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4292,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1598 91),Z5472,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2480 108),Z6936,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3275,Z7486,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3300,Z7533,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z914,Z4368,Z914,Z914⟩,⟨Z1652,Z5589,Z1652,Z1652⟩,⟨Z2574,Z6973,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z443 65),Z3570,Z7785,(R u65 Z443 65)⟩,⟨Z1140,Z4616,Z1140,Z1140⟩,⟨(R u37 Z1912 37),Z5852,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2815,Z7073,Z2815,Z2815⟩⟩,⟨⟨Z647,Z3776,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5079,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z6312,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R Z7198 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z4120,Z759,Z759⟩,⟨(R u85 Z1488 85),Z5231,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2385,Z6682,Z2385,Z2385⟩,⟨Z3186,Z7397,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3316,Z7646,(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1733,Z5649,Z1733,Z1733⟩,⟨(R Z2642 u116 116),Z6998,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z498,Z3615,(R (R Z7843 u52 52) u116 116),Z498⟩,⟨Z1184,Z4676,Z1184,Z1184⟩,⟨(R u37 Z1970 37),(R Z6058 u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z7109,Z2858,Z2858⟩⟩,⟨⟨Z679,Z3823,Z679,Z679⟩,⟨(R u27 Z1368 27),Z5103,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2265 108),Z6362,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2979 121),Z7251,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4180,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1514,Z5330,Z1514,Z1514⟩,⟨Z2428,(R (R Z6897 u52 52) u116 116),Z2428,Z2428⟩,⟨Z3231,(R Z7435 u94 94),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3420,Z7685,(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1027 68),Z4496,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7031 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3666,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1209 8),Z4732,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z2032 40),Z6114,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2900,Z7134,Z2900,Z2900⟩⟩,⟨⟨Z699,Z3866,Z699,Z699⟩,⟨(R u91 Z1390 91),Z5136,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6484,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7303 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z807,Z4244,Z807,Z807⟩,⟨(R u27 Z1570 27),Z5427,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2451,Z6917,Z2451,Z2451⟩,⟨Z3263,Z7458,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z3495,(R (R (R Z7727 u52 52) u94 94) u116 116),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1109,Z4560,Z1109,Z1109⟩,⟨(R u101 Z1891 101),Z5813,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,Z7052,Z2790,Z2790⟩⟩,⟨⟨(R u68 Z602 68),Z3724,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1234,Z5057,Z1234,Z1234⟩,⟨(R u108 Z2154 108),Z6210,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2931 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z725,Z4056,Z725,Z725⟩,⟨(R u91 Z1422 91),Z5177,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2351,Z6560,Z2351,Z2351⟩,⟨(R u121 Z3138 121),(R Z7348 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4308,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1622,Z5493,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R (R Z6942 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,Z7506,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3284,(R Z7512 u94 94),(R u1 Z9 1)⟩,⟨Z894,Z4328,Z894,Z894⟩,⟨Z1628,Z5535,Z1628,Z1628⟩,⟨Z2541,(R Z6948 u94 94),Z2541,Z2541⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z3515,(R (R Z7755 u52 52) u116 116),(R u40 (R u8 Z368 8) 40)⟩,⟨Z1114,Z4580,Z1114,Z1114⟩,⟨(R u101 Z1898 101),Z5834,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,Z7059,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z608 68),Z3747,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1245,Z5065,Z1245,Z1245⟩,⟨(R u108 Z2159 108),Z6224,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2936 121),Z7173,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z739,Z4076,Z739,Z739⟩,⟨(R u91 Z1427 91),Z5187,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z6584,Z2367,Z2367⟩,⟨Z3155,Z7361,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3305,(R (R Z7557 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z927,Z4388,Z927,Z927⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨(R Z2589 u116 116),Z6980,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z471,Z3578,(R (R Z7791 u52 52) u116 116),Z471⟩,⟨(R Z1169 u21 21),Z4636,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1937 101),Z5871,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2830,Z7080,Z2830,Z2830⟩⟩,⟨⟨(R Z668 u69 69),Z3787,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R u108 Z2254 108),(R (R Z6333 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2952 57),Z7212,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,⟨Z1503,Z5276,Z1503,Z1503⟩,⟨Z2401,Z6710,Z2401,Z2401⟩,⟨Z3198,Z7405,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3341,Z7655,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u66 66),Z5691,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u37 Z2703 37),(R (R Z7005 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z509 u66 66),Z3632,(R (R Z7849 u52 52) u116 116),(R Z509 u66 66)⟩,⟨(R u85 Z1190 85),Z4692,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1997 101),Z6068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u40 Z2867 40),Z7116,(R u40 Z2867 40),(R u40 Z2867 40)⟩⟩,⟨⟨Z685,Z3835,Z685,Z685⟩,⟨(R u91 Z1378 91),Z5112,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),Z6400,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7279 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z787,Z4200,Z787,Z787⟩,⟨Z1519,Z5335,Z1519,Z1519⟩,⟨Z2433,Z6902,Z2433,Z2433⟩,⟨Z3239,(R Z7442 u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z300,Z3437,(R Z7696 u94 94),Z300⟩,⟨(R u85 Z1070 85),Z4516,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5760,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2764,Z7037,Z2764,Z2764⟩⟩,⟨⟨Z565,Z3691,Z565,Z565⟩,⟨(R u8 Z1215 8),Z5003,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,Z6134,Z2117,Z2117⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7141 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z708,Z3879,Z708,Z708⟩,⟨(R u27 Z1395 27),Z5156,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z6498 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3100 u116 116),Z7314,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z816,Z4264,Z816,Z816⟩,⟨(R u91 Z1585 91),Z5442,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,Z6926,Z2465,Z2465⟩,⟨Z3268,Z7477,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,(R (R (R Z7518 u52 52) u94 94) u116 116),(R u1 Z18 1)⟩,⟨Z904,Z4344,Z904,Z904⟩,⟨Z1632,Z5562,Z1632,Z1632⟩,⟨Z2560,Z6954,Z2560,Z2560⟩⟩,⟨⟨Z406,Z3545,Z7760,Z406⟩,⟨(R u85 Z1125 85),Z4588,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1905,Z5843,Z1905,Z1905⟩,⟨Z2803,Z7065,Z2803,Z2803⟩⟩,⟨⟨Z618,Z3754,Z618,Z618⟩,⟨(R Z1252 u72 72),Z5070,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2193 u44 44),Z6294,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2940 121),Z7182,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,Z4092,Z751,Z751⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2376,Z6592,Z2376,Z2376⟩,⟨Z3173,Z7383,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3309,(R (R Z7562 u52 52) u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z934 u66 66),Z4404,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5616,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u116 116),(R Z6987 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z481,Z3593,Z7795,Z481⟩,⟨(R u85 Z1176 85),Z4652,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1941 101),Z6032,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2841,Z7085,Z2841,Z2841⟩⟩,⟨⟨Z672,Z3811,Z672,Z672⟩,⟨(R Z1355 u94 94),Z5093,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2258 108),Z6340,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2956 57),(R (R Z7234 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,⟨Z1507,Z5299,Z1507,Z1507⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,⟨(R Z3207 u94 94),Z7425,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3376,(R (R Z7674 u52 52) u116 116),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R Z1011 u52 52),Z4468,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1773,Z5728,Z1773,Z1773⟩,⟨(R u101 Z2732 101),Z7024,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3639,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z4708,Z1201,Z1201⟩,⟨(R Z2009 u104 104),(R (R Z6086 u52 52) u116 116),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2874,(R Z7123 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z689,Z3858,Z689,Z689⟩,⟨(R u91 Z1382 91),Z5116,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),Z6460,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7287 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4216,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1554 27),Z5381,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2438,Z6907,Z2438,Z2438⟩,⟨Z3246,(R (R Z7449 u52 52) u116 116),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3445,(R Z7702 u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4532,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5775,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2774,(R Z7042 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3708,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u8 Z1220 8),Z5037,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2138 u44 44),(R (R Z6154 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),Z7158,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z718 u94 94),Z3883,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1399 27),Z5163,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2332,(R Z6526 u94 94),Z2332,Z2332⟩,⟨(R u57 Z3111 57),Z7333,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4280,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1592 91),Z5466,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2473 108),Z6932,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3272,Z7482,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3297,(R (R Z7527 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z909,Z4356,Z909,Z909⟩,⟨Z1649,Z5581,Z1649,Z1649⟩,⟨(R Z2565 u52 52),Z6958,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3566,Z7782,(R u65 Z434 65)⟩,⟨Z1133,Z4604,Z1133,Z1133⟩,⟨(R u40 (R u37 Z1909 37) 40),Z5849,(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,⟨Z2808,Z7070,Z2808,Z2808⟩⟩,⟨⟨Z642,Z3762,Z642,Z642⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5074,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6306 u94 94),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2944 121),Z7193,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,⟨Z1470,Z5205,Z1470,Z1470⟩,⟨Z2380,Z6662,Z2380,Z2380⟩,⟨Z3180,Z7390,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3313,(R (R (R Z7639 u52 52) u94 94) u116 116),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5636,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2619 u52 52),Z6995,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z491,Z3604,(R (R Z7837 u52 52) u116 116),Z491⟩,⟨Z1181,Z4664,Z1181,Z1181⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6048,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2855,(R (R Z7091 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z676,Z3817,Z676,Z676⟩,⟨(R u27 Z1363 27),Z5099,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),Z6356,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2976 121),(R Z7242 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z778,Z4172,Z778,Z778⟩,⟨Z1511,Z5306,Z1511,Z1511⟩,⟨Z2425,Z6892,Z2425,Z2425⟩,⟨Z3211,Z7431,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z247,Z3394,(R (R Z7682 u52 52) u116 116),Z247⟩,⟨(R (R Z1015 u4 4) u52 52),Z4484,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1813,Z5737,Z1813,Z1813⟩,⟨(R u101 Z2740 101),Z7028,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3661,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z4720,Z1206,Z1206⟩,⟨(R u40 (R u8 Z2029 8) 40),Z6094,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2887,Z7131,Z2887,Z2887⟩⟩,⟨⟨Z694,Z3862,Z694,Z694⟩,⟨(R u91 Z1387 91),Z5132,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R (R Z6478 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R Z7296 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u8 Z797 8),Z4232,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1564 27),Z5404,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2445,(R (R Z6913 u52 52) u116 116),Z2445,Z2445⟩,⟨Z3259,Z7455,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3463,(R (R (R Z7719 u52 52) u94 94) u116 116),(R Z352 u69 69)⟩,⟨Z1106,Z4548,Z1106,Z1106⟩,⟨(R u37 Z1888 37),Z5788,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2778,(R (R Z7049 u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u108 Z595 108),Z3718,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1229,Z5043,Z1229,Z1229⟩,⟨(R u108 Z2144 108),Z6162,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2926 57),Z7162,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z722 u94 94),Z3891,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1403 27),Z5172,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2346,(R (R Z6554 u52 52) u116 116),Z2346,Z2346⟩,⟨(R u121 Z3132 121),Z7340,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4296,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R Z2485 u104 104),Z6937,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3276,Z7488,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3301,(R (R Z7535 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z918,Z4372,Z918,Z918⟩,⟨(R Z1653 u94 94),Z5594,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2584,Z6976,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z450 65),Z3572,Z7786,(R u65 Z450 65)⟩,⟨(R Z1147 u94 94),Z4620,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1913 37),Z5858,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2817,Z7076,Z2817,Z2817⟩⟩,⟨⟨Z656,Z3780,Z656,Z656⟩,⟨Z1307,Z5081,Z1307,Z1307⟩,⟨(R u108 Z2250 108),Z6314,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2948 57),Z7199,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z4124,Z760,Z760⟩,⟨(R u85 Z1493 85),Z5256,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2388,(R (R Z6692 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3187,Z7399,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3321,Z7647,(R u68 Z175 68)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1734,Z5659,Z1734,Z1734⟩,⟨(R Z2644 u116 116),Z6999,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z501,Z3616,(R (R Z7844 u52 52) u116 116),Z501⟩,⟨(R u85 Z1186 85),Z4679,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1971 37),(R Z6060 u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨Z680,Z3824,Z680,Z680⟩,⟨(R u27 Z1371 27),Z5106,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2266 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2980 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4184,Z783,Z783⟩,⟨Z1515,Z5331,Z1515,Z1515⟩,⟨Z2429,Z6898,Z2429,Z2429⟩,⟨Z3232,(R Z7438 u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3432,(R Z7691 u94 94),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1029 68),Z4500,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1818,Z5749,Z1818,Z1818⟩,⟨Z2753,(R (R Z7032 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3668,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1211 8),Z4910,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u57 Z2067 57),Z6116,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7135,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z701,Z3868,Z701,Z701⟩,⟨(R u91 Z1391 91),Z5137,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z6488,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7308,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z809,Z4248,Z809,Z809⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u40 Z2455 40),Z6920,(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3264,Z7459,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3508,(R (R (R Z7729 u52 52) u94 94) u116 116),(R u8 Z361 8)⟩,⟨Z1110,Z4564,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z5819,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,Z7053,Z2792,Z2792⟩⟩,⟨⟨Z603,Z3742,Z603,Z603⟩,⟨Z1236,Z5058,Z1236,Z1236⟩,⟨(R u108 Z2155 108),Z6212,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2932 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,Z4060,Z728,Z728⟩,⟨(R u91 Z1423 91),Z5179,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2353,Z6562,Z2353,Z2353⟩,⟨(R u121 Z3142 121),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4312,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1624,Z5495,Z1624,Z1624⟩,⟨(R u121 Z2519 121),Z6943,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,Z7507,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3288,(R Z7513 u94 94),(R u1 Z10 1)⟩,⟨Z896,Z4332,Z896,Z896⟩,⟨Z1629,Z5538,Z1629,Z1629⟩,⟨Z2547,Z6949,Z2547,Z2547⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3539,Z7756,(R u40 (R u8 Z369 8) 40)⟩,⟨Z1115,Z4584,Z1115,Z1115⟩,⟨(R u101 Z1899 101),Z5839,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2800,Z7062,Z2800,Z2800⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3749,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1248 u72 72),Z5066,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2168,Z6226,Z2168,Z2168⟩,⟨(R u121 Z2937 121),Z7176,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z747,Z4080,Z747,Z747⟩,⟨(R u91 Z1428 91),Z5188,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,(R (R Z6586 u52 52) u116 116),Z2368,Z2368⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,Z7558,(R u1 Z45 1)⟩,⟨(R Z930 u66 66),Z4392,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1658 u94 94),Z5611,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2590 u116 116),(R Z6982 u94 94),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z472,Z3579,(R (R Z7792 u52 52) u116 116),Z472⟩,⟨(R Z1170 u21 21),Z4640,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z5872,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2831,Z7081,Z2831,Z2831⟩⟩,⟨⟨(R Z669 u69 69),Z3789,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1331,Z5089,Z1331,Z1331⟩,⟨(R u108 Z2255 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2953 57),Z7228,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,Z4144,Z770,Z770⟩,⟨Z1504,Z5284,Z1504,Z1504⟩,⟨Z2403,Z6712,Z2403,Z2403⟩,⟨Z3201,Z7406,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3372,(R (R Z7656 u52 52) u116 116),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z985,Z4456,Z985,Z985⟩,⟨(R Z1762 u66 66),Z5696,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u37 Z2712 37),Z7006,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z510 u66 66),Z3633,(R (R Z7850 u52 52) u116 116),(R Z510 u66 66)⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z6080,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2868,(R Z7118 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),(R Z6450 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7282,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4204,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1520,Z5336,Z1520,Z1520⟩,⟨Z2434,Z6903,Z2434,Z2434⟩,⟨Z3240,Z7444,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3439,(R Z7699 u94 94),(R u8 Z305 8)⟩,⟨(R u85 Z1072 85),Z4520,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5767,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2766,Z7038,Z2766,Z2766⟩⟩,⟨⟨(R Z586 u4 4),Z3692,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u8 Z1217 8),Z5010,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2122,Z6136,Z2122,Z2122⟩,⟨(R (R Z2911 u104 104) u116 116),Z7142,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z710,Z3880,Z710,Z710⟩,⟨(R u27 Z1396 27),Z5158,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R Z6500 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7315,Z3105,Z3105⟩⟩,⟨⟨Z819,Z4268,Z819,Z819⟩,⟨(R u91 Z1586 91),Z5443,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),Z6927,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3269,Z7478,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R Z7519 u94 94),(R u65 Z25 65)⟩,⟨Z906,Z4348,Z906,Z906⟩,⟨Z1640,Z5568,Z1640,Z1640⟩,⟨(R Z2562 u52 52),(R (R Z6955 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3550,(R (R Z7763 u52 52) u116 116),(R u1 Z408 1)⟩,⟨(R u85 Z1127 85),Z4592,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u40 (R u37 Z1906 37) 40),Z5846,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨Z2804,Z7066,Z2804,Z2804⟩⟩,⟨⟨Z621,Z3756,Z621,Z621⟩,⟨(R Z1253 u72 72),Z5071,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2194 u44 44),Z6296,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2941 121),(R (R Z7184 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,Z4096,Z752,Z752⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2377,Z6594,Z2377,Z2377⟩,⟨Z3174,(R (R Z7384 u52 52) u116 116),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3310,(R (R Z7563 u52 52) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z935 u66 66),Z4408,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5619,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2594,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2594,Z2594⟩⟩,⟨⟨Z484,Z3595,(R (R Z7833 u52 52) u116 116),Z484⟩,⟨(R u85 Z1177 85),Z4656,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1958,Z6042,Z1958,Z1958⟩,⟨Z2850,Z7086,Z2850,Z2850⟩⟩,⟨⟨Z673,Z3813,Z673,Z673⟩,⟨(R Z1356 u94 94),Z5095,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2259 108),Z6342,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2973 121),Z7235,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z775,Z4160,Z775,Z775⟩,⟨Z1508,Z5300,Z1508,Z1508⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,⟨(R Z3208 u94 94),Z7428,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3378,Z7675,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4472,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1787,Z5734,Z1787,Z1787⟩,⟨(R u101 Z2734 101),Z7025,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3641,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,Z4712,Z1202,Z1202⟩,⟨(R u40 (R u8 Z2020 8) 40),(R (R Z6088 u52 52) u116 116),(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,⟨(R u40 Z2875 40),(R (R (R Z7124 u52 52) u94 94) u116 116),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z690,Z3859,Z690,Z690⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),Z6470,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7288 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4220,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),Z5386,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2439,Z6908,Z2439,Z2439⟩,⟨Z3247,Z7450,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3446,(R Z7703 u94 94),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4536,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5778,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2775,Z7043,Z2775,Z2775⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3713,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u8 Z1221 8),Z5038,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2140 u44 44),(R (R Z6155 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2918 57),(R (R Z7159 u52 52) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z719,Z3884,Z719,Z719⟩,⟨(R u27 Z1400 27),Z5164,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z6528 u94 94),Z2341,Z2341⟩,⟨(R u57 Z3112 57),Z7337,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z826,Z4284,Z826,Z826⟩,⟨(R u91 Z1596 91),Z5468,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2474 108),Z6934,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3273,(R (R Z7483 u52 52) u116 116),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3298,Z7528,(R u65 Z32 65)⟩,⟨Z910,Z4360,Z910,Z910⟩,⟨Z1650,Z5583,Z1650,Z1650⟩,⟨(R Z2567 u52 52),(R Z6971 u94 94),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3568,(R (R Z7783 u52 52) u116 116),(R u65 Z437 65)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨(R u37 Z1910 37),Z5850,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2811,(R Z7071 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z643,Z3763,Z643,Z643⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5076,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R Z6308 u94 94),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2945 121),Z7196,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z757,Z4112,Z757,Z757⟩,⟨(R Z1473 u21 21),Z5207,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2381,Z6666,Z2381,Z2381⟩,⟨Z3181,(R (R Z7392 u52 52) u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3314,(R Z7640 u94 94),(R u65 Z127 65)⟩,⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z5639,Z1712,Z1712⟩,⟨Z2639,Z6996,Z2639,Z2639⟩⟩,⟨⟨Z492,Z3613,(R (R Z7838 u52 52) u116 116),Z492⟩,⟨Z1182,Z4668,Z1182,Z1182⟩,⟨(R u40 (R u37 Z1962 37) 40),Z6054,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2856,Z7092,Z2856,Z2856⟩⟩,⟨⟨Z677,Z3820,Z677,Z677⟩,⟨(R u27 Z1364 27),Z5100,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2263 108),(R Z6358 u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2977 121),(R Z7243 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4173,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1512,Z5309,Z1512,Z1512⟩,⟨Z2426,Z6895,Z2426,Z2426⟩,⟨Z3214,Z7432,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3415,(R (R Z7683 u52 52) u116 116),(R u8 Z261 8)⟩,⟨(R u68 Z1018 68),Z4488,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1814,Z5739,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7029,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3663,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1207 8),Z4724,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 (R u8 Z2030 8) 40),Z6096,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2889,Z7132,Z2889,Z2889⟩⟩,⟨⟨Z695,Z3863,Z695,Z695⟩,⟨(R u91 Z1388 91),Z5134,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6480 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7297,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z804,Z4236,Z804,Z804⟩,⟨(R u27 Z1565 27),Z5420,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u40 Z2449 40),Z6914,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3260,Z7456,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3464,(R Z7724 u94 94),(R u8 Z355 8)⟩,⟨Z1107,Z4552,Z1107,Z1107⟩,⟨(R u101 Z1889 101),Z5799,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2779,Z7050,Z2779,Z2779⟩⟩,⟨⟨(R u68 Z596 68),Z3719,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1231,Z5052,Z1231,Z1231⟩,⟨(R u108 Z2145 108),Z6186,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2929 57),(R (R Z7163 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z723 u94 94),Z3922,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1404 27),Z5175,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R (R Z6556 u52 52) u116 116),Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R Z7343 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,Z4300,Z830,Z830⟩,⟨Z1620,Z5490,Z1620,Z1620⟩,⟨(R u57 Z2490 57),Z6940,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,(R Z7501 u94 94),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3302,Z7536,(R u1 Z41 1)⟩,⟨Z920,Z4376,Z920,Z920⟩,⟨(R Z1654 u94 94),Z5599,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2585,Z6977,Z2585,Z2585⟩⟩,⟨⟨Z455,Z3574,(R (R Z7787 u52 52) u116 116),Z455⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨(R u37 Z1914 37),Z5859,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2824,Z7077,Z2824,Z2824⟩⟩,⟨⟨Z660,Z3783,Z660,Z660⟩,⟨Z1319,Z5084,Z1319,Z1319⟩,⟨(R u108 Z2251 108),Z6316,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),Z7203,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,⟨(R Z1496 u94 94),Z5257,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R (R Z6696 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3192,(R Z7400 u94 94),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3331,(R (R Z7648 u52 52) u116 116),(R u68 Z176 68)⟩,⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1735,Z5671,Z1735,Z1735⟩,⟨(R Z2645 u116 116),Z7000,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z504,Z3618,(R (R Z7845 u52 52) u116 116),Z504⟩,⟨(R u85 Z1187 85),Z4680,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),Z6062,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z7113,Z2861,Z2861⟩⟩,⟨⟨Z681,Z3829,Z681,Z681⟩,⟨(R u27 Z1372 27),Z5107,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2267 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2981 121),Z7260,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4188,Z784,Z784⟩,⟨Z1516,Z5332,Z1516,Z1516⟩,⟨Z2430,Z6899,Z2430,Z2430⟩,⟨Z3233,(R Z7439 u94 94),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3433,(R Z7692 u94 94),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1032 68),Z4504,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u40 Z1819 40),Z5750,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2754,(R (R Z7033 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨(R u91 Z557 91),Z3670,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z4935,Z1212,Z1212⟩,⟨(R u57 Z2070 57),Z6122,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2907 u116 116),Z7136,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z702,Z3873,Z702,Z702⟩,⟨(R u91 Z1392 91),Z5139,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R Z6493 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3090 108),(R Z7309 u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z810,Z4252,Z810,Z810⟩,⟨(R u27 Z1572 27),Z5432,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2458 u44 44),(R Z6921 u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3265,Z7460,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z3510,(R (R Z7737 u52 52) u116 116),(R u40 (R u8 Z362 8) 40)⟩,⟨Z1111,Z4568,Z1111,Z1111⟩,⟨(R u101 Z1894 101),Z5820,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,Z7056,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z604 108),Z3743,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1238,Z5059,Z1238,Z1238⟩,⟨(R u108 Z2156 108),Z6216,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2933 121),(R (R Z7169 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z731,Z4064,Z731,Z731⟩,⟨(R u91 Z1424 91),Z5180,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2354,Z6564,Z2354,Z2354⟩,⟨(R u121 Z3143 121),Z7356,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4316,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1625,Z5504,Z1625,Z1625⟩,⟨(R u121 Z2523 121),Z6944,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3281,(R (R Z7508 u52 52) u116 116),Z3281,Z3281⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37615 ok37615)
