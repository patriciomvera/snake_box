import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s37434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8781641047976964751372) (lf 57349)) (node (lf 1368103) (lf 810743599766863918) (lf 120959433146436) (lf 1368103)) (node (lf 17248559281) (lf 6641584558137745408030) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 936833390257528858) (lf 16846282987) (lf 16846282987))) (node (node (lf 756688309476966532) (lf 3293533) (lf 9445624756539425865742) (lf 756688309476966532)) (node (lf 35737416605737) (lf 1035933476740448320) (lf 9445624786226239815748) (lf 35737416605737)) (node (lf 14832738445) (lf 954855486422417448) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 1071986465699643500) (lf 2023651) (lf 2023651))) (node (node (lf 7822122132367603810436) (lf 864774700667502616) (lf 8707754996888236507156) (lf 7822122132367603810436)) (node (lf 1564839) (lf 1144039662764933220) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 9298023799943902789678) (lf 14967038103) (lf 14967038103)) (node (lf 70926889361469) (lf 120955406614536) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10537361557) (lf 963877533244899358) (lf 13959299108) (lf 10537361557)) (node (lf 95509714830349899516968988) (lf 711654509474201628) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 1144046262049292388) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002361) (lf 9445399575458545303564) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597573) (lf 3424567) (lf 8707529813608332689422) (lf 1597573)) (node (lf 3288670245) (lf 1116988374428614702) (lf 122060555403356) (lf 3288670245)) (node (lf 1026937276495052932) (lf 6862999530218191224862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057627309) (lf 12013928496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 3260781) (lf 6493947549655459119124) (lf 1171471)) (node (lf 11879686313) (lf 1035944475614822484) (lf 8707800060372300988486) (lf 11879686313)) (node (lf 16040730831) (lf 1135039058768003112) (lf 16040730831) (lf 16040730831)) (node (lf 7852433461) (lf 6493893499862860808200) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 1135014318682636312) (lf 882790193923653658) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 1135043454868357240) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 8412580087702768582708) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653533) (lf 7305793433487435923464) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 783718703467708456) (lf 999902477677985828) (lf 121508719730837)) (node (lf 103915996946589) (lf 6862963500321660567580) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 12013600776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227907) (lf 990868890009763852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 103363622961166) (lf 1409392645)) (node (lf 33538124849165) (lf 131954483036212) (lf 8191237171017337569328) (lf 33538124849165)) (node (lf 565257) (lf 1134993975838244894) (lf 565257) (lf 565257)) (node (lf 140203907735783) (lf 15972884590) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026907785) (lf 3424633) (lf 999880487445233684) (lf 14026907785)) (node (lf 1532083) (lf 131955758227542) (lf 9445723872015111913552) (lf 1532083)) (node (lf 102157552558725185994768402) (lf 837764095133827116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040055) (lf 7674512142180183867400) (lf 2040055) (lf 2040055))) (node (node (lf 1253525) (lf 878307490923020316) (lf 7305703371390492999706) (lf 1253525)) (node (lf 94905178124558541550665754) (lf 8486258962213521129496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 8412670162993851039802) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634747998) (lf 8781587002582412951560) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14966579351) (lf 131954482937896) (lf 999913472794427428) (lf 14966579351)) (node (lf 8523341883) (lf 9297969746852769595420) (lf 8523341883) (lf 8523341883)) (node (lf 7449927751) (lf 891811141905858572) (lf 7449927751) (lf 7449927751)) (node (lf 3162383) (lf 7231916387398939181068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 7231970431693979353102) (lf 2617368583)) (node (lf 61026184060943) (lf 1035930178205564986) (lf 8781650074967428808752) (lf 61026184060943)) (node (lf 1925327) (lf 8486285992607378423848) (lf 1925327) (lf 1925327)) (node (lf 132507057660081) (lf 999906877402497092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 3277185) (lf 7674638249566820237332) (lf 10403111059)) (node (lf 1098981675520925874) (lf 136352529055840) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510330785941) (lf 131952938844204) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255266875) (lf 9445426594857286320136) (lf 8255266875) (lf 8255266875))) (node (node (lf 8043618172539877081226) (lf 1135014318951071772) (lf 9445615755937240875034) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 9298122867041077215256) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 1135023662652194900) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881518900173848766) (lf 8117206980551277395980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2617548835) (lf 94567328907308) (lf 114361021104176) (lf 2617548835)) (node (lf 35738356260913) (lf 131951865102364) (lf 35738356260913) (lf 35738356260913)) (node (lf 991333) (lf 1062947927880466446) (lf 991333) (lf 991333)) (node (lf 3195163) (lf 8707745985290935238668) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 9445732841830971326476) (lf 90119)) (node (lf 11342766243) (lf 864786795295408174) (lf 140750642741316) (lf 11342766243)) (node (lf 680003) (lf 8486258965512056012830) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 990876586591281178) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 221195) (lf 3318163) (lf 8781587005880947834894) (lf 221195)) (node (lf 1369129474381414440) (lf 131954483134528) (lf 8781587035567761784900) (lf 1369129474381414440)) (node (lf 5436465223) (lf 1035920280117837864) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 963853892469833752) (lf 8191291198819703324692) (lf 7822230220957885309060)) (node (lf 2023591) (lf 1117019164512288870) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 9150611976940543574062) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792889672658288700) (lf 140746616209416) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 1026927928028200990) (lf 15972810788) (lf 86322065875085)) (node (lf 103916399665325) (lf 6346436651858344083484) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457348688) (lf 1135043461646352504) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969537) (lf 7305604284502109274124) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597575) (lf 3359035) (lf 7305604285601620901902) (lf 1597575)) (node (lf 101166882300070) (lf 837768496066019380) (lf 129757271130206) (lf 101166882300070)) (node (lf 98531217821735768159698950) (lf 9150395795362336374814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 13154803780) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 3211631) (lf 7674539170375017906196) (lf 9961593105864873598986)) (node (lf 16174686381) (lf 1117009268907638868) (lf 8707854103567829532742) (lf 16174686381)) (node (lf 13893165199) (lf 9372080988917983051816) (lf 13893165199) (lf 13893165199)) (node (lf 16712114357) (lf 7674485120582419595272) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428896601853558792) (lf 756690508633669660) (lf 1062934181702828058) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 1144052853146370172) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 1080980470881746996) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 8707745983091911983112) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 17044242358287) (lf 864783496760524840) (lf 936856480001851428) (lf 17044242358287)) (node (lf 7084401006900703232156) (lf 8486276978811053899804) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778560549) (lf 990866690986631176) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1152998479011020812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 120955809267726) (lf 4630683653)) (node (lf 130304812916909) (lf 1135014320561684532) (lf 8117459201921619902512) (lf 130304812916909)) (node (lf 745551) (lf 9298194927933650157598) (lf 745551) (lf 745551)) (node (lf 140203773452463) (lf 1112497971423395888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450121) (lf 3187075) (lf 96766955749396) (lf 1450121)) (node (lf 33538930286629) (lf 1135024766928781398) (lf 8781713142954398154832) (lf 33538930286629)) (node (lf 14430134419) (lf 864785692898099244) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8781316786604770230280) (lf 2039929) (lf 2039929))) (node (node (lf 1253513) (lf 85771235885084) (lf 7231970438291049119770) (lf 1253513)) (node (lf 138001394393243) (lf 1080959578281459736) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 8486529196882861523002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358985967) (lf 8781641045777941495816) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140077751713934) (lf 1135014319756378152) (lf 999920069864292388) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1080966175619760156) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 990890333708189708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293455) (lf 8191147079233580695564) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3293521) (lf 7305793436785970806798) (lf 11208302727)) (node (lf 131403519221903) (lf 1116999922454822970) (lf 8781532987974186729532) (lf 131403519221903)) (node (lf 1925339) (lf 8486313014205142695976) (lf 1925339) (lf 1925339)) (node (lf 9445818464107209818288) (lf 936857582130823238) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29139004497941) (lf 702645114081869848) (lf 8781442893991406600212) (lf 29139004497941)) (node (lf 516153) (lf 138551552344160) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 9298185928430976794668) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 882780298319003656) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 774706006654812190) (lf 8781541976481743814682) (lf 51129237069845)) (node (lf 68723570860061) (lf 1134990677303361560) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 131956696973408) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841377) (lf 5682263784414951669772) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 124256760676515) (lf 1035922481624170540) (lf 130853695766576) (lf 124256760676515)) (node (lf 96718788228421268288241712) (lf 8486529180390187106332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621361843396968488) (lf 9932529684) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3440925) (lf 8117459182130410602508) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 666610812592488462) (lf 286731)) (node (lf 15503515811) (lf 963865987097739310) (lf 129755660517446) (lf 15503515811)) (node (lf 1728707) (lf 6420241643651337650206) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517228) (lf 135802839924772) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1155085) (lf 3514795) (lf 8781641049076476379150) (lf 1155085)) (node (lf 132503030849709) (lf 1135014321366990912) (lf 8781641078763290329156) (lf 132503030849709)) (node (lf 6375989319) (lf 1144006672785342504) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 7305541231908302716936) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 8191345242015231868948) (lf 5838675991)) (node (lf 3825639465) (lf 1144040762276560998) (lf 3825639465) (lf 3825639465)) (node (lf 16644751572) (lf 1144046258425413678) (lf 16644751572) (lf 16644751572)) (node (lf 141304224768221) (lf 8117360100739585015816) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10537312397) (lf 1116979578335592478) (lf 936845484885409828) (lf 10537312397)) (node (lf 139100906021037) (lf 756690505747988508) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 806221308240166920) (lf 6913040483) (lf 6913040483)) (node (lf 141304224686273) (lf 8781343810401557757964) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335443) (lf 3309885) (lf 792711602964299790) (lf 1335443)) (node (lf 101166882300040) (lf 954870335466537012) (lf 140753327095916) (lf 101166882300040)) (node (lf 1035945575395639430) (lf 8412553054010376405022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 13960110160) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 3482023) (lf 9445426601454356086804) (lf 1171597)) (node (lf 16174817457) (lf 1144030866671910996) (lf 8781650087062056714310) (lf 16174817457)) (node (lf 8781650092566125265038) (lf 9150368781461153497132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443547861) (lf 8781289765007005958152) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038683667218440) (lf 783712106397941788) (lf 107762474844186) (lf 1261038683667218440)) (node (lf 12416524441) (lf 702645111196188696) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 1080990366486544436) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 8117459179931387346952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52231030431759) (lf 963862688562855976) (lf 1153029265336860708) (lf 52231030431759)) (node (lf 9298010295745849426076) (lf 6862972507520915324956) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 1112519958971924488) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 140747018862606) (lf 13221568645)) (node (lf 129754184654988) (lf 878307492936286266) (lf 8117504237917893689392) (lf 129754184654988)) (node (lf 12175328519692063621130) (lf 7822194198753371848744) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372022478413690945710) (lf 891816085010481203) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 936845489046913160) (lf 3416479) (lf 120956211920916) (lf 936845489046913160)) (node (lf 64324987297813) (lf 125357412614240) (lf 8781650099156684619868) (lf 64324987297813)) (node (lf 51132995625029) (lf 9298023798844391161900) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 6493947543058389352456) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590831888008332066826) (lf 1035913685531148316) (lf 8707709964190497603610) (lf 85232590831888008332066826)) (node (lf 1126003273486450842) (lf 7822257240352062128152) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703500) (lf 1080980471687053376) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304358887615) (lf 9445732839631948070920) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302681) (lf 810742500255236140) (lf 1062971565098647588) (lf 1302681)) (node (lf 12819325103) (lf 9371810766343270563868) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720617126) (lf 98415820439566) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 7305757406889440149516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 8707745986390446866446) (lf 13355835527)) (node (lf 1071953480082833550) (lf 1144021520219095098) (lf 8781541995173441486908) (lf 1071953480082833550)) (node (lf 14027432133) (lf 8486340035802906968104) (lf 14027432133) (lf 14027432133)) (node (lf 958515) (lf 990906279244038224) (lf 958515) (lf 958515))) (node (node (lf 46732801187861) (lf 756688309610414104) (lf 7305793440084505690132) (lf 46732801187861)) (node (lf 1515699) (lf 1035953271707844708) (lf 1515699) (lf 1515699)) (node (lf 9003002017000365523092) (lf 1144046258291195948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 999873890375467016) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 810734803673841694) (lf 8707800036183045177370) (lf 33537050976269)) (node (lf 35738221912093) (lf 1135039057694261272) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699612375) (lf 1117019159478976608) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023611969) (lf 6936642381429482881036) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528357437477) (lf 131952938606636) (lf 114361826410556) (lf 55528357437477)) (node (lf 11806492703664571351088) (lf 9150620974244193681436) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8255283307) (lf 1071955127537877012) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 9445624755439914237964) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 7231790287708884205582) (lf 1106053)) (node (lf 1384489) (lf 1026927929101942830) (lf 122059750096976) (lf 1384489)) (node (lf 11953940565910645915652) (lf 9371720695450234617886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 114357195898916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997285959254020) (lf 3539307) (lf 9445732842930482954254) (lf 9887652997285959254020)) (node (lf 12953460911) (lf 116561319559252) (lf 9445732872617296904260) (lf 12953460911)) (node (lf 6375989263) (lf 9298185926231953539112) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 8707493781512778776584) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 131951596429336) (lf 8781650059574266019860) (lf 10671546515)) (node (lf 4362543129) (lf 138554572365948) (lf 4362543129) (lf 4362543129)) (node (lf 16644735128) (lf 8486340042399976734772) (lf 16644735128) (lf 16644735128)) (node (lf 139105067049149) (lf 7231970428395444469768) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345229) (lf 1144001176099864606) (lf 1071953475719790628) (lf 14832345229)) (node (lf 139101174472885) (lf 9150341751067296202780) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 693629112828510216) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124345024) (lf 846753699786424332) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1089541) (lf 3408193) (lf 936826793187639310) (lf 1089541)) (node (lf 59926672416805) (lf 1026927929504596020) (lf 8707709976285125509168) (lf 59926672416805)) (node (lf 663623) (lf 1026907583170740254) (lf 663623) (lf 663623)) (node (lf 13503584176538449985582) (lf 16577708126) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1450127) (lf 3539315) (lf 882786895388770324) (lf 1450127)) (node (lf 483379) (lf 1026938375871692886) (lf 9445804931310846591046) (lf 483379)) (node (lf 16174948559) (lf 1080962878158569516) (lf 16174948559) (lf 16174948559)) (node (lf 991351) (lf 6493920521460625080328) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 837755301926486044) (lf 130852219371546) (lf 10268893321)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1144046258828066868) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 9445624753240890982408) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10671579287) (lf 1026927928699289640) (lf 1062958370958917668) (lf 10671579287)) (node (lf 4362592287) (lf 7084360458003596869660) (lf 4362592287) (lf 4362592287)) (node (lf 134155788370116) (lf 16577036300) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3162443) (lf 8117360104038119899150) (lf 1105927)) (node (lf 1433647) (lf 102263910301754) (lf 8191345257408394657840) (lf 1433647)) (node (lf 1925325) (lf 9297933724652820332584) (lf 1925325) (lf 1925325)) (node (lf 141303419363537) (lf 891820486345408580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 3383707) (lf 140747421515796) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 16107266144) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879316) (lf 963864884700430380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615723) (lf 7674539163777948139528) (lf 8389615723) (lf 8389615723))) (node (node (lf 6862900449933387776138) (lf 131954482839580) (lf 8117450182627737239578) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 9297996766251510611992) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 1117024661869101120) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140203773386943) (lf 6493893502061884063756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953297049) (lf 864785695783780396) (lf 1153052355081388068) (lf 12953297049)) (node (lf 17114325167) (lf 1080981568782778396) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 891811142040076302) (lf 6913040425) (lf 6913040425)) (node (lf 3473689) (lf 7305793435686459179020) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 8117459183229922230286) (lf 2751668233)) (node (lf 1450033) (lf 105562445185088) (lf 8117459212916736180292) (lf 1450033)) (node (lf 14832738501) (lf 864783493874843688) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 1071971067906097203) (lf 2007267) (lf 2007267))) (node (node (lf 99516339658901) (lf 810731505138958360) (lf 8781532965983954173972) (lf 99516339658901)) (node (lf 2023609) (lf 1117018065000661092) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 8412553062806469427246) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889607277) (lf 103363220307976) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478020865789331144716) (lf 864777999202385950) (lf 8781641055673546145818) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 6420178592157042720796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1004422578034032798) (lf 1080990369707769956) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926620958785) (lf 8117234002149041668108) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044227608610) (lf 1135001673426501676) (lf 130854501072956) (lf 88255274414894044227608610)) (node (lf 12953559225) (lf 1144046257217454108) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 882803943590625306) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 8781587004781436207116) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 9445723834631716569100) (lf 155653)) (node (lf 3154452519) (lf 878300895061114926) (lf 122058944790596) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 6862945487022662680606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1126030764565946594) (lf 936847139119169562) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1138699) (lf 3342685) (lf 8117504219226196017166) (lf 1138699)) (node (lf 1369121227842879528) (lf 1035935129564659776) (lf 8117504248913009967172) (lf 1369121227842879528)) (node (lf 15906480269) (lf 1080980470076440616) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 1112519965682810988) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 878307490654584856) (lf 8781541973183208931348) (lf 7822230220957885309074)) (node (lf 1564823) (lf 131956831510630) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 9371810776238875213870) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 122054918258696) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361549) (lf 86870747512862) (lf 14764703780) (lf 10537361549)) (node (lf 106115557187765) (lf 1080950782456741916) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 9298276031209849946212) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002353) (lf 6493947545257412608012) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1138823) (lf 3473719) (lf 84671925010446) (lf 1138823)) (node (lf 2751766537) (lf 1116999921649516590) (lf 129757136912476) (lf 2751766537)) (node (lf 8412670172895966150788) (lf 810734800788160542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590573) (lf 11812134960) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 6936669407425293664276) (lf 9961448981879698046982)) (node (lf 132503030833321) (lf 131955623551060) (lf 8781587036667273412678) (lf 132503030833321)) (node (lf 14027448463) (lf 1144046258022760488) (lf 14027448463) (lf 14027448463)) (node (lf 16980582645) (lf 6936615357632695353352) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 1143997877564981272) (lf 891797393312612378) (lf 1253401)) (node (lf 12953526453) (lf 1135043458626453624) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 1080969475765305396) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653501) (lf 7674728314962298044424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 810740301231980584) (lf 1062952873400696868) (lf 121508719730829)) (node (lf 139100905971885) (lf 7084324429206577840156) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 9127780360) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 999876089398722572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 107761669537806) (lf 2483134469)) (node (lf 59927477723173) (lf 1116991672963498036) (lf 8707746005082144538672) (lf 59927477723173)) (node (lf 663561) (lf 8486529181489698734110) (lf 663561) (lf 663561)) (node (lf 132507192058031) (lf 17180917811) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1450125) (lf 3449251) (lf 1062930883167944724) (lf 1450125)) (node (lf 1466531) (lf 1117010364661170262) (lf 8707863116264642429008) (lf 1466531)) (node (lf 14430150867) (lf 1080966176693501996) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 8117233999950018412552) (lf 2089207) (lf 2089207))) (node (node (lf 10268876937) (lf 954848892238331932) (lf 7674638252865355120666) (lf 10268876937)) (node (lf 11585104751532957909018) (lf 1080956279746527256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 8486457139288823463994) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 9445669789237164769288) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12819095695) (lf 1116985075893731368) (lf 1062963868517138468) (lf 12819095695)) (node (lf 4228243487) (lf 7084387479601361141788) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 1112497969007476748) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 7305703363693911605260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 7305757407988951777294) (lf 4764852231)) (node (lf 61026049777679) (lf 131953878720570) (lf 7305793462074738245692) (lf 61026049777679)) (node (lf 1695883) (lf 1080959579355201576) (lf 1695883) (lf 1695883)) (node (lf 141303419117745) (lf 1112519962998456388) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7748434236364146507923) (lf 3309953) (lf 8117360107336654782484) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 138546787385355) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 1135001672419639340) (lf 14832804037) (lf 14832804037)) (node (lf 17114833147) (lf 9127100424) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 1144000076588236828) (lf 7674737332057157451802) (lf 1286173)) (node (lf 68723570860085) (lf 1026904284635856920) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 9298185950421209350228) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 8190993956846249820172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6644080675) (lf 107213927219244) (lf 120958090969136) (lf 6644080675)) (node (lf 35738222010417) (lf 1116978477548699676) (lf 35738222010417) (lf 35738222010417)) (node (lf 8120999977) (lf 1071955127135223822) (lf 8120999977) (lf 8120999977)) (node (lf 3244315) (lf 8781532961585907662860) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 8781713105571002810380) (lf 155655)) (node (lf 11745435815) (lf 878307492130979886) (lf 114362497499206) (lf 11745435815)) (node (lf 811075) (lf 1080956280149180446) (lf 811075) (lf 811075)) (node (lf 68726792429613) (lf 990876588403556378) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155211) (lf 3375457) (lf 9445669792535699652622) (lf 1155211)) (node (lf 97318524526761) (lf 1116998270033264704) (lf 9445669822222513602628) (lf 97318524526761)) (node (lf 6376005711) (lf 131952670408744) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 6493884492663606050824) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 83572212629528) (lf 8707800032884510294036) (lf 1237015)) (node (lf 9076653869361316282518) (lf 1135033559263707238) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 9150620984139798331438) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672121417788) (lf 7231916385199915925512) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 1035914785042776094) (lf 17180917796) (lf 103914386186389)) (node (lf 103916399665309) (lf 6641584557038233780252) (lf 103916399665309) (lf 103916399665309)) (node (lf 1585337444088922204) (lf 1144050660901109880) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358904001) (lf 7674539165976971395084) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7674539167076483022862) (lf 1204363)) (node (lf 96768366002312) (lf 878304193998700596) (lf 130856782774366) (lf 96768366002312)) (node (lf 1035945575865442498) (lf 9297969747952281223198) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9298240007368015970476) (lf 13154312260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 8117261028144852451348) (lf 81605370723245044522893318)) (node (lf 12953460905) (lf 1135023663659057236) (lf 8781641079862801956934) (lf 12953460905)) (node (lf 16040845519) (lf 783720899605282860) (lf 16040845519) (lf 16040845519)) (node (lf 16980549861) (lf 8117206978352254140424) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261021641035644936) (lf 878294296783290396) (lf 1071941381091786778) (lf 1261021641035644936)) (node (lf 12953526441) (lf 1144052856904466556) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 9298122882434240004148) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 8781532959386884407304) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636696870927) (lf 878307491728326696) (lf 990899676335603748) (lf 34636696870927)) (node (lf 9298023808194401697964) (lf 1080958479038251036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 990890333439754248) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 96766418878476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 122055320911886) (lf 4630814725)) (node (lf 130304812884109) (lf 1144013270727770164) (lf 8191246178216592326704) (lf 130304812884109)) (node (lf 876623) (lf 9298275992726942973982) (lf 876623) (lf 876623)) (node (lf 9372026984762366017742) (lf 936845484885434416) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1712265) (lf 3219847) (lf 107762072190996) (lf 1712265)) (node (lf 33538930286613) (lf 1144031962425442390) (lf 9445795929609149972560) (lf 33538930286613)) (node (lf 14698569875) (lf 8412580083304722071596) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515448) (lf 9445399573259522048008) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515673) (lf 107212853477404) (lf 7305757414586021543962) (lf 1515673)) (node (lf 855787295844221082) (lf 6862999526919656341528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492374438441861148) (lf 9150620990736868098106) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985951) (lf 9445723832432693313544) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671595673) (lf 1144006673658003496) (lf 1062970465587003428) (lf 10671595673)) (node (lf 12953575599) (lf 9150422815860589019164) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846534) (lf 1112518859728715788) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326223) (lf 8707655913298387664908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3342673) (lf 7674728318260832927758) (lf 13355786375)) (node (lf 131404458745999) (lf 1135009370007896122) (lf 9445615774628938547260) (lf 131404458745999)) (node (lf 1794187) (lf 1080962877890134056) (lf 1794187) (lf 1794187)) (node (lf 1153054011731607728) (lf 1112503470458011718) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 7231970434992514236436) (lf 46731190542357)) (node (lf 466967) (lf 139647305891936) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 1080990365949673516) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 891787497707962376) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025421) (lf 878296495940796446) (lf 9445624763136495632410) (lf 33537051025421)) (node (lf 35738221977645) (lf 8486529178191163850776) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 1117018059967332448) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 666609713080860684) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29139809902627) (lf 1035935128222482476) (lf 140749300564016) (lf 29139809902627)) (node (lf 11806492703664705601592) (lf 1080989265364287516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 12013699092) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 8191246158425383026700) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 81373390077966) (lf 286739)) (node (lf 15503581351) (lf 95666840535086) (lf 130855172161606) (lf 15503581351)) (node (lf 1859779) (lf 7895981169550786134046) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 108856349188132) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206980094170578948) (lf 3539297) (lf 9445723835731228196878) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 1144019867797536832) (lf 9445723865418042146884) (lf 106114751783081)) (node (lf 7449731143) (lf 8486529186987256873000) (lf 7449731143) (lf 7449731143)) (node (lf 8389599349) (lf 7674476113383164837896) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080563219) (lf 1035911486507892760) (lf 8707854076080038838292) (lf 2080563219)) (node (lf 3825639449) (lf 136355549110392) (lf 3825639449) (lf 3825639449)) (node (lf 14363033752) (lf 7084387492795500675124) (lf 14363033752) (lf 14363033752)) (node (lf 141304224768189) (lf 8191147077034557440008) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12684861589) (lf 1116999920575774750) (lf 990888681219162148) (lf 12684861589)) (node (lf 139100906021021) (lf 8412471988117571960860) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806307) (lf 806222407751811080) (lf 6778806307) (lf 6778806307)) (node (lf 141303956250817) (lf 9445426597056309575692) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597587) (lf 3326269) (lf 846754799298052110) (lf 1597587)) (node (lf 1417261) (lf 98965375418420) (lf 140753461313646) (lf 1417261)) (node (lf 8486466157489704943750) (lf 8486340030305348829214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 13959618640) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171593) (lf 3359091) (lf 9932406804) (lf 1171593)) (node (lf 8855301943827497320616) (lf 117657073090646) (lf 9445732873716808532038) (lf 8855301943827497320616)) (node (lf 1712209) (lf 6862999537914772619308) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 5682263782215928414216) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667202056) (lf 878297595318222876) (lf 108861986488346) (lf 1261038683667202056)) (node (lf 16711622825) (lf 1080949682676662296) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 9150620987438333214772) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345000124) (lf 8191246156226359771144) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551816850382935736334) (lf 92368305651752) (lf 936857579513495588) (lf 10551816850382935736334)) (node (lf 9298023808193998979228) (lf 783712103512260636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 806222408020246540) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227913) (lf 114358605185036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 7231916388498450808846) (lf 10000375941)) (node (lf 1062952877965025420) (lf 954865384912748602) (lf 8191291214212866113584) (lf 1062952877965025420)) (node (lf 1695949) (lf 774711501327269928) (lf 1695949) (lf 1695949)) (node (lf 141303419363565) (lf 1112519962461585468) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 3441021) (lf 122055723565076) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 126453166162016) (lf 9445804943405474496604) (lf 93089501971846011145191444)) (node (lf 51132995624981) (lf 954857685445673004) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 6936669400828223897608) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897477251082) (lf 1035935127148740636) (lf 8781496940485470027802) (lf 85232590957989897477251082)) (node (lf 1126004372998078618) (lf 837753100017549336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 995415378645057692) (lf 1026926274868412480) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304358756543) (lf 9445795890026731372552) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12953313433) (lf 878300894926897196) (lf 1071978764487606308) (lf 12953313433)) (node (lf 12819325087) (lf 8412670146501176623132) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 9529876494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375385) (lf 8117414146134136815628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8781532962685419290638) (lf 13355901063)) (node (lf 1071961176731410574) (lf 954868683447631936) (lf 8707854098070271393852) (lf 1071961176731410574)) (node (lf 14832771277) (lf 1080966176425066536) (lf 14832771277) (lf 14832771277)) (node (lf 1007699) (lf 1112510068198965328) (lf 1007699) (lf 1007699))) (node (node (lf 83417800140907063963435012) (lf 878294296514854936) (lf 7674728321559367811092) (lf 83417800140907063963435012)) (node (lf 1564857) (lf 131956697292900) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 8486313017503677579310) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 1062924286098178056) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 878300893987373086) (lf 8781587012478017601562) (lf 51129237020685)) (node (lf 68723839311917) (lf 1144046256949018648) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579599) (lf 136355548954720) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889590881) (lf 7231790286609372577804) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528894308389) (lf 131954482970668) (lf 120958896275516) (lf 55528894308389)) (node (lf 12953575613) (lf 9298194926834138529820) (lf 12953575613) (lf 12953575613)) (node (lf 7449960547) (lf 806241100657721370) (lf 7449960547) (lf 7449960547)) (node (lf 3490079) (lf 8117504218126684389388) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7305577264003856629774) (lf 1138821)) (node (lf 26940786663433) (lf 1035923581135798318) (lf 129756331606096) (lf 26940786663433)) (node (lf 1026937276964839618) (lf 6862972508620426952734) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104396091621) (lf 129754385448996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119757) (lf 3178861) (lf 9445804900524521013262) (lf 11611119757)) (node (lf 132504104607919) (lf 1026937272601968724) (lf 9445804930211334963268) (lf 132504104607919)) (node (lf 7449731087) (lf 1080990365681238056) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 8781280757807751200776) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 1116976279800709144) (lf 8781713109969049321492) (lf 14429642899)) (node (lf 8120705081) (lf 138554572824700) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 1080966177230372916) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 7305757404690416893960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832607389) (lf 1144021518340046878) (lf 882808885621522468) (lf 14832607389)) (node (lf 106115557073053) (lf 9297915703657241051164) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 74770213535752) (lf 15772475619) (lf 15772475619)) (node (lf 1157564758855909568) (lf 882782497342259212) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 872488965) (lf 3440961) (lf 999877188910350350) (lf 872488965)) (node (lf 33538393350157) (lf 1035926879670681652) (lf 7305793455477668479024) (lf 33538393350157)) (node (lf 581641) (lf 1035914782559698974) (lf 581641) (lf 581641)) (node (lf 13503584176538181550126) (lf 15839158380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1712271) (lf 3252619) (lf 891794094777729044) (lf 1712271)) (node (lf 417827) (lf 1035945571368353878) (lf 8191345275000580702288) (lf 417827)) (node (lf 16174948557) (lf 9150395803058917769260) (lf 16174948557) (lf 16174948557)) (node (lf 1040503) (lf 6936642379230459625480) (lf 1040503) (lf 1040503))) (node (node (lf 1253527) (lf 878304192388087836) (lf 140747824168986) (lf 1253527)) (node (lf 34638710399003) (lf 6641584554839210524696) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057755) (lf 9298276004821570879540) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 8117504215927661133832) (lf 2089087) (lf 2089087))) (node (node (lf 10671579279) (lf 1035920282600914984) (lf 1071965570347876388) (lf 10671579279)) (node (lf 8523358271) (lf 810733701276532764) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 1112485874379390988) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260685) (lf 130851279847436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 8191147080333092323342) (lf 1006706695)) (node (lf 26941189316623) (lf 107214866743354) (lf 8707854091473201627184) (lf 26941189316623)) (node (lf 1679499) (lf 6641611585233067819048) (lf 1679499) (lf 1679499)) (node (lf 141303419363505) (lf 1112497972765573188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 3441023) (lf 6936768486617095995412) (lf 10134659219)) (node (lf 103916265447573) (lf 16106913859) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832804051) (lf 1080981569856520236) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 8117261021547782684680) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8191237158922709663770) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 1080969473886257176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616360984732) (lf 1135039060378615872) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 9445881521099734106334) (lf 7231763265011608305676) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1581213) (lf 878307491996762156) (lf 103365904662576) (lf 1581213)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 991335) (lf 1112497969141694478) (lf 991335) (lf 991335)) (node (lf 3490073) (lf 7674728317161321299980) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3178845) (lf 8191246159524894654478) (lf 9740061028098481635332)) (node (lf 26941189365801) (lf 107215269396544) (lf 8191246189211708604484) (lf 26941189365801)) (node (lf 15906480325) (lf 1080969474959999016) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 1071971072536854608) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 9445615752638705991700) (lf 117110136316053)) (node (lf 1564851) (lf 1135032459752079460) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 9150422825756193669166) (lf 14967038163) (lf 14967038163)) (node (lf 68727732019293) (lf 107761266884616) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020038606868) (lf 878307491057238046) (lf 11811553316) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 6641539521041959993372) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915530088606) (lf 9150621013826612281444) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14167680482238421467200) (lf 8191020978444014092300) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 140750105870396) (lf 88255274378863047984037892)) (node (lf 12953559217) (lf 9298275991627431346204) (lf 12953559217) (lf 12953559217)) (node (lf 15906726115) (lf 882790197346467866) (lf 15906726115) (lf 15906726115)) (node (lf 3227941) (lf 9445669791436188024844) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 8707863078881247084556) (lf 286725)) (node (lf 6912548903) (lf 837765197531136046) (lf 129755526299716) (lf 6912548903)) (node (lf 565315) (lf 756691605259616286) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 936833392875012122) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 3162463) (lf 8191291195521168441358) (lf 106507)) (node (lf 1369129474381430828) (lf 131954281373760) (lf 8191291225207982391364) (lf 1369129474381430828)) (node (lf 8707854109071898083468) (lf 9298113868637915480104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 954846693215076376) (lf 9445624759837960749076) (lf 7822230218758660702340)) (node (lf 2023615) (lf 131956831969382) (lf 2023615) (lf 2023615)) (node (lf 122609976631495) (lf 131953073061934) (lf 122609976631495) (lf 122609976631495)) (node (lf 68726792364093) (lf 129751499767816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861595) (lf 107212987695134) (lf 14898937892) (lf 12684861595)) (node (lf 106115557187757) (lf 9150296715071022415900) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 1117024664419237990) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002305) (lf 6936669403027247153164) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204359) (lf 3506487) (lf 6493947546356924235790) (lf 1204359)) (node (lf 3825606697) (lf 1135002772938129454) (lf 130856648556636) (lf 3825606697)) (node (lf 1630279) (lf 8412526032412612132894) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 12616958003) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 7231817312605183361044) (lf 9961593097067773902854)) (node (lf 12953460909) (lf 131955624009812) (lf 9445669823322025230406) (lf 12953460909)) (node (lf 14966972615) (lf 9298275998224501112872) (lf 14966972615) (lf 14966972615)) (node (lf 16712114405) (lf 7231763262812585050120) (lf 16712114405) (lf 16712114405))) (node (node (lf 13745439023113) (lf 711654512359882780) (lf 936833390257405978) (lf 13745439023113)) (node (lf 12416622761) (lf 1144050654123114616) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 9298023803242437673012) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 8117450172732132589576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414155484147122316) (lf 878300894658461736) (lf 1071960072789655588) (lf 8117414155484147122316)) (node (lf 139100905971869) (lf 7822194192156302082076) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 846751500763291656) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 1062926485121433612) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 108861181181966) (lf 4630618117)) (node (lf 59926403915789) (lf 1116999922052169780) (lf 8781532981377116962864) (lf 59926403915789)) (node (lf 1477224662940811272) (lf 9150611968144450551838) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 140203907735759) (lf 17181335680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1712269) (lf 3506553) (lf 1071938082556903444) (lf 1712269)) (node (lf 1466515) (lf 1117010368419266646) (lf 8781650092559614853200) (lf 1466515)) (node (lf 14698586323) (lf 9150422824656682041388) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 8191020976244990836744) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 954870333855924252) (lf 8117360110635189665818) (lf 12416393365)) (node (lf 105016045559963) (lf 9150341748868272947224) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 1035930175722487866) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 8191345235418162102280) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579343) (lf 1116999921246863400) (lf 1071971067906097188) (lf 14966579343)) (node (lf 8523341871) (lf 837755299040804892) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 936847138179645452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 8117414147233648443406) (lf 9597689991)) (node (lf 61027123585039) (lf 131954483085370) (lf 8117450201319434911804) (lf 61027123585039)) (node (lf 1794243) (lf 9150368779262130241576) (lf 1794243) (lf 1794243)) (node (lf 1153054011731837104) (lf 936857579513495603) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 3342721) (lf 8191147083631627206676) (lf 1220629)) (node (lf 1098979476296319124) (lf 138547794247776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443482325) (lf 1144008871808598060) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 792708304429416456) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 1144021518205829148) (lf 8117459189826991996954) (lf 15944730714125)) (node (lf 33539064438813) (lf 131951596666904) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 1135039061720793172) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105473) (lf 8707502790911056789516) (lf 2105473) (lf 2105473))) (node (node (lf 10699552943005363372067) (lf 1026915282369413164) (lf 122057602613296) (lf 10699552943005363372067)) (node (lf 70922862567473) (lf 1134992876326617116) (lf 70922862567473) (lf 70922862567473)) (node (lf 827433) (lf 1153019920428040206) (lf 827433) (lf 827433)) (node (lf 3277083) (lf 9445615748240659480588) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286727) (lf 3260721) (lf 9445795892225754628108) (lf 286727)) (node (lf 11342766215) (lf 954858787842981934) (lf 120959567364166) (lf 11342766215)) (node (lf 1614019) (lf 9150341752166807830558) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 1466404) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171595) (lf 3440993) (lf 8191345238716696985614) (lf 1171595)) (node (lf 106114751783085) (lf 1116999922857476160) (lf 8191345268403510935620) (lf 106114751783085)) (node (lf 7449747535) (lf 1116985074618466344) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 6936606350433440595976) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 107212585041944) (lf 8781587009179482718228) (lf 2080579607)) (node (lf 1515577) (lf 1135033563021803622) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 9298194936729743179822) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792886373586534460) (lf 7305703361494888349704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 1035935127282958366) (lf 882802288551657508) (lf 121506572230805)) (node (lf 139100906021045) (lf 6862945485923151052828) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088922192) (lf 1144052859924365436) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751857) (lf 8117261023746805940236) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1335435) (lf 3440955) (lf 8117261024846317568014) (lf 1335435)) (node (lf 101166412513416) (lf 864790093830291508) (lf 140752387571806) (lf 101166412513416)) (node (lf 963883583311200390) (lf 7822257243650597011486) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298226494919463764140) (lf 13289021510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 3309935) (lf 8707556838504631844884) (lf 11745353871)) (node (lf 132504104607913) (lf 1135023667417153620) (lf 9445723866517553774662) (lf 132504104607913)) (node (lf 14966972559) (lf 8486285994806401679404) (lf 14966972559) (lf 14966972559)) (node (lf 16980549845) (lf 8190993954647226564616) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683667218452) (lf 774704907143184412) (lf 96767358402586) (lf 1261038683667218452)) (node (lf 12953526425) (lf 6346382606463792283672) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 131953475715124) (lf 14967070931) (lf 14967070931)) (node (lf 139104127525053) (lf 9445615746041636225032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52228882915343) (lf 954855489308098600) (lf 999906875724562468) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 9150359765465805717532) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328208785445) (lf 1062947927477813256) (lf 64328208785445) (lf 64328208785445)) (node (lf 3383707) (lf 103363488743436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 129751902421006) (lf 9463472261)) (node (lf 103365905588364) (lf 1144021519816441908) (lf 8707755012281399296048) (lf 103365905588364)) (node (lf 647179) (lf 6420241649148895789096) (lf 647179) (lf 647179)) (node (lf 8855513644349823500462) (lf 1112503468981616688) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202697) (lf 3375485) (lf 108861583835156) (lf 14027202697)) (node (lf 31339638464533) (lf 1144031966183538774) (lf 9445804936808404729936) (lf 31339638464533)) (node (lf 8043744303020015894674) (lf 1080969475228434476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018101) (lf 693629111821877256) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 1026906486276390940) (lf 8117414153830718210074) (lf 1269787)) (node (lf 1126004373065261234) (lf 810731502253277208) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492372788973043740) (lf 9298194943326812946490) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985919) (lf 8707863076682223829000) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1302685) (lf 1144021519011135528) (lf 1071977664975962148) (lf 1302685)) (node (lf 12953575583) (lf 9297996768450533867548) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 1071955127001006092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195157) (lf 8781442889593360089100) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3162451) (lf 8117450176030667472910) (lf 10134610055)) (node (lf 855780697969049742) (lf 1135014320964337722) (lf 8117459208518689669180) (lf 855780697969049742)) (node (lf 1925259) (lf 9150395800859894513704) (lf 1925259) (lf 1925259)) (node (lf 1153054011597390000) (lf 1112511167039520838) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46730922074117) (lf 711652313336627224) (lf 7305757411287486660628) (lf 46730922074117)) (node (lf 516119) (lf 139651063988320) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 1117024660526923820) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 936823494652755976) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069837) (lf 783713205909569566) (lf 8117504225823265783834) (lf 51129237069837)) (node (lf 35738221977629) (lf 9150620972045170425880) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 1135032458745249888) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023808609) (lf 81373255860236) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357404707) (lf 131952938418187) (lf 107764756545596) (lf 55528357404707)) (node (lf 11806492703664705601584) (lf 9150611967044938924060) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449976939) (lf 936847138716516372) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 8707754992490189996044) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 6493920524759159963662) (lf 548883)) (node (lf 15503515783) (lf 107214061436974) (lf 140750776959046) (lf 15503515783)) (node (lf 1613893) (lf 774706003769131038) (lf 1613893) (lf 1613893)) (node (lf 1639378441399468076) (lf 135802974158884) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1206988890263601156) (lf 3359079) (lf 8707863079980758712334) (lf 1206988890263601156)) (node (lf 11879702697) (lf 1144021520621748288) (lf 8707863109667572662340) (lf 11879702697)) (node (lf 5302181903) (lf 1080989266169593896) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 8117197971152999383048) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 8781641052375011262484) (lf 5838725143)) (node (lf 8120639541) (lf 136355548954691) (lf 8120639541) (lf 8120639541)) (node (lf 136353804877976) (lf 837768493180338228) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067180253) (lf 8707655911099364409352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345237) (lf 1134993976845107230) (lf 999895880608120868) (lf 14832345237)) (node (lf 106115557138605) (lf 8486258964412544385052) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 666607515064238088) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410608) (lf 9395535884) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1597603) (lf 3350935) (lf 882783596853886990) (lf 1597603)) (node (lf 33538393350181) (lf 107214464090164) (lf 7231970450385677025328) (lf 33538393350181)) (node (lf 581701) (lf 9150422816960100646942) (lf 581701) (lf 581701)) (node (lf 13503584176538450182222) (lf 16577593424) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11879440521) (lf 3391859) (lf 792714901499183124) (lf 11879440521)) (node (lf 1466419) (lf 117660831187030) (lf 8781713137456840015942) (lf 1466419)) (node (lf 6510223439) (lf 7084360466799689891884) (lf 6510223439) (lf 6510223439)) (node (lf 16443416757) (lf 666607514057605128) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893333) (lf 810733704162213916) (lf 114359544709146) (lf 10268893333)) (node (lf 16711622809) (lf 711652310450946072) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 9298194940028278063156) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 8707754990291166740488) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 107213658783784) (lf 990900775847247908) (lf 10551960982613777399830)) (node (lf 4362592315) (lf 1080959578549895196) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156770) (lf 98415686221836) (lf 134156258156770) (lf 134156258156770)) (node (lf 3178765) (lf 120955675049996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 7305703364793423233038) (lf 13221601413)) (node (lf 129754989961356) (lf 954870335869190202) (lf 8707800048277673082928) (lf 129754989961356)) (node (lf 1679555) (lf 1080958479843557416) (lf 1679555) (lf 1679555)) (node (lf 132507192107217) (lf 891820483057057843) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812111379) (lf 3539325) (lf 129752305074196) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 126456924258400) (lf 8781713150650979549278) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 1080980470344876076) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 7231817306008113594376) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 131951865454620) (lf 7305793443383040573466) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 8486340027006813945880) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 131954281021504) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 140204578824415) (lf 639588115316588556) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1581215) (lf 837764098019508268) (lf 1153043558988234788) (lf 1581215)) (node (lf 17114325179) (lf 1080980469271134236) (lf 17114325179) (lf 17114325179)) (node (lf 8121016421) (lf 12013649934) (lf 8121016421) (lf 8121016421)) (node (lf 3408153) (lf 8707709956493916209164) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9445615749340171108366) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 954870336271843392) (lf 8781641074365243818044) (lf 8781505959783715618958)) (node (lf 15906513101) (lf 9150422822457658785832) (lf 15906513101) (lf 15906513101)) (node (lf 111830139851395718072385586) (lf 1112511167710609488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980732527781374738436) (lf 774702708119928856) (lf 8117450179329202356244) (lf 83418980732527781374738436)) (node (lf 1515687) (lf 131956697751652) (lf 1515687) (lf 1515687)) (node (lf 52232641470535) (lf 9297969756748374245422) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034554964132026) (lf 1071931485487136776) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569877) (lf 837756401438113822) (lf 9445669799132769419290) (lf 51131384569877)) (node (lf 68723839311901) (lf 9298275989428408090648) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 138554572243040) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590849) (lf 7305577262904345001996) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894341157) (lf 1116987274916986924) (lf 122058407919676) (lf 55528894341157)) (node (lf 12953575601) (lf 1117024659453181980) (lf 12953575601) (lf 12953575601)) (node (lf 8255299691) (lf 846761400327438362) (lf 8255299691) (lf 8255299691)) (node (lf 3457315) (lf 8191291194421656813580) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7674512145478718750734) (lf 1204357)) (node (lf 2751782921) (lf 131953073414190) (lf 130855843250256) (lf 2751782921)) (node (lf 954875284410613892) (lf 783713203023888414) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057823917) (lf 130853897093156) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3195245) (lf 693635708891643924) (lf 13758734477)) (node (lf 16174686383) (lf 1026937276360065108) (lf 8117504250012521594950) (lf 16174686383)) (node (lf 14027448519) (lf 9150620980841263448104) (lf 14027448519) (lf 14027448519)) (node (lf 8389566517) (lf 5460875831733246869512) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 792718200034066458) (lf 14429708439)) (node (lf 3825541145) (lf 139654083993726) (lf 3825541145) (lf 3825541145)) (node (lf 6376104027) (lf 9150422829054728552500) (lf 6376104027) (lf 6376104027)) (node (lf 141304224719069) (lf 8117414143935113560072) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 774711504212951080) (lf 891816085010481188) (lf 103914386137229)) (node (lf 139101174472877) (lf 9371702679952213475356) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 98415417786376) (lf 15504007331) (lf 15504007331)) (node (lf 1157563659344281792) (lf 891789696731217932) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1062927584633061390) (lf 1409359877)) (node (lf 59927477755949) (lf 1035935128759353396) (lf 7674728336952530599984) (lf 59927477755949)) (node (lf 663621) (lf 131951999320094) (lf 663621) (lf 663621)) (node (lf 132507192090855) (lf 15972810803) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155209) (lf 3375481) (lf 936830091722522644) (lf 1155209)) (node (lf 417811) (lf 1035945575126450262) (lf 8707854109065387671632) (lf 417811)) (node (lf 131955422773452) (lf 9297969755648862617644) (lf 131955422773452) (lf 131955422773452)) (node (lf 974951) (lf 7231790284410349322248) (lf 974951) (lf 974951))) (node (node (lf 10268876937) (lf 864776899690758172) (lf 6936768489915630878746) (lf 10268876937)) (node (lf 67624059232283) (lf 6862945483724127797272) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725718605853) (lf 1080969476167958586) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023824991) (lf 8191291192222633558024) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 12819095707) (lf 1035935127954047016) (lf 1153030364848504868) (lf 12819095707)) (node (lf 4228341807) (lf 8486313007608072929308) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156740) (lf 882803942651101196) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293453) (lf 140746884644876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8707655914397899292686) (lf 4764803079)) (node (lf 34637904994319) (lf 1026922978950807610) (lf 8781641067768174051376) (lf 34637904994319)) (node (lf 1695939) (lf 783718700582027304) (lf 1695939) (lf 1695939)) (node (lf 132507191877809) (lf 936856486645727300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 3506559) (lf 7231916391796985692180) (lf 10403094675)) (node (lf 134702859460757) (lf 16107724896) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 9371909854331165917228) (lf 14295916741) (lf 14295916741)) (node (lf 8523833435) (lf 8191047997842755108872) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8707745992987516633114) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 9298113859841822457880) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1144046259633373248) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 7305550241306580729868) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581209) (lf 954857688331354156) (lf 107763951239216) (lf 1581209)) (node (lf 9371810785588751483038) (lf 1026906483659112476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8121016361) (lf 936826793187762190) (lf 8121016361) (lf 8121016361)) (node (lf 3522841) (lf 8117450174931155845132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11342520453) (lf 3195229) (lf 8707754993589701623822) (lf 11342520453)) (node (lf 35737416622125) (lf 1026926277485690944) (lf 8707755023276515573828) (lf 35737416622125)) (node (lf 13758931085) (lf 9298023796645367906344) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 1071971068510322768) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 837753102903230488) (lf 7674737328758622568468) (lf 117110136348821)) (node (lf 1466535) (lf 1135032463510175844) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 864786792409727022) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492573) (lf 108860778528776) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164998020038606860) (lf 954849991749959710) (lf 12616957988) (lf 10478164998020038606860)) (node (lf 68723570745373) (lf 6862900449926877265948) (lf 68723570745373) (lf 68723570745373)) (node (lf 1144036915530023070) (lf 1117024664285020260) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 14167680482238421270592) (lf 8707529812508821061644) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88255274414894044026257412) (lf 1144008872681259052) (lf 108864805060676) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 9372062967922403770396) (lf 17248559293) (lf 17248559293)) (node (lf 16846266603) (lf 1112496870435356698) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 8191345237617185357836) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3440943) (lf 8781650055176219508748) (lf 548869)) (node (lf 6912598055) (lf 878304193596047406) (lf 130855037943876) (lf 6912598055)) (node (lf 581699) (lf 8412471989217083588638) (lf 581699) (lf 581699)) (node (lf 68726792478821) (lf 1112503467505221658) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 122891) (lf 3277151) (lf 8707800029585975410702) (lf 122891)) (node (lf 1369129474381430824) (lf 131954280783936) (lf 8707800059272789360708) (lf 1369129474381430824)) (node (lf 1695823) (lf 1080981569588084776) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 630578717038575624) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 954870333587488792) (lf 8117504222524730900500) (lf 7822230220957683957892)) (node (lf 1368215) (lf 1117019160754192486) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 8486529190285791756334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 130851011411976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 15838576676) (lf 14832345243)) (node (lf 139101174472891) (lf 9371657643955939688476) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 9298276032309361573990) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969585) (lf 7231817308207136849932) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335431) (lf 3522871) (lf 7231817309306648477710) (lf 1335431)) (node (lf 3288670217) (lf 1135014320159031342) (lf 140752253354076) (lf 3288670217)) (node (lf 6912925767) (lf 1080962877219045406) (lf 6912925767) (lf 6912925767)) (node (lf 9298240007368016167084) (lf 13153894451) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 7305604288900155785236) (lf 9961593105863866925062)) (node (lf 132504104607917) (lf 1117009265149542484) (lf 8191345269503022563398) (lf 132504104607917)) (node (lf 16040714439) (lf 9372062974519473537064) (lf 16040714439) (lf 16040714439)) (node (lf 16712114389) (lf 7305550239107557474312) (lf 16712114389) (lf 16712114389))) (node (node (lf 31337759285257) (lf 878288799225069596) (lf 990876586591158298) (lf 31337759285257)) (node (lf 12416622745) (lf 1144050657881211000) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 954862083492184116) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 8191237149027105013768) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 837761898996252712) (lf 891820483057057828) (lf 1302559)) (node (lf 139100905906333) (lf 774704904257503260) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 891787497708085256) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1071933684510392332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 114358739402766) (lf 2483200005)) (node (lf 59927477723149) (lf 1135006071473012788) (lf 7674737344151785357360) (lf 59927477723149)) (node (lf 647235) (lf 9150620975343705309214) (lf 647235) (lf 647235)) (node (lf 140203907735727) (lf 17180917879) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027202701) (lf 3539321) (lf 1153002877057531924) (lf 14027202701)) (node (lf 1482805) (lf 1135024763170685014) (lf 9445732879214366670928) (lf 1482805)) (node (lf 14698602707) (lf 9297996777246626889772) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 8707529810309797806088) (lf 2023639) (lf 2023639))) (node (node (lf 12416393353) (lf 963877533110681628) (lf 8191147086930162090010) (lf 12416393353)) (node (lf 138001528627387) (lf 1080958478769815576) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441861204) (lf 131953878368314) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457101795695841518534718) (lf 8707854069482969071624) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966841503) (lf 1134999474403246120) (lf 1153035862406725668) (lf 14966841503)) (node (lf 8523341855) (lf 8486340029205837201436) (lf 8523341855) (lf 8523341855)) (node (lf 127008828350631) (lf 1112503466565697548) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260687) (lf 8117360102938608271372) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134560903) (lf 3260753) (lf 9445579720543152078862) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 1116994971498381370) (lf 8707746011679214305340) (lf 11142328850567662002214)) (node (lf 1925315) (lf 9371729708147047514152) (lf 1925315) (lf 1925315)) (node (lf 1085498367919390896) (lf 936857586157355078) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944596496403) (lf 125353654517827) (lf 8707655917696434176020) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 138546787385411) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832803989) (lf 1080989266438029356) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 846751500763168776) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 756691608145297438) (lf 8707755000186771390490) (lf 33537051025429)) (node (lf 68723570860077) (lf 1116976278525444120) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 1144046260975550548) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 8781289767206029213708) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235080355) (lf 1026927928967725100) (lf 129754184122416) (lf 15235080355)) (node (lf 11806208975238779568176) (lf 1144000075715575836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 991273) (lf 693635714461679636) (lf 991273) (lf 991273)) (node (lf 3293467) (lf 7674737324360576057356) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 5682263785514463297550) (lf 548871)) (node (lf 15503532199) (lf 954870335063883822) (lf 122059079008326) (lf 15503532199)) (node (lf 1630403) (lf 9297915704756752678942) (lf 1630403) (lf 1630403)) (node (lf 1639370194860933164) (lf 107764152565796) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1269899) (lf 3490145) (lf 8707854072781503954958) (lf 1269899)) (node (lf 11879702701) (lf 1135012668542779456) (lf 8707854102468317904964) (lf 11879702701)) (node (lf 5436465167) (lf 1134999473396383784) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 7231754255613330292744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910023) (lf 1026904287253135384) (lf 9445669795834234535956) (lf 1677910023)) (node (lf 4362543157) (lf 1144040758518464614) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 1135039059170656302) (lf 16711852185) (lf 16711852185)) (node (lf 141304224768237) (lf 7674638242969750470664) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121508719730843) (lf 131951999672350) (lf 891809487940616228) (lf 121508719730843)) (node (lf 103916399599773) (lf 7822176177757792567324) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088905808) (lf 135798813253640) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224751809) (lf 8707556834106585333772) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3506491) (lf 9529753614) (lf 1597579)) (node (lf 828759099802173576) (lf 878307492533633076) (lf 130857722298476) (lf 828759099802173576)) (node (lf 1035941177349128326) (lf 837756398552432670) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298240007367613317292) (lf 13959299123) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842271574514024582) (lf 3342703) (lf 8781343814799604269076) (lf 7600842271574514024582)) (node (lf 16174686377) (lf 1144030862913814612) (lf 8707863110767084290118) (lf 16174686377)) (node (lf 16040714383) (lf 1080959579623637036) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 8707502788712033533960) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428896601853558792) (lf 878296495806578716) (lf 103364428267546) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 6862891440528599253016) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 1135006070466150452) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 7674737322161552801800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882882575) (lf 954870334661230632) (lf 1071964470836232228) (lf 52228882882575)) (node (lf 9298023808194401632412) (lf 9297933718055750565916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681093) (lf 1071955126732570632) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 130851414065166) (lf 10000343173)) (node (lf 129754989985965) (lf 864793392365174842) (lf 8781541988576371720240) (lf 129754989985965)) (node (lf 876635) (lf 6641602578033813061672) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 882808893070671932) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1712305) (lf 3391869) (lf 114359142055956) (lf 1712305)) (node (lf 33538661720085) (lf 125353654517856) (lf 8707863122861712195676) (lf 33538661720085)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 16712114361) (lf 84671522357256) (lf 16712114361) (lf 16712114361))) (node (node (lf 32437673631771) (lf 1026927927893983260) (lf 8191201130125690634266) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 8486313005409049673752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 9298276008120105762874) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 8781650052977196253192) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12953313437) (lf 783720902490964012) (lf 1153042459476590628) (lf 12953313437)) (node (lf 17114341567) (lf 1080969474154692636) (lf 17114341567) (lf 17114341567)) (node (lf 1108012517094375590) (lf 78068748419086) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227925) (lf 7231970430594467725324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 8191237152325639897102) (lf 11208351879)) (node (lf 1071961176731410598) (lf 1144016569262653498) (lf 8707755018878469062716) (lf 1071961176731410598)) (node (lf 8634058124478226382986) (lf 837761896110571560) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007733) (lf 990906273405468723) (lf 1007733) (lf 1007733))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 8117414150532183326740) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 1035953267949748324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330671253) (lf 1135039059036438572) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816699) (lf 990866690986508296) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 878297595452440606) (lf 8191291202118238208026) (lf 51131384569883)) (node (lf 68723839311925) (lf 9298194924635115274264) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 131956831207520) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808577) (lf 6493920523659648335884) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 29140078370853) (lf 131952939196460) (lf 108864268189756) (lf 29140078370853)) (node (lf 11806492703664705568816) (lf 9298185919634883772444) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315742819) (lf 1112503467102568468) (lf 7315742819) (lf 7315742819)) (node (lf 3408159) (lf 8781541968785162420236) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 6936642382528994508814) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1026916381881040942) (lf 120960238452816) (lf 8486285992611741450374)) (node (lf 6778691653) (lf 1080958479172468766) (lf 6778691653) (lf 6778691653)) (node (lf 132507057873125) (lf 114361222430756) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1206988891270258698) (lf 3309929) (lf 8781650056275731136526) (lf 1206988891270258698)) (node (lf 132503030849705) (lf 116557561462868) (lf 8781650085962545086532) (lf 132503030849705)) (node (lf 7449862223) (lf 9150611973642008690728) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 8190984947447971807240) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 131951597019160) (lf 9445723839029763080212) (lf 14429659287)) (node (lf 4362543145) (lf 136355549569144) (lf 4362543145) (lf 4362543145)) (node (lf 16644751512) (lf 8412553066105004310580) (lf 16644751512) (lf 16644751512)) (node (lf 139105067180221) (lf 8781442887394336833544) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861581) (lf 1135014319085289502) (lf 1062946276330831908) (lf 12684861581)) (node (lf 106115557138589) (lf 1080956280014962716) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 666607519627640840) (lf 15772459235) (lf 15772459235)) (node (lf 1157564759124410560) (lf 792710503452672012) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 891790796242845710) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1026919680415924276) (lf 8117414165925346115632) (lf 26941055082509)) (node (lf 4765294601) (lf 9297996769550045495326) (lf 4765294601) (lf 4765294601)) (node (lf 13503516619794991923246) (lf 14764703795) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026924169) (lf 3424627) (lf 846758097832935444) (lf 14026924169)) (node (lf 434227) (lf 1026938372113596502) (lf 9445795924111591833670) (lf 434227)) (node (lf 184724396580942) (lf 810742497369554988) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298276040562678857908) (lf 81372987424776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84122774184073) (lf 878300893853155356) (lf 120956614574106) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 9150296712871999160344) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9224371956933029675162) (lf 1135039059573309492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 8781541966586139164680) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 1026913083346157608) (lf 999907975236206628) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 6862999529118679597084) (lf 4362592303) (lf 4362592303)) (node (lf 129757741859012) (lf 12013633548) (lf 129757741859012) (lf 129757741859012)) (node (lf 3195149) (lf 122055186694156) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 7674638246268285353998) (lf 13221666949)) (node (lf 1062952877965025420) (lf 963872584167505978) (lf 8781587024572645507120) (lf 1062952877965025420)) (node (lf 1794253) (lf 9150359772062875484200) (lf 1794253) (lf 1794253)) (node (lf 132507192107185) (lf 891820490371940420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570207763) (lf 3359103) (lf 130851816718356) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 16106913803) (lf 9445804944504986124382) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 9298113870836938735660) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523849851) (lf 7305604282303086018568) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 131951864864796) (lf 7674728324857902694426) (lf 102815008792731)) (node (lf 35738222026805) (lf 9150422813661565763608) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763637916) (lf 1135012667535917120) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 140204578824383) (lf 78074720927756) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1286297) (lf 878304193461829676) (lf 1153051255569743908) (lf 1286297)) (node (lf 12819226783) (lf 963856088607408156) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 882803942785318926) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 8781496932788888633356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424599) (lf 7674737325460087685134) (lf 1122313)) (node (lf 1071961176664227982) (lf 963875882702389312) (lf 7674737355146901635140) (lf 1071961176664227982)) (node (lf 14027432077) (lf 9297996775047603634216) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 1062963873282097232) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840616371454885892) (lf 783709907374686232) (lf 8707745989688981749780) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 1117018061242564708) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 837765194645454894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 96766150443016) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 878304192522305566) (lf 8707854079378573721626) (lf 51131384569869)) (node (lf 33538661785629) (lf 6198817663272125448220) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144036915530088654) (lf 139654083887200) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926889394241) (lf 7674512144379207122956) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88253503491431971867082756) (lf 1116999921515298860) (lf 129754989428796) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 1135039057962696732) (lf 17248559295) (lf 17248559295)) (node (lf 13355992209000642732130) (lf 882790193923776538) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3178789) (lf 8707800028486463782924) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8117234003248553295886) (lf 1335429)) (node (lf 26940786647049) (lf 131954482987054) (lf 140751448047696) (lf 26940786647049)) (node (lf 1026932878448541828) (lf 1080959578684112926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091565) (lf 11811577904) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 84672327663636) (lf 7527046286980775231620)) (node (lf 106114751766697) (lf 1035944471856726100) (lf 8191291226307494019142) (lf 106114751766697)) (node (lf 14966989007) (lf 1117024660258488360) (lf 14966989007) (lf 14966989007)) (node (lf 7852564533) (lf 78074452492296) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 1134990678310223896) (lf 846761396367818778) (lf 14429642887)) (node (lf 8120639529) (lf 139654084452478) (lf 8120639529) (lf 8120639529)) (node (lf 6241869907) (lf 9297996781644673400884) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719037) (lf 8781496930589865377800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 878296496611885096) (lf 990895278289027108) (lf 121506572181645)) (node (lf 139101174472861) (lf 6641602571436743295004) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 9127223304) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 936825693676011532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 96766553096206) (lf 2483101701)) (node (lf 59926672416781) (lf 131953476067380) (lf 8117450194722365145136) (lf 59926672416781)) (node (lf 5436383241) (lf 1116979577060327454) (lf 5436383241) (lf 5436383241)) (node (lf 140203907735787) (lf 15973376110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879424137) (lf 3408249) (lf 990873288056274964) (lf 11879424137)) (node (lf 1482931) (lf 131955757768790) (lf 8781641085360360095824) (lf 1482931)) (node (lf 5839167571) (lf 7084387488397454164012) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 7305577260705321746440) (lf 974935) (lf 974935))) (node (node (lf 12416393365) (lf 864776894858919964) (lf 7231916395095520575514) (lf 12416393365)) (node (lf 11585104751533025091634) (lf 756688306724732952) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 9298023806540972556346) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023726687) (lf 8707800026287440527368) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14966579355) (lf 131952670761000) (lf 990906273405468708) (lf 14966579355)) (node (lf 4228341791) (lf 1080962877084827676) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 891789696731340812) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 6936768482219049484300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3293515) (lf 8781442890692871716878) (lf 1543626759)) (node (lf 61027123601455) (lf 1026927929907249210) (lf 8707863098672456384560) (lf 61027123601455)) (node (lf 1794255) (lf 8412499016312405999656) (lf 1794255) (lf 1794255)) (node (lf 141303419347153) (lf 999906875724562483) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161191059) (lf 3211649) (lf 7305703368091958116372) (lf 14161191059)) (node (lf 846777897163571348) (lf 136348770959456) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14295916693) (lf 1026915279752134700) (lf 14295916693) (lf 14295916693)) (node (lf 8523833403) (lf 8707556831907562078216) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8781532969282489057306) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 963853889584152600) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 1026937269984690260) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 7674485122781442850828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105563720745112) (lf 963864887586111532) (lf 108863462883376) (lf 105563720745112)) (node (lf 1581121) (lf 1035913683048071196) (lf 1581121) (lf 1581121)) (node (lf 843817) (lf 936826795805245454) (lf 843817) (lf 843817)) (node (lf 3162395) (lf 8191237151226128269324) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11342651529) (lf 3277149) (lf 8781541969884674048014) (lf 11342651529)) (node (lf 35737416622121) (lf 1026927930309902400) (lf 8781541999571487998020) (lf 35737416622121)) (node (lf 15906611405) (lf 9371810772940340330536) (lf 15906611405) (lf 15906611405)) (node (lf 2056439) (lf 1071978765091717214) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 878304192119652376) (lf 8191246162823429537812) (lf 6641530511650192507012)) (node (lf 1466519) (lf 1144039659006836836) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 1080969475362652206) (lf 14967038151) (lf 14967038151)) (node (lf 70926889492541) (lf 114358336749576) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10478164998020038557708) (lf 954870333990141982) (lf 13153894436) (lf 10478164998020038557708)) (node (lf 95509714830349899919687724) (lf 7895918118056491204636) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1144036915261587614) (lf 1135039062794535012) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 14167680481138641207360) (lf 8781316788803793485836) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88255274414894044227608580) (lf 1144021519279570988) (lf 114362363281476) (lf 88255274414894044227608580)) (node (lf 17248559289) (lf 9372080982320913285148) (lf 17248559289) (lf 17248559289)) (node (lf 16040943843) (lf 891811142845382682) (lf 16040943843) (lf 16040943843)) (node (lf 3309861) (lf 8707854071681992327180) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e44e18978931f26c40e4497d8036116c017841d00561b043698329066a041417b82f3011e02343b889bb021a263c4be936f155d26ee2ef89ba912b236444a498f811e023408680ef131e266403c89c383923af44d8c4ff0b79263e371875d0ebe15d44c785df0c82262a4d6c02b00360414235845b011e02349af8551021a24144d680ef13622a3c4ca8771039215d459449ad95561ddc5394905948e1ddc516427382161a9435482730bca28da139c6a900361a9435386a3021611ac22d802b0046241428680810aa2041413989ad0bca2a6a4d6c9ad03e6243c57d80ef136314fc03c8ec2935b26b42f2890e935b03bc03c8eb4921300b4011875d0ebe191c320850126e9241635286a30cee1b040858ab7158e2acc3bb876914ee2afc56583cf0bb21d743208aba897f1b0408582f3061a0cbc19a89ad097e142453b890913622acc03c83b506ae1ddc3b88abf158e2b2c09886e30fae1d743d386471076270c50844bf821626b419a832f061a0bcc17886c1011e12fc4828a73152e01e43bb877115462aac55781310dc61f5c1a9875d0f4e294c323883b076a0d5c50689c384fe0f9a4d6c329066a0cbc18682f305e21b0404788f9145a28cc03c87770ee228fc5238a4b02621b8c3e983530eba1eb451486470c82207415c83b5140228ec10188758d7a0bba25fc02b00360ca419a81050216008c25f86bd137603bc04080791b2d209640a87a50faa04b225fc10b104a006c367832f08b600bc20e84bf0bca29f43d4c5950b7112fe00d8023066a020408588250bbe26ec07786a100560ca4082830d05ee0bd417986c108c6023c046802f097e1a142e785cd112e072443a87770f521b8c3208b1890eb21d44c147a98eee1dc43d486e9165120962ef802b00360ca419a810505ee0bcc047808d104a07244d644bf85e60bc404783530216177c4dd80ef0d420c3417a808d13861ea452c84bf15b2080c509864304ed1ea615b877114de04b41ab87db05ae1ea440c49c385e60bc404783530d82042c3ae86410c92298c50e8203097d26ee19a832f05e61b04480891312164d7c3b8891712461b8c320875c93630bcc178808f14ae0d4c37786e915961dac56349ad8046006c489898b01de020443ac07926f12096015801b06520cd4082845b005e008c2ef8913157603bc27f8081083a01e475e85bd886a3afa25fc6a1056e0cd4367832f061a116c017801b076a0d5c177881d0f5a204c16b82d501de07bc0f988f5121e10749af86230b79042e04789c30d8226fc4d9810b13524d843b886a313961b4c37182f105e60c3419a83290ebe1d741a988f1134615743238641134e0adc4d089bb076a1af410384bf136214242ba89ad12ce03bc086812d09f30bbc98487d2897f1af408882ef104a1ea443c842709f1042e4d989bf0d82023c0168023065e1b4c33b867d0d221a9435186a70d5226dc4e389ad13461da415b89cb079e1d7c3ae83530aba191c32089a71376085c36d86bd0b220c2c0858501136212fc43a92eea70f1f5c461883aa70b1a8c3695383811e258c4cc89fd14de053c1b2912ea7031a2418541218056008c28081c102414dfe371868ea6fb11ac23181d30af14dee35982e4a6f3023c0468e9d1d8a06b4759537782920202139c45b003600bc20f890b152e2b3c519841703e609ca9bac21706154dce3d487daa6e32c849a58a66a6df15d40e4536d95be11ac2318a8b26561ddc361936ca5db0b04976536d96421b8c3ad875d07b615e29b5c2c10d861bbc3475369a6d207c40f78a36a6d327940f989d0a6cf29f40f889d8a6cb0afc17042e5857e0b929b1c5090af14d864e389a90eee26ca9afc90b123e1ddc480535d828602029adc08b26b345ec8f382451f554d5e12391daa6ab0ef49a9c6db067f0ae419f52ed8dde4bb29a8c08d01160524068487391b221ca9a7c6e30eb909ce03c8ee884e309c418082728fa322ac3e8534d8a56056a16fc2bf05bd1ce639c86770e694d2e16086e906a14d2634285b4a68f0b041a553458d5a1cda9a1c3b707de0bbc9848836a6831b14108859d0b9916de2db86790b7908b6179830104594cfe6ac8d890ed6362a99ec19509de154a99dc6b10b654ce6198822e912f13fc21647a38f46225a99bc89f108f22ec4235335865608bc999c30108054cc635f84f8a5cf0154973532f91862082996c40f085d4cae5928adf0ee22a2a115c22b05ea08c2994c2130b2a17324f4c9e90bba2672993c043046e4c9604a932385064c863db88cb10154c7e2d2860ea63b152c98dc7bb263322ac43f53178bf211ba98ac13d01fd4c4e42587ff91121ffa988c261014d1fde98187f6a61f14c423752f980864be404ac0850129029e04380a690eb19d443a930d91a222d2427c8c9109d4c2e17788132613236440e52fd806a007c97e530780c6029a982c7b5260723243e0413982720c2a980c8c90fbd4bfe3f088cb0f854bf6238841ea5f7228c44487bca5f307ec97bc7b90ff722ec3fd52f58b4e183a176c2eb05da0faa979c53f0d361c22447c891111d4bc61da82b906b20cfa977c4bf09ed4bb61ea8352a5d70f54377834ea5d312bc05752e788fa107a972c3b907dd4b8e10985d2a5c336142ec8c9e9a430c5418d8d20a5bf083c2e652dd8a0e045c28c52db8542026c12b52d9861e0adc0fa836b05a9) (ReplayFast.packedGroup 6 0x4d2c9ca86e30e624e644ce88f513aa27bc4e880e906c2186c9b490b6a733022c126539581162c749cb89fca7234e449ca538f857e0c8c17142d3a71e0b4a9cac08b272a153c4aa892d272f187c129539581164e4e12689f8a7234e442a789f9054e2c629c8c955054e24b29c7c76d0ef22a4c4ec8a850dc6187c398538d8dc64e2e30d8730a7130ddc1af8938a70f0e641d1937993b21de44f053758bba2b4a6cbc5dd15012b2e2f185b7159d2a3e139887593661dcc4e347a994661dcc523433585a62b943ba8a7885a71dcc3bc8a8e84e717742f182730ee62b3c3d48ad284e72bec3d48b0a8217042c139887514860b4c19a81d715be246c56580ef154e153c6cb50ef8fba16243d5889295972b7c5658d9796421ddc0ed8a8a9597246c0cd8311056e023c045854f26962a9c28a8a670d4243bc4c8810d025a1f543d2881505ae0b641af81f313ea2bdc3118254866b0b4c22d846b0aa613942718273066a042a482c02b0036139c08343358bbe179458387a915ed0b4e139810b08b600bc00d8adf05a605240a083350a1610744828acb26e22c4a565cb210eee2a2c0ec8d9715954dc6355861b26df16cc342872e866b0b4c139810b03ba4cac9b6833516250b4e139810b10ea0b4c4ad936f0a2a076c56f8a8b26564db43bb8b130c822c8458386e30d5a1cbc30d85d915ed4dbe139810b10ea0b4c4ad891b15be290c047808b0056006c8778991021a4dbc0ed8a8b0eee0ee459086e326e2069439984ed02094dc61888355074e27d414083e710761e9c3eb807902614dbe0ed932aa1df073c9b742d39236290c188816301d243bc16988150f4a1f540968111021a2b0c4c881d526df4cac557c3db155d0b4e1aa8311056e022c16982d703de07cc34e89f515ee2c84311825105522c4a877c95b1486023c877837b06c24dc2877c95b1486023c045802b0036246c07f80e91ee2428e851816d21dd08761f3883710761eb43d3881d0fae0bbc10e8130a6c31eac41f535f8282040255fc1651ff921d6139810b10ea2afa984c6af05c9365e4ad801b08b600bc20e8aa708d6023c0458b210ab2151422091591fba059487a4b0f96422c0e3bb8ade9597256c553846b08b6023c0458b210ab2151476d8e9502ca3b0a55fc01b08b600bc20e85e515ee1acc2ef87a9160d2aee9c381309547230c3eb4a7787920d2a482c5e515ed21d635a82bf04e6042c56f890515861b1c261887515164cac3bb8b210dc61a3c2ef85e5160e165457b4875821609cc4828ac30a16246c18e80790d8e2c4c56f86b5057e0c8c53b8b210ed22c941e789090dde299c5578991021a04c43e987ad103a21d43b086410c8e2c1c51086bd154521d63778a67155e26441df82b90d0a1b1c27f85010eaa172c1858b07040221d2557c08f011a04749b74a7786461ad415f8aae920b09cc5898adf08d6118c27989050d8615dc59285631c7124161398adf0d6a0afc0858905064629dc592876916422abe1cc82e094ef1afc35a808d079e29dc48d8111155e1d743778a671546288414d827095470ae418e8323057e080c1de82ef103a207c3d687a50fa620ac55182e301ca04b2557c3cf15be11ac22d864714422abc1cc8395072e2c844fa895b0aae09ec2a183fb23c52abe19182b108052a8e1de835507324d4c5904a77879e13cc9be83350ec12416279932b26da0cd632085df160d09ce0858463005e008c360827309e60cd450689050d4e10b43698a3305ea0cbc2ef8a2d14761dc42e88a3f0c82292a482ca0d066a09cc360810b146629dc35286d3065e28b44828771147e292c30d86e30e5e26c43984a77941a28cc279802f005611ac26686c108da00b451b8a770da60bc4179832f145a24143b88a3f14961b8c347875d0c82168253bc6c10cee1a8c4828a470ed228fc52583cf0eba19042ec8a3a943b1b0435289c305ea1b4a506c6c10d520ca43694335821609cc36083350da61a9435186a7005a2874506867d0cee13cc01185e515f61da45798aff079e1d743af86410c8e4df410b81210615294e3208912941b283450ec5e5159d286e077812c941b28343bb85e515f5283622d846b0aa200bc00d842314e629e453e8a8f03e614fc20b91aa93771f4c09648b38f5a22cc33a49b188d6116c0cd8552935b25e43ea497d85ea0bcc3ae86850b990cd619a832f05ea0bcc13986bf09e61b040858463005e008c216897d0222177c4d68a811386179453e49ad80f2118c011802f085a0bd44d889ad1376270c5698771161d270e2ca85ce9377179457f8771159d26c658185cf0b2a179457949ad85ea0bcc1788311056e023c4c78ad30eee04c458587d30dc61eb41a9875d103a298432383b51436080c177498f8c8217424bec90126be242c3b8891712461b8c3ae86410bbe244a4bcc8d1102923e6377875e897f1eb440e82ee84e71b0413986d3097e0cd419782f30216008c00d808111f2142453b8ab30eee1dc45638abf15961b8c3ae86410bbe2aea47cc6c10da60ca419a82f705e6116c047808d005e00ac00d81050a26107447c8a33152e242c077810d00f23af44c7898291f31b0436983350a260ca419782f705e6023c04689ad12f228b447c8771021a292c9b7897092f3006c22d802f083a00ac36086d306520cd4082832f05ee0bcc047808d12fa29cc48080ef021a)) (q (ReplayFast.packedGroup 6 0x8744f04273811e4d2c3bc82d3150a24f49c4861b14fa08760fa939c821709cc085821d12121b8c4d489b315b21b0c2ee85e315a63dac56749a982161de410e827312122a1437189a8934706d4491c2ef265e1fc2484d0db271d08760ee821c90eb05d47c64273843a042c19a8875124637ac19683cf1346074c484827293470f3c361832d027628fc9be875f0ec21a244d1830a947f116c017801b0a161072514c9490ee6257a484c6c308d6118c33b867d0ebe24242bc481b87aa24023d5c7ab10350b5e15b82d693f31b0c371875a93d30afc1cc83230d5e0b8a4e8c7ad10520cfa4e1c6c5138526fe1548250922f2c643ba8a8485230234148938c9203023c3d4c2c10dde0d4a39ac32308050a9e04582a704990876085808b043a245c4df89b31216278418f89d115661cd419a892313960a9c5098203049a2b9434983350d720d541ca839b070a1ea44a48a59056e03a41de930b05ad1cd64f089d1121626cc015801b0dc62b6430f87350e5e4e1c48086ab1466252407f8acf01d207cc51449d19bd62bac86d89e915b126fe48b821d02161dcc3b68a93137e27445478a5313fa0e749ca49bf938e26744df89e9873a187c39c49d195260f3c0858773122e1ae4047831f13a227e4491891f1396289410189dd00f227a409887d30f5a207417783bd14d60b041c2834a93d3023c15a82b705721ea4535839506952776088810d158e2abc4ca49d19526245c10e808f01161b8c4e889ef073a29dc39c93750e66069453186230d5e25545798a3f06c207cc7cc49d195260f3c36186e30eba245c10e810b0d9219044e885150d5a1ccc1ce89e893a32a4c1e786c30dc61d743208917043a042c046808b0046006c55789dd13a21ab439780810cae195406849dd879e1b0c15f832312112746015801b020a274439c861f13d127460478901070e0e744ee892d13aa25a44e8909d81e215040a790aa9527042c3bc876d122e0874364833513b22a14549861f0dc61cd439783a70d5a145455781de922f042c48b90db213a4e3e549877915d542760858917213a179c4d953799076447e46188c0a13b042c19a86e30ef22a144d4c9a90d8617742f18a8114fa3dae32085950b9a0c043ae49178216245c2f38874956704440868ab3155e260a6f5ca5315d61d9c5724a538ee61db459449cb811a0a6c9c649a3805a008c3208647042d248e56c87731631245e085821d13460e7c1cc89cb122e006c01580ff1476248c3b6890b14a628ca491c9231496294e07481ef145128ee4a4876d12c5245e00d802b01fe1b0c1e786e30eba28ec48b85dd12aa19044a84a3b947e19042ee8a3a922f07bc2ee8a2901d2294c48b4a29811e022c85f909d02da3daa4e5c01b0056042c10e89a3073e0e6407f89b30eda272c1e786e307f237aa4d1c233011e022c53b8a290ee61db49b3911f138e269c4e587390dc64dd430d8733034a26dc357892913460d940fa8f98a23f08cc51487730eda4d9c53b911f14d629bc1e79378a23f08cc51487730eda4d9c0ed911f079e4de44af83650562100c19187a903de3e66047808b1f314de636187390dc6186c3ae86410bba178c577511f811e022c4b18b2906ca1ce430d8aff03e23e668cf911f02da3e629bac02b00361b8c39986ad0d5e04129b3c46d08b62c7458c87390dc618a46cbc6ab0e6528a60ed8a7714b2023c4a4836515b20ac451483231597100c1e68983029e44ba514c949136600ac00d8a3301fe07bc9ce421d88d6116c5148553032a0872547c76d163a0a9c4fe421d821628a422d846b0aa2154c10e890103b6022c547939b13c12a3e045877905a62764393825492030e7c1d39378843b042c3648a290a2a116c2358553043a076c86d421d811e116c235855113624d2c2a986b9120226cc4858aeb14b20c7c55782b9130604341df8a8f14f20a041ac821c951f116c23581db0aa529ce9b988c492031de448086e303b62a4a480c08f269629cc39381db150a186c48082e7857e0b9a539c08f26961cc435786ab03b624061198a73135224045278a2d26ce03bc1af90b69453042c27384e309ca28a40cd8a8f0e321cb456581df21b64dd43bc89a9150a2a4c36183db0eba19046cb53758216436c4d98aeb0d860f6c56c875d0c824dd286dc76d0ede29e2565c10b07320e741fd83f307f22b2c4f0876d13de27f4361875d0c8227a2565c10b21b61db456589b2a1b74d6c6f5827b21b54e363238270a1b702342ee85e30b6e2bbc50b8aff15e619041384deb805a008c47889a3137e272c49486c30ebe03a43ae81210c82191c10b8deb061528a69c890db271e29dc9cc87730eda4e344e389a3137e272c2a78a290dc624a4398939d0c3607d44db538d84e64e34514917c94ef023c1608a769453023c2a7934b271224d41b28a28a71b08cc0f79369147e4e34525539f8dc61cc29cec08f011642dc88f81651f314e664d9890b14b228cc0f7835f216e09cc074854f1291436e04783350a9e4d2c0ef939914f2436c3b78ad915d61b0c37183db0e62195c3ae53998eda1de454989a9150a1b8c398861b0bc629f286dc08f011626cc53c894914b20a041ac90db227a05947df539181164e444f09399066a4e6e56c82a9272d4e6604582a504994e46235845b0ee61db4169938f2722058c2ab9399054a0ac44f75399811e) (q (ReplayFast.packedGroup 6 0x4c2478c27f134e0d7436d89b312ce28840a7892903ae23c418c83eb1497274441b4a21811e44ea4d9c46b08b607342ab89291366150c91349c7938e09fc5124913811a4e32460c83f10822352217c913005e230436183330da61a9c22d801b0d4a108c506802308c600ac51f93510cd60414320842f1442292c20b890f146e03bc21e910e94974a2c21c928094432a6c2eb8a9e9363230c40b49139182244c36183330da61a94065822f041e293c56985d7159d244e46086c306661b4c35286a70d22283440d808d01164d44068866b00ee19044898a4b06ba26c2489c9131442293e3bb8afb0bae2c2a525ca5d0bae2982489c9130bae243a510c319156604c43ed889110322a5c519891b81de0b5a460c81b1182299c590835d0db62c0c48d49f591b220a248dc08d20a202345498a211036299c4ba808b23d60cfc13e8261105627d491988d110720fac18c891b26a2290e32a82509183230451fc0cb045526c6045835506b24e4a4bac3b5076e2812460c9b10636206c045808d26a2034403b8a3f11822314461889110761f6c4ba88fd123e0ed41ae83ea92eb206c098811105da2774086835d14ae2abc4ba4a3f8d721b2c349866b0c82176c58549b187be0cd24d1c20b04da0bcc114498f82da4292482c08f071a4d2a480c5db0bc22bba40ac20f0b9d2016015801b26bd09ce1e58272900703a4118c82505ad0876085821d046226a4482427384160a4c1364231843a042c1958231055608a2133c6c1270908c6236846306020c24105820f0c9a4d3c525938516250876085827306560ab410e866b019608c210ec21d04e6042c156832b08da11ac231802f005a099c38b87290c3608a417e83010612082c10786510b421d7c34784fb03aa15e2133c21d04e60e7c1c3810b055a0cac133846d08c619b41f980cb045e0804184820b041e1944371875f0aba07740ea88051006176c4a848058bb62982401c8030f4e176c4c547a785720efc0a787a69007176c48947a78d720c8408689a284e7099c08589a9043a09cc3d3830107b6201440186c308d6118c320898f13f2201e27f8578900b0e940ef87ad055e4ce23d6c14903bd1e9e08589a904e61b8c3618267043a11b4235845b005e00b4015875d0c821e9c40183250f5a133426f9308900726a4139881b0dc6022c4018ad88f4f042c4d482730dc61b0c3ae864104ce0874557880303be142c51f89b126e21e9a401c19b15961e9a3d6c6e30d860afc35787ad0d1e186c2d047ad8dc61b0c15f86af074a1a3c39785a10aa6138c2db47a78f4e1de453e85d515011e9e56785d515a51e9626d868e84cf042c4d4808d158e09cc5498a210dc62a2c10e8355011e20541d283a3071a256c4fa8a4f04fa099c4c8814f055e44b2133ca8b04fa0edc13986c3155e0f6c9b68ac30ebe18c432086bf0aba2c1c10382671006201440387ad0f4a1e9c41b882b10ee0f9c97882eb0ce613da40ac10b13522b1c046827315262884371821d0116290c40a8aa707b6240456cc3a90c3e0a8c128481595160c3c1db82730dc60d540cd83a7072627d4527827d07ce20dc41c87ad0f4a20a440a92f10cde4b6457b8acb8d56186c3974aa79322290c13986c315be042c235846308b6023c4ad893d03be0cc40a482af045e0bf418083530ebe293c2bc850b0aa642745534ac7821626a410e8387073e0e6453389a91486256c047893d03ba246c074909f029e07544c8493d8056006c49e4a9387b2191c1058276949f299c527877914b10876085821d05c30afc19286af05c128b60ca8552843b042c10e89a98d820ccc9c242d387b2193210ec10b05a624141958b1314960f3c201829f0439241656c8b130ef22a1210ec2d3043a1bdc235845b15b22c4c3b6877926ce2a14482855285a7023c9a5810b05a61b8c48489a905462a3c5638a2d0ef229645198acf15262782516ca4f145a29f44ec81f506be45f2563ca6714862a2c57b89f515270d5c0fa917c951f1aac9c54a7981164e5a4d4c10b043a26a41154a5383ae14624d4c1490a31242619583cf055a100a169c21d021609cc169890583b21462169c273011e4d2c235845b0056006c2a9810713520b4c39c427392124caa10ec10b0d5a08742a787330e7219fc371890504e624241958a4b055a100c180822894972b643b68b1c920b294c0854273811e4d2c235846315be299c5218b252656073c58989910afa186c30f856715ee27d40fa835f23410876356808f2696042c1398a4b0dc61ccc398890514f2299c521895b06c22c4c30d861f15ee08744fa4a798d86294a525c10b14964cac531c6c114a70ccc3694a4b82160cac4d48a3b8d821b4a4d4c32b08d6118c0478adf14ce290c4ad8b2506c22c4c1568403079a26442be8567029e453a139c02b003609cc49ec14101fd09ce3568273021624f439987390dc60b4a49ec10b0d5a09cc195808f269624f43718715147626a45258a5906c22b641568aca94970cac045876d163a0ab42018253079a4e0a49ec6ad04e6042c398893d05a728ec16989a994661db452542d3811e4d2c169876d163a29bc156861b06c24e5410e8afe85a7023c9a58a5906c20b4a49ec10b06560f3c155840284e724243718733120a09cc5198779145909ce48486e30e62023c9a5827314b2252453c835705a72b6430d861f159e) (ReplayFast.packedGroup 6 0x42046f9874f039a07542bb8555114714243cb44b580ca1bfc246855d08ae116c85386f7090e07140598d57270a00ec451809502c60dd40b581710f7a1554444880f050a0964057802502b612d29c2cff11be63fba451c487091a157403286ff038a355c22590a7089a025c3de88891146121c0e280650dfe11e49c788df27094e3e2468479087e49fa9c5c40d00a2107a9c4d3872546125c94f5387891a122c9585385a63e4a029c1c7bd1112228c98f406580ca47ba91bc52511be4e7c2be406580ca48dc11e90a7018a4a8291bd237018a4e0a775c22704423baa9c1c06524154df6019846ea6eb1d642be53718cf21a1439b523780ca48dc06592111f6244f477e536d8cb24d9e3a7864ea6bf249c0ea8940a6a3094c5d5533d8d461cda91bc44d08964a847f392371f322b7c0b58171008a4a748b190fd24ee14ac23c933ca6731ba41a6532f88261a3a4b3c7df12cd4cae2c1854aa64b0b1c0ff526f8656100a4b3c44d0892259a91bc44d08964a8456c8fe6a29f133c2a650a7847a08ec7f647bf906a1efa032c065091e411243ec4e30aa50196032848b038a483a3bfc8cb10f912d627390a680cb123c246877f0916121c225844900ca453c83f907d20f6420483188df0e9e184483c88a1115621fc2be8531205205bc25a854aa29f1dfc8a7926f01663c6c89e80b11fa1453e246877f00ca122c243844d089602cc8a78f351aae3cc456f80b11d21453e3bf80b1242244f47d84ed78a4a15f26abcf331e6e3ce446fc5251be51dfe8f7823d2421019622580650c22123c76b914f20c60f94247848b20f6123483f88a1115621fc44e88cb11be1d942438449246e41e439c85870a8e1dfc6ab84cf0d92077428c523789020664292857d0aa6155c3aa86ad0e61453e0588ed78896019430888a311121ef4247844d1dae3d748318f99012e2b7c0b5804102c641e4814901b011e468276bc44b00ca184445188890f7a1134046914f01663a4478d8f99012e2b7c0b5804102c63cc476b8ebf234303749a6514f88960194308889d1196202c89e8fd107ca0a2410f8f9ca27b00ec7cc4065891e41f493783e501620234243913d1196202c142828904b202bc0328f35043e46e289ec0b32279451e06e853102b544f63db889d0896184479a8fed21b700ec04a5067951621a27ccc44b160d3dae36386c30aed248e17e868d0b991f9645587e48227054c0aa8113124606da6f9c74f0af937ae028808096531c4c38f868e964b01ac9964b1d84da194258cc221264d2c3e3688516960f2b0c04a4b0382822bae275810095bf1c14123817715b3184497d8096910328a44404ad387ee0ffc1854ac7858a0b0c01b4ac3a5f61842559c23f154f00ec1139324953f08641444a938f3a191c3cb4a8b9112203a540c02b003a120c04f4a6180ae11e4277841c94af010404c92fb0c1d28a644488a2944311f404f457b8afe117c2bd4a1388c211a42bc4a018c8a18fc23748f98d860f5447c475f8d861d7a4ccc051084125d6199822e922f023c1a5c2c106951f0648b8b128f5f1f0446487ae866b25d419a8b0e92c70bdc17981c890c30c1c18081c8903b218422847db8f7e20d4435434b87a60d2a090c46b08b6022c0ed855702421f6c40e896302de05b47df49639f8e05ac91b481d811e022c50947db824229dc0ea81dd03b602344af88e9124a24e408682b9077e26648f583f707fe258c3c4895b0d721a4c19086cb117a231446c8891103a1f6c1778131040201dc1368931040608bc4944963924a252423584630afa258c2b391e49333257c3b28a2114020cbc369c3cf0805048622d846b03b6155c0ee801b00560ff41fc91eb024225244af8a2911d2256c51d86a70d5204044a189350a7e03bc87141218da60ff48f583f307f2116c23581db0aae07540ee808f08c626643618a5723c615042c185431556247c4ca8a6b029e37cc8a381210af20c2c28482010f4e2c8252bc08f1306295c52c49998da60ff48f5845b08d6076c2ab81d503ba023c045801b005637ac530899913062b7c52c814f1f0645140b990a114df283407f4999811e1da42a1899914de053c8a24a6188c611ac0ea857d011e2b944ca8a6b1652053c2b391468da70ff48f583f307f2116c23581db0aae07540ee808f0036118c01582c110360d4c1c1857d1bd619fc33b80ff14c21b4c572895f123e291c2c180e921c91b4e8f58a010a861b4c56f4a61811e022c04690591f8e451492c90e3035a05944924a57829e44b2527c08d04e51ece45d87b2944328a44ad4a13a27a3e0c0bb9144942309b4109864a940b232c44e421d8eca0872500c9490ed2258a4e3c7870a2d26ce3538a6286830ae40a78340934f0ae41a048d791b2235a4bac335151525b629181ad02a1259e06a815091ef205c04a484591962112478c151107f4c043da482989ce154a40bc7bf106a21323ebc111268510be217810b23d610bc0858913138e206c4ba846b08b6022c4788a0513420ae41ae86db062e0a041f589cf107620dc41f88c311b2210440b87d71052224c1a089671262053c4b68aaf142207442ab8a1311ee150c088900302ca04b24b3c81b1226281415c8967134e07344b649a7835206b4045808d03ae23dc50981310b1a01dc25980d092cf023483383a103ae073450088f712da1a7416a810d043e)))) (q (q (ReplayFast.packedGroup 6 0x222646888b4910b2344467482b91a220aa3f6c8d90fd921be44488e290632224418486d9156238200bc8bb002d21664648858903f232440f479f91921e7a42fc8c9114d217646488848ceb22e433a485b916e19d22fbc8990bed130643784c090b321b4260445190ba1142411c85b08a1208642f8450903f216422842ef90460bba3fac82105dd1e8640f82ee83cb1fd40f240178f42005a3cfc79f002d4c1e24a8087260d266620689989443022c51048158d8a20529a6c6c3269d24263c58908a653023c9a652e98d8a4ca20aec08f02b90566047815882bf023c0af4161811e0582219c40f086510ae207842aa5c7023497440af811a02ba3adc6c30eb50d4e160835286a30b041a847638d861d8a3aec6c30eb9056e047815a899b1044266409f8116027a20ec40d08391d86361876081c70b1407142e3857e0b8a2e7c6c50b9d4b7e36292e28ba71b142e945cb8d8a172a96cc69f25b1248e36292de8b9b1b142e645d18d8a1742218c40f086110b6207842c8b43104c2d0441b881a106a211c40d084510862068420883f103420f41e9858607a2283c6c70a0d1a0e341892294c3103453053bd8f1a26a2085c76502154b9e20692e6910f22ac44348f1810a059406a88f101314eee253846ea71f14a49c753b9881e298243ec47910f94ede25288069023023440853b588a6117c2a948ad911222b29d9c73f0c714ec6134864ca75f01449d6c479081a138c20e406980ce01a418553ab8b4618529d4c4ab0a4a15e29d3c041008642da9d1c6ab0e614e86382854aa61b0bbc33a930d103d4e3e293868ea7134e2424884932589209e1778841104d4cf63cc933d0f351f8646587e0a5d71034238841ca4d708fc7d647b791961eda8d0c41108dd451e93286fd24d5355e16092ea994b29ec54a876d151921fe43f88ab10912b662928552902306ec8d0480f8dda1d7a3efc7050c211ec601d8227012a121e9908288889b3294647876d19510f869908284869f094c677421b85820f4c1a7411384763ee2032c4e70aa10176032848923e2019424a8489208e02c40328491091201740e2921880bb019402e808d09221224059821b02c60f840898e9302d605c476c91a11d810f861f092bb02ee3fd21f0c16307c23fcc0b781751f16451c7bb43e182c605ac0b881772745044e1f08163011a044c7fa816b02e245bc8d09108822702343d8848711be044c22647b182c63fdc0b5817122e2468488541138226112c37f8611227a22943d887cf906a20423d8c1130512087c7cf444d82c63fec0b5817127410f8624380b307ca0f847498f3d1e8605dc46f8f3a87c30dd41f28113090e11341f087b1227a05dc95e47b19fe63fec0b78d570a623e2a226cff5227a4b0a1f0c48711be3fec89e92ca843702cc032848900ba044c248844d0896086c7498f3d1e7e0f8456f8f3a87c3121c059844d0896237c7a186ff15b1086e21d8064822708f490d405d811a124c2488489089a112c9648ff9258a071456f92bf00ba058c0b58171271d0176225848909264b2411e8ff909224b140e280b31e8200ec04a87bd11121ee445d87cf0f6e232c3d887b511921f7c407913d089a2b7c95f808d00ba0a2410f91c481e7130c347405d8922124c244805d1cf239f424a844d08920f7c1f1835d07c20dbc079811302aa086c06a807b221a048c0ca81de81e745cc0c3934d03be4e3c069812301e522d645a8674a74b014c0c480dd020d4e8e8b69147220d1fce44887f2a743443c8d09174a71f45cc8d0910c80cb01948f753858a9244163bf8864913b22744658864896b133c2ac406580ca12d49c247cd91961f3225ad105096a01949c793a120fa126495753a18dfe4e8c23993a0a7474e8c24c849720fd4e8e83d849b25614e8624393a109324e7484053a1890e4acc9cec65909794e6e2718550a72b0f6c3af5105896a11cc03286f70a4a155c0cc910490a7230c4295105a71e019425a90a724221bdc23985250aa2138c23986f70a4a155c0e6852508e61bdc2ab86ff032a058c226844b272a3fc4940939b22094e56243844d089637cc9ca939d09363d749cd9068a73b11342258fef24fe4e6e2d28a56a73303dc9cbc8bb0f9d4e5680d849b22054e4e88f888c90ef230c43b5391841609ba9c7c0bb09690d36160834c896b482c03284b5270b4844382920c896b122c24784b500ca1bdc2408199270602c483d53838a4a155a8b3c46f12cf18042ff868e896b0194226844b096a259c9068adf2421355e0e28df292cf3fb43828fe8896b019425a89672416122c9074967a14e1bdc22684490a4a155c2a88163032a061c26789671fce43f49c1916292cf14948538487089a123c2468d5720fa3d7483f902920361bfc04b90810f6a37cc46481a712cd355e24690a7089a11246ab86ff1fda44048b39383812e010406a87b50f72232445d87df0f9e4e0a6abc487038a02cc292855d089a11249c28d57012e00ec3da87b9119222ec3ef87cf2722237c882938f22d54e462268449220645a49c7c0d5270705541b180f6896b429c23c84b527064a849c78fe6a707429c225848b1fd64abc9c1927a896b11e4853844b096a4a847f39277270701149c1538fa4ee01142259383a706025225ac48f08f212d483e927d016610fc79a44b5891a123c22b80650dee121c37f84b520fe) (ReplayFast.packedGroup 6 0x541e40587b729115416a119503a5fe229aa80c06901014e76250939ca9fb133ca7e54ff8bda123440f53db80b64f6c3da54fd8c1e168c21054fb847e1842a7cc16d0a420542a7bc17329c253d698d8548a9e7147424588228ab7142421645558aaa115c2ad54e38f6e4c0ca718092a9e31cfc2b754ef95860262994c187265153b629881bf0af14f7629093dca9d721fc2a648339066220aa74c7db096d539e16d80fea9cb1ef43e4809529c7000405254e1808205cc04954df82da53760228092a9b7101402284d702e6024c3da87b90f76207c423931927a21062317c2d9135a04ba313c62708b218baa6cc64329af084c2e654d5841608a2a69c1310b1a1f763ee8892a9a314c40ae54cf821a04c2373c6e50dce11baa66c5b9287216d2a65c3c50e85532624081990aa5523602185a72919531e34d831906de246aa62c76b29870eec1f554c18c821d82a5fc3b907d552f6500875ca97711c49c54a1b821a286a10dc15704354de63ba831b0d964de41f554b98bf218aaa5bc6e30ebd52d623a84bca6571474995547d810e06b4291947d014952ce29284ab08dd52c69c787150aa152be02194ad848a0252a55c3db0ec552a62a9855b0a361bdc40f889b0c21284e509857707b61d72a30d46125b9529e2348628a94b061c2958552a9470c3c98654a180a6067c04f549f89b61394a0d549d83124b7209dc14b02760c2a9efc4ab27bd526e0b685210a9111462289499a632151aa4bc181037e4b72a0cc62f0c521b94a0c54138a62504aa4ac24523ed524e00b87b890d71f2c435480190022292a48c7210aa1523e01d948d8c1e522e97d8094a913010404a5487850602a4a42d3031011459e2079166a9074c0ca385481804a0202a3fc5f90c9d51f63e5881ca8f71acc9b254798b461bdc3165477804a0412a3ac52f0a5a516a410ca29104151ce02585ab083151c60318495014951be281842ca8db283428a5167894e459aa35c261015151a603586bf881e1afa988c49b2621519e183826ea8cb155c2a986ad0dca1a3aa31c6ef07aa1d72a30c3d302bd517e03a85cd0855517629a853328b716bc2d8868ea8b318dca2bc8ad0f9151562d594538bda183aa24c051081a11ec9c5841d0b5e4fa4a2493e6a8a31aac2da544f892e207aa26c32705c5512e20b8a7ea89314d4237544784fe314aa22c18d01ba057aa21c4ad08dd51062928550a87f148c0a8543d80da01bc185543b88f64f8aa1cc05708f64f82987c967261d50ae207942aa6bb013c9ae543780ea0c2aa1ac0dd009e139c0a18100a86713ec2665431814a4c14049530f811e4c3aa17c55902be0f4c448542d8b06151aa15c5f9277550a640b84c0a84f08dc04a5425835a22eaa0ed41d260d508e24c81ad0151508607f86b50201507e2e08ceaa83b1f0c3db8094a83717f4a0cc5fb0d1d505e07f81010d6a4d92a0ac6b305cd504e0df815aa82303540b288a6a64b133c20b93250205503e3df881ca81b4e3c34785fd08dd502e02b841ea813103423d846ea80312644be4aeb80ae2baa3d7d3c30f5e01ea084c4992801040e084801d0205501e0dd80aea80b14cc347540388fe18948d0c7270e2a4e3c8d0868ea7af05949eb4b0380ae2c0aa00c1ad01494ffe20f841d08de16bc2d884c50a5e1a3a9fec33304514fee38d868ea7f31f0c3db8096a7ef1ed404c53f5a7ce106a9f9c79d0f361b8c3b153f1839a02ba9f7c3d50dde1d8a9f6c5950b994fae2fc86570c514f0e24d93c2a7d317f42fd93e789ba13a434741478a42055209cc14702714f963df8092a7c701449f0c4eb08394f7e3a78576a7bb03540b48150a7b74c0c05253d98fca1f1c05253d781aa05429eac6b109e14f4e37e8614a7a3181c2a6530f89564c3a9e7c0ef0a994f3635885b4a797011c0ff80f70b46133c21153c980d600da9e3c6fd0c214f1627f842aa787016c98853c182da025a9dfc18125b94e261f5882b10714e1e328857b26eb16fc2798428a6db14840a948f182e6010404c44f5830223c2269c5311161130626b841881af134c27a80d709814d3e35285950b690056980852102a2005440f53398a424bbe06a8154a5bb03740ad526b8076024a91bc47900ae13bc211513d8a4622ea6f9c05b014904fe11f90da826b04d409f830a94af129c216497d80b6029a4b6c4a900e202ba478c0dd0201238e04a8001014d238637783d50699237e130930691b306b4453800b014923462f682610c71233e02d87b52606029a465c4ab246d23260428a5691871b1c96e48bb808223c245cc23d24d522de11f913c916b12ac9b648b1895637ca455c4ab26e9229e044896c912f1b0c4be46bf894a225a2bfc49f0afd170e35e85c28833101420c434385720d0a27bc6bf09ed226635f92ee8d971ae436547458d761d123a0c6bb0e811d1e35d87468e871aec3a14429880e10a20aac08902a9054e044815282a302240a840a9810e02a216ac2b705a90b6615b82d88147021c05140ab810e02aa052c0870149024e0428092812f021404b4099810a0262408c18110212246160933890b74e242449386908312ac46f47dd90821f7241ac8c310b51fd646187f4906720d44194801906a20023e5c8350f95208e46588228ff3232c3fc4879912221e2438c89110e1215e44888568fd722443f541e59162079242ac8b110a9)) (q (ReplayFast.packedGroup 6 0x158c4c38ab7079a0ab608e81c88523020c3c98af70eca0ab414894cb11b6447c3658321121e0c441078900862301fc11742918c66569457740838106087457d829106222bfa148c083043a206c52e829115f611ac22d808f03b607544a68987159e155c0a7842f8a8644da148c81b0522020c10e8afb021629f43ba8af315ee10bc50682a307550a46041821d15f6042c236845b052229744738aff127a29f43ba8af315ee10bc50682a30c5a574a49ec8e715fe020c085890915e5239e041821d15f60c463b48ace8523087457d881b14ee2bfc3b58a7c851f2aac52e41eb821a0c6455d94be81b3143c07f4083a6d22794473808f0116020c0468e431c8e3ef4828913b2316010caf28a37127a02643da829104f20a84152828f136e29f450b831103d6575410183b707d220ecad980d88523579449e894d146e4da44f2808b052209441aa839b071e0e9c3028a7d14ba2bec1da869d0db61c1ca8a833eabcb023c89d808b1f7a4da44f2846b08b6579414883a1074625340b68557244d57969b489e505522bcaaf1c9f5102524f6047913b01163ef40b18165127a4362148c08d20a2022c7de91eb011e44ec9b489e508d6118c8fd816b129a076c53e95d5146e2a5c0e689b7130e09fc0d68af3142e48b4148857ca6d3462c047913b01163ef4119846d08b608dc120824523d647ec91886290c5a1cb4913816d129a0abc1d29369136d57561ab95d4a7b71a749ed55d984f229f440d8aff07761d9451b830f07d220ec4d8808f136e4da4aec82d515ee1a7457d86e90f1a0d4c1e882b2abc319bc19f55df8d3a0b5aaeec3eb1183230438355dba6c20faaaecc31f146e4da434b82d4abaf0c8c9b2c6af26c957561b78a5d2b8e2bea06cc7f501b21e7aae9ca37011627941af9495a2fa52547d655d1848a4602adcc19b2b71554634b9550ab9f26c416b4aab811e2aaaae6c3d90ec1572e3b595c98dae1d12ae0c3d106a54f6eae082d4a4d74f6c93555c7811e0e449a555c58392261aae1c3bb2b8325e441c83eaab7f1b2c38495bd910a22fa31cc49b0c7121ae4359422a95b0114a56881728e556ee97b81fca6f31a4c9bc55778a4255dc41f8096ab731c942ab55b78dbe1d12adac32526f5282650481db12612b965728150ab67017c03087f4ab2713e409842e386520b8a087c10f2b2556c619495af8d524d92ad6c3a30ab1564e086959315cb11240524a9788da116c0458325049a09549b282a30d661abc312494392862b942a28a96ab5711ac22d8552ab531ecc03d4aab87a24d1a4afc72d0c55250e4a185410a862aaa4a1c9430a7e257a369c32f0f121b4a3a9c753038e15f2ad3c6a514c502ae0d688a725fe02aaad2c20f0451568e1f287010ef9568614183170509499e933823b1fc1567e11d8177012d509e0219426ab3b1c944519532ab371cac34755998a4a127c2be5597843e08dc14455958b0e55caac9c0d9021a0542ac8c071006d563e28185c9061556369e18261290937ce24c8df2a90b5214141558b8d1e259c20994b2ab13119c32853c5894a4f1231cc639014d551e27f9546a20b44142a55341879e12b43b046398f9222b431c4027804e4d049965587893a2c92ac2c5950b95560e1309581a646025aabfc7c30f6e5382070c0e10372056aabec32505bd55ee0c983fd076555e606d8137020955de0b68150aaeb4c6c04b5573a9d25382ab8c581091612daab7c3fd07f619aaab6c48d09164a5aa53c457294d55ae38285ed29dd55a625780712acf17149965565891a12da9bec08f0a6a0d249be556391b61d12ab0c04d2a9d557e23984bcaabb1bdc306555b847e0252aacc5af0b624e3c2a84f99847e3e62aabd2e908354f962a593e5110555560678664aaa701c435f54f5a9ea025aa48c525026711fca48412b82660bac0955551862a1b2aa1bc073286d553e23e841caa9b23643da554b893a127c2835549859e08d45cf55478a4a12942bb526f855649baaa2c16b11b1108e02a8422aa8721ac25b554182861462461c8c30a214eee20793baaa7f01c4254842ca6fb4df40af553d80a2108a6f9c1ad1be554ee0b88092aa73090404c553788f2106aa97c1a10205331e34a86ca997f32fc81a85a5207932fe2d485a720e132d635c8321021a1fd21b8c37106ee0d946894cb399661f945cf835717451f96659835b06c232d20aac0d500821f940aa4cbd857e331ca978cbd06d22e7a659cba119660db465f552f998e0d8c1b08bae998f0b0415f8cc719660dec5d0552b85820afca974fd5aa563f52668d53719a232f41ab8cc6aa6f54dc65f8363196954de1ae836f196548e607d9238aa6b011404a551d9ba2016c6ce551baa3654747915533833654c63928554aa5f066c1fe8725075954b61108c94aa5708fc8cb552990c612da46cd3012606126446c552784420b3c0ff55258ca652e23f1c7fb0fc5548e02d80631d21542e08d80368fcb1f943dd8098a4731ad41724fbfaa163efa8cbd1a3247209048cb51a3847608dc8d14fd591723f5411a8fa49133158c44c552191ae222a9a1c27f04064d0aa8fc48f015102ae031849501555476220843b24ed546e21e843908863c82a8cd285035a41aaa8bc46908ae194c312551593ea2332a89c48f20a95446234845f2a1f1b14361864aaa1b05ac04b550b84863e5aa84c0732659) (q (ReplayFast.packedGroup 6 0xdc61b887e49c4b148ca12415582ca055250dc3131435384e122948c81af101c06b4adf810a2b7a4a1c16312853806123950c9bd308fc9ab4da9847e468a0f2c2bb03c921662048858898301242604da7809e55e26d2c3bb2b9536561e095b695f714b4a1944d3837e134a577c16926712a6e24094a0907f0e64aeb44b580aa553a211c47d08450ad6193923883fb01142028087057a0aec57d81fd046602546cf87b500b61e7a0fecafb1b4a011420281fd1b2a11fc3968d9f00b60ad471e94b90caa2bba0fecafb1b4a07f40438a9b0b4637a46d4872d1b4e11a441f84b49b5311046d44de988ea11fc21e8e6e953707f471b8da50e5a2a6c3134da79b4a1cb423f82490c562a6e3308aee856b0ad470f44b5808a101415e82bb0f3e2a6c4218163096a10624afc47f12bd36967128045080a021c15e82bb1b4a08ec04a87b50f3e2bec41f4da59c3e03242208d9e9b3714ac9dd4d99831a50d26cac1fd1c6d2b3e29581870aad292e1e58274907f016c6cf42b5810e0af415d82b483fb07f40658ace83fb07f45258de883fb10f456781fd1c7a01142028087057a0aec41f8e6500c6005c3e293110192392a41fc83f1c02363e035935d081e013c04780dd006e082455b4acf959e07f471e8045080a021c15e82bb1b3e016c00b87c52786033c70f4af78b0653c215ac0170f8a4c420a2c14529cd07f657b94dd0f7a1ffc04384051536016c57782b503fa032c6cd41fd808a0aec15b85a9048207f257fc181037a0e4c1e481de856b2bdc04384051536016c031883f14962bbc57d8d991b4a36540c582b495f7032c5774af794962bbc043816302ee10d42208af7056b20fc25082b515f6032c6d38d8f1b323694216932d01ba27940a085030b920c2c1fc82db0206033c284822b066d2bee41f8045080a0af415d8025003201643cf884315f61064267810702020c9c09e8025056a369c6c78d991b4a2794a1b4afb8b52366c0358e1295ef032c6ca4af38d6616ca577c43d1c5d2b3e717843f1b3d2ade02780dd027a0604064808101fe0c94114483f82da537c41f8ab69577013c09e84f4956f0af415c814695370af415d804529265372169c2d30c952a5e2ca892294fb0af415b804102e603da53bc13529cd292e02282bd056e538426b8a4a94bb0114a1494e0949f161c25b4a4b82e64e643dc4a3780ae4f82510c0551441285e15d82b7008607da508c23928a927960c28345037a05624dbc1bf0a6206140ad49878a3a53da441c8830f7e53824a6c49f2abd24f61309326922f1274216490f81aa0984a824905a60a37ca480c411265d239e240819f01ba14aca17949c91b7168c20d48cd8a62525a460c52b030e21f244cc51d0a9921ce028841c8faf0154271954e8e8713fc28947418932029236fc053013d19c628e944e87d308dc04c40ab81aa02aa1e2c483013d0e4e06e8158862305cc0b88f1c85d716e423d85b485371d8447c83cf075d0a6636b88c129890a4636d8708851f1a7c16b422d82ca05a47ff4083811e0a3c57d808306aa4d2c52e822d13ca0d641888a7c845b0a3c57d808306aa2bcc1548a7881070a3c57d80830eca0c4453e8291045a2bfc40d878114ba2bdc175831b107620dc88f89f50d9619bc34b8a3707464bc44f2422d8532020c1478afb05221c4c188808f05362974ae3890507260d4caec83d30f5a08b214dc6df062229f41dd8a4b05d50a661888a7d053229741da82eb106e27d41f4831114fa0a6452e82eb106e27d441d911f076a020c1478afb0eca1e0457b831b2bc21b2a148c291078a2bfa148caf3011e0a3c57d934b14ba1b7c148831114fa0ed40418765011a29e44f28671053609f441b8a1711ae09c431887428ce3476c148c31114fa023c1478afb269629741da8279052220dc4fa83c507d32bfc36f833e878b0a3c57d80830f062bca18fc38726950c46041828f15f61e4457942eb876a0a6e1478afb01061d941f5831b15ee1e345794299851e2bec041808f2b8e4d2c374835313ca1c8c1e8935b04fa285a148c08f051e2bec9a58a5d01061d941da83e9062e0c6c4db8af7277a2bca147c083051e0a4453e878b15e50a46147881b14ba0ed41ae829126f22bda148c28f01061e1c579428f852229f414c8a1705360d541ae828e85330a4453e829905360dcc18889e48537020c14886f70f2e2b3c53e8aff0dae1d9414d82eb0632243c287850d15362adc979889910e6233214dc29b052229f4a628afe8537020c14886f70f2e2b3c57f8a7d077620dc14d88d71536572c2848563156d0c461aa836f152e28da14dcaff052229f41dd86d701061d9441b883911ae2214ae592f30ace0d541ae8987122e297214cc29114fa2bfc35d80830eca26dc13f8203062e0a6433886930d362bdc54d85090a1e2adc3eb890e85330a4453e89b7062e09fc57f83bb01061d9414c894d07de2b3c41b88d72b96159c0e6898685330a4453e827f062e2bfc1dd86d701061d941ba83e9107222143848543159d0a460418299142e0ffc148429995fe1b5c0418765011e023452783cb136e0a643c9829b15ee09c41368693063e18c418386cb117a235c3a18741078e1574ae2429987960a642368463011a2844138429195fe2bcc1e286d701061d94047808d0f262b3c57b8693052226dc18f86cb117a235c3a2855d0ace) (ReplayFast.packedGroup 6 0x22fc3654dd59c7e09846ea4b7981362de2b65c44f0a990136045804ca9c72194a718862809b01349e456c990c65592a41d4830f695b1e23f942a9b730bf417d82f105fe36e2b62c74f0f315b0e13484af0bf2195c3264dab888636aa9e4c2c3058a103c9e456c184960f12b5fc52b1ba55af697d9452ad7710f479340098012003ca7f56b9808a02643de8a292c555ade2d184cf0841572e06e83492b955ad61238612ad67166c2e656b18d661a3ab57c7bf012d219e43688669427118427d8a12ad2b5a543dc549f8e4211fca1a949f0c4955762d1955cad5b0374ae556ab8d5e0b9a563c40d00a22b1ab54c16b2a73010ca9c56a7834e44f2301c5970c0619dc2da56a5a2fe09147d756a393a607cc4f3559b8b4e566ab50d1ed048245fab4fd69d1ee6011c7cd569d8086010485c55bb82e20b3cadd8098ad372274a295699887a10d48d95697887a10d49504db99b7236dc185523988261154233862b247218a2b4ac84708311ff63e887fcad2718ac31385fb0b713a0e0b2914c9d033a04741830aa147428c0b581772155063e23f818ead231c843cc568f82c2056c0c2834c831f1cb40c7559b848a17b446453818e4a063a38cc7192b3519fe33f9380ad1b1cc433c8602ad170dbc5d75689a9d20252270c8171bd9037e27080df02013ace7598ed302ca3aea939c1930e5a588a8a8d15102d605dc8bb5151a2a205b4939568787420412b42c525276d5a0e0de83452c5154c62739530ad0311cc2958828922f01ac48b567f9df20904771427785660bd413b52b7a8d24adab3ec16d11b159ee035808114c614627a8c49d097909de17982769e973d447a285851e9528b62928a2ca63701140bb931b2cf31c04995567788d21562b3ac48d212d201e24e8806ace70374b38c18101fd59bea3492acacdb1cb423f862cacd705b48b854f18936148c0d694f0acd301ac9ae5667879e193ab32c49d2abd55e621e9578acc7110421a8f38acc305dc0b5916cacbf14dc237565d941a3334678876f19d9596e43d932a902f23c440b84c0a81f17b4a07563b837e4eda984d63b0c290ea61d7930907514f869f087baacb3126440f56578dfa5782a45d48b0c295756aea87bcacab033c21e80c92b59594e98c854caca301ac218564f8d0e1cbab26c4cd004a10b2b16c4cf2c59592e2398556ac9317b430656478a3a151ab22d02b02ca4072b21c44f0a8d57c60a0819509ce57c4b1156418dfe05c4a77563f82e20262b1ec6c10d861e6ab1dc0452915563e253879d0f321b443a89437085a563c9965639a86e1afa737c1771cdd58dea5581de814709640d380a2a72b103c9dd864f296614a49ca56358aa21e9627287a4ac671aec35e8634ac633b2426b8f4880cb11cc032562f88e65102b16c6f72c0d54c60d09530ac5717b498f5629830e55dab13c3fd030a077ab12c43d016656b2b11c4e70aa958861e483871121587e0ca8554ac3b05040ca855503be20fc081549d830e14aca4e46498282139c324561b82e61bf4a775619873a077ab0bd16d227a4aeab0ad453114a1efcaad5613886a4a8ab08c8bb22c5583e2f68085012a1ef43da87b7115a53fc43286350abe12dab06c6ab0b7554863a295210b154c8e991955aac171234afe56098286139c28c560783361552b02c2372371580e3648518a30f08dc8c356018a4a22aa0e2c4ad038a02baaffc43d1f6557f62f686369103220430a55fb8d8e1b0c2bd55f9847a1c1430a443380e210ca324c195020110ce27f81c50af610cc32480aeabef1e149a655f58796100aaf9c6c10a2d57c69b28102abdf1bdc2aa55ed8bda124c40f55eb8bda124c41155e5879e1d8226fc4df2bc9562e388871d2b1557a62a885090f29579e2e48432abcb037c57d55d789f64f7a044c0892bad57862f68610abb31d5437a55d78a4253faa33c30328cd57565148614aba7169430a41378e9e1e6a06dc04f026e036c08055cb8316057a1bfc3e50dfe0dfaae3c28104fa3172ae2c1a10aa509be1e8826eab8715d43cb55b784d625b2a50c4a929411f7e11e87deab5b110477f538f887a4e3aabcc4351ccd4e9651493d291cf4e940c484810a562a6cad688e68ff7004c07b40118ff600440fd55778a560572ab5c5ab0472183aaa7c43d2a4f10d49055515886a1104797538f886a3f9a6cdc4811b351caea7385530e564e3aa86d4e70e3a4e3aa73c5570aaa13949c754458a56511298dd31b0131532e1fd83b2a98b115c234862aa9431b143638071086552760dd815ca2a7454c0b5817722f1454e8a9816d24e93ace0b581711d655236a469188a92f12342448f369ea316042c38f50a9271614910548d848247e2a3ec2490e5a189aa2ac6c50865513e124895ea81b11fca06543588fe18942348550a867148428e916e9ba70b14160815e83fb07f46e980bb2865063e0c7852b0aad501629a9404a86738bc21f80b31b3d50be3db9424a853115c234862ca84b2194ab853e1a6324caa9d9d4e901254e6622984610c594da61d5935b830a0d4a9abc6770d0a16e29a5c6c7023a0c2a9a1c3ab02ae0eca99cc723296d4cbe23f872d03364e0a978c497276548e635585b885331dac14c51a38ed2570a737c2472ad5392e0239526862f0c5c9a1462f862618ba71bc49928f900560448014853727e414d48e3891e238a3f2c16d2aed))))) (q (q (q (ReplayFast.packedGroup 6 0xf1e36b8567078e54821a0c3bf068157262b383c72b914e4e9c9858a97db5decbb08becaef75dec5c985d517295dee2ee85e317d1562622e9588aef35dcc66e4d95973a159c5bb4d7991ae36525fec7730ed22ff26b6cf791af1358e24186249abf357c2a085431ac5357e6af85451ad95dde8f8817502de42a276dcedb1d2a05ac78e5775a3b605dc0b78f82990332042a28c8e9ee30da47b8577388a6115c2be4bffa3f647d42c291f097cb1db45ff4be397c62f943b38be6abcf01d425395e6a1471dcc5fb4f718ee647ea741c45508ca154a43ac8751ee2428c0b98e829ee321d47b8577182e643aab3bc4592ced5dbe36086c30f295db6bb6914723ed5db638086ff251d5dae1239204aed310342d94d859b0a176c2f38c9aaecf176c5e35763881a5a6e30d85b29b0b36142ef8c9e9ef3175cbb14f69ad362c5a43ad76710ea3da40b78f7890eb059c43a576782e2428abb2c767192135f60b890f4992f325c2eb85e50bc2327264bcd7d0bb6177c64b4d7d9926179c6bd4d799af2176c6be57638bc23612bb0cbf10bb22e62b4dc5e313814b86b4d92e11af92f6e2a2854315312f5e5eb85e50bae326a5ebcc950bbe35e25c3c2470e0a2eba5bfcb7f170e2f5c2b58be6970f159c2b28bda96ff2e045bf8563170d5d7e2f68adea4cf499c11e823f1f9d2e965d38baf0a7e2e92baad32d0a0d08361069754ae33082c0569718aebb0bac20e575b8dfa4caabacc42b085a165410a868f27da14d430093baaeaf14940cc887cac7714acb1d5755841200da147c36101d20a3aba9c6eb0eb55ace32f8f50a7ff129435f93ff00ea5acc9e2554189d65502a7bc4d729ed5d462c194f6ae9f1954a5a574d841609d298bc08d095e4c5a0ffd6bd012d07e601f807a800b07fc00281f8ad935b248c982271ddd5b2611082231e214d2633b9348acbf1a2c34285368b3f00d40f4868b0d0a167cb2f563b881e58eab4dd69b192a175464d569b8bc617746bc563b893a11ba36fc19d0dbd28b62738a2cabeb17e42559408a9b711ec439546da9fe5b22a08c4e711cd037e506851881b75b84273819501b6037c283946ca5ff504497f8df2a6a714c4b1d4d13ad36559266ec49f09793366042851d0932536a60cc4e5288109ae13592e28dbf120c12586de8e1b5bac0b6954c8e171c2c337870c87e30afc192830a87db0efc9a942e987e20ba41f64bc197820d7c1bc837717992f065e08bb706fa347a5e0c36706ca2f0260ac37906ce344a609cc1319b230542b58ce4982733746098563183133762b2856719b94cfe1ac837306d6347a42bd5f5267e215c6ae574b80e20712b7dc4792df55d26028806b01013b9e11382211dcd57d639d95f4ae1711fcb854fd3846e3f4a91cc40d247110ce2528432ac3b139cb0e5747887a54526cdc08f1b35035e28e80d691a3126c468500f865e403aa30c0dd28c15a76022969cac03071cb005623832a588a73bd6d91ced4e1e2559386a64b012c992546588d25192ba2c6eb08dd5d0e3e187b7284d541606a81692a09538e0d694e32ae15d060a084eb0e855cfe02b814109d613d2a64c52529915cf60a0805309e95cee2b291f4abdb101caf65739887a47c2b9bc5c52ddd20862f6882128a55cd634585b483f708e40fd573385a609b2b98c64b05a6203aa7dc5ed29f5184e9c580510b46107430984cf2d955cbe1308b18ae5b197ca5a572b87be2a7ab88c0572e2151ae24d946aac0b186ca284d67847e58126b2cd651aa21dac6b35187847e461a33fc67f0ebd5ca63748352a63b05cc98e88f0ae4f010c04a57258b8217b42498636ae4744fc92081ad20a55c86110958287b3191c1ec875ca6df1aac9b751979bd2465ab8fc5ed1c6d5c760b988f10dfa4f82b8dc237047e472aafad33f10ae57d2b8cc3d704e9215e3b78856abeb1d9c6ad48578eea3632149c293065657d21e8c85711890ea617983f307a20ea2b4ac0452d2a0262b8bc245047e4632a6ac5a71f355216a4280a6852f0a5ca6a5715879249bab89c1ad27ba4bfca38571189d64baab87c0752d655c36295818d0aa5572e29a95caae171c842ab44238b46108ab84c59526595c1e028938b083a1ac42cbc5970b695c1625586510c9a1d3c33657038b2a4f9ab80d62501a14ffe206801900464ffab7fd3570c495bf69819310a893023ca2456f9808a101404285212df15bee2778a2cadf3207c3da96eaabd317b43ef558b8a4a4f7c3a784fb2b1657a2b7bc6bf00324eb2b7ac1410e855bce01d80988b3b08442ce85ceade30b5c0bd87eb1031403e3c98a3a97872f0c659c23b046e466a5e1d235048246325dcc16b02e2403a1b8ccb306e22f0c5db835917712f0e1b5835f17853f4e12091da9f0b08d46684f719fa63dc40b48f84addf17ec2d056ed88fe1c84a9256eb82da024ab74c16b04760262b73c4c90236038a3a0c05b0e815b9606496d4adc701c4254932cadc306540a096e082a31f840a85671809e0afc162813d2ce15b6621e96d91c514c560279314adc3139c08156d38a620b0416296d2adbf12ac9b356dd8e5a581aac8c23b1c410b0e04682c3058a103cac856bf830e5afab6dc5f908fe52cab6cd6d501920bf41788229087238b403581491bd55b5e1108d9cadab110c6d056d3837e0582b68c2cf189d5b3e71082371c19261e2c08986ad9b) (ReplayFast.packedGroup 6 0x5940f291348b2737e46fe8447a9ce1cac26d871883cb07940b2817102c6111c2c94e09819e44b22c9c43b2265111e239849d05de12f417f8447225e138c9d695370e560064b844447888244c2177c6c70d8a10aa116c72d0e4a19920f2c17302ca110c8b681e5017640b20f2c16502e6110c8b681e5087611048b2915908e23d420f2c05b02ca05cc221916d2f1645147048e0b00820394048808502c6089c893822d047e556c55387b10f6a1ee412d825d07be4c0c3d9807b0246049c09280e703be0bbc0d380a5088e112c3cf8e13291e164c0f251278caa449c8bc978f846e3872bc6d55b260a4c42bc5c17308860594067916ca26f05cc0b29136af13516c20d57878b0a4582bc2c65729715e0e07882d686630cc41998516aeab0eac66891daaa371cb4a8d5687ad0e0402afad4752be95c9e394862aadfb1ca41258bdcadcb1c3c38d89008e531c5c3948900a85b147437e942c822f045cbaa47f3877e269c0da87f3105d5b5e1db9378ad7b0f9411a8284acb31cfc978863b089e16fc2b684f32ca158ae238841aac2b1494adc48db899e236aadfc5ed1c25373611f8dccaac714749f2551d8b0255caa85c23923b5526611c938d843e56329b3c7890eb94cc636d8340a62b127c25d846e9d0302b49c64e45aa0637ca71fcdf3035a148c06a815182a21f0a71dc49f0a5a11ba716c58119153876113958c9c3701d42e4932c8a7714eca7d48a18a3a4f4c37e858329322282706c5a32c2937962fc8657289d378612290da9bab12ac32993669ba3021cb2c43c78a7e1da41e34a7381d204b4539955089b30dec07884d89b831e04a5b4dbd864236e634995be9b4b286c4d6891a91bb0cbc51d4879879e203a34dc5631b4a1a6c99848718d3a0dbc16a47458a5e15da1ddc3bb0ee204b43a288d70fa51eae08881308d3721e446e42e38d520b8a339c6a906520b9208fc11f2a15136634d82d710321eac43888d509b219cc3844db7aea627e43154db5891a293a211c4cf084536ce247848d1ecd36b62dc86249b3b168c47b481d8bda126c40e4d9180b638da026cdc5009a399a454ce21019222a2684c4cf133132c62df960a995b14742c093e498cf1d3c99e4a1183b6356a467c6f7229d22a671080cf1c890bfe45482ff2d9e5b6471880c51b7122a6bc082f10cfa198c51d865d0d06198434682af0b6a325a36ec8cf21b50bfe36e8e31019e0bfa36ed6e505ff5e0405d8e2105fa0bec6db82752f0219f417882ff1422375445486dd19623a0236ec8a91b6e5e0436e8a1118ce561c6ea82fd05f609d4716867d05e217046308cad0442386c32f861d1476341c2f18d0a915336dcbc08a1118ce561c6848dd51c7e03046c8962b1b3a395c2e088a89b3b17b471d4d919136229442f96fd0f7e5c9400080951b813426bc08a1118ce561c36e82fd05f636dc13a8dd91baa36dc6f185c118c208846e84c678dba0bf417d8db704ea5e04344867d05e236446848de11b26197c113875d1476379498a8c6718ca1db462e4d099b22284417e82fb1b6e09d4bc0867d05e20bfc6ce822700b602a4740865f147634226cecd9114220bf417d8db704ea5e0433e82f11b5e36b41308cb18cbe28ec6584d919b6e36d46d98dbd1b5e36746c88dcd8bda183c44d88a526061efc9888001012936f6113805b015237346ea8aa69b67378c6c997851b665af486d4db59b6e1b7417e82fb04ea36dcb6b8db51b7a169c70e951d015136f66db86050cfa1a342da96d71baa317a6dac6050cfa1a342da8d9308824b9c6eb4a119b6e1a0a454cdb71c7e098424d85ed0c6e22a43db8a051c1a36d45088dbca62b37547104d099c423754658d3150bae176c658861d1a114c566568d0b0c3a178468346dd85e20bf411440a984c2126ca424009891a17b444d885f2c6622943e7930304c2234498880a9050a56841dd80090ad256cc36e95628daf12342f6963326060984468931101520a14ad086d7077600242b495b32ac50b1615f82c526295b5616082bf07fa0eb26dbd6d51c8a03146db56d5817a36de6db97809c8b5b547184e3b8c1e168ca5d4db7819636da706d55b2e4e01147074db78cb2195432e97831c760bc417e822f1c1a3684178867d1476089c7228db7027e1ec43de8a290c2a1dd43bb8c8c9b3b169c6ce57858b4e3742706c5a71c195e0e32e8e20af035b64718577f8bb62be2b6bc2272dad5df644e84b6abdf1ef447b8a29099e57bc30a577b8aea0f6c08e875f0d0e141abb0c3c3021a12fabaecd750ece35dab56d1dd047e3eba47bc04511ee1062851c411081a11542ab84f097eb2f848518bf48b2f185c2cb56938dea2402b3bd6930b6d56f629896ac8b77103422a862b0b75546eb3b895ea6b35d742dc51779f6a478c11b918290ef0f3c3af482b97aa2f8429f8bf68fdf3e1c7ee81691ee513de08a8565036a1fc43f78877105613dc33983409abf5d1ca8d4cd788823cea642cc85251d334e9ac82391f2932162d391aa990356f4148422da22608b48bb4bd39abe2f4a5d2cba51902335c6714c818a8a150c6694b8f990a32042a1853f171d32166428c8f0a822e6ab8dd71b1ffe08e47d04c8199022e4266bc54119ad5486b529204a30f461c9ac4f819d16088c7cb4bef97de05b40b48f8097df400c0b2911697bb1154233862c97a72fbc5e9853f17b9)) (q (ReplayFast.packedGroup 6 0x16442e185d71a2d170e0bf838506aa175c18982b70d7a350467c891b040e20922c8c6a70d4a1a446108c2f16fa30dc6188c2d18360c4c2a185911236081c4098819112a223c2e184390b1121b63c588dc90071e2c1e788dd0d2219dc353875d0c8234646198d430626369203ec28f079e1e2c0ee817f070a2d5c03e8b550c8208369b3867711b901f63c5817f070a07741478b5700fa157443b867714c6177c59e407d82fe0e1415883cf0f160774bcd828f16ae0e6c1ce832f0d861dec5ac8b2f16a6150c47e88ff16960bfc2aa810316a203c4888851329a21404b73830b0bbe2cf4106807d04551dee353900e851f0ac41e7878b03ba05fc1ce839b070a5e6c147875f0eba1574320877b0bb62d523bdc3552ece1dec08685db18651dee19086d31a3e345434987730a864e4c36546b9840e5d8216cc2032ec10a3e0bf838505620f3c3c5979b051e0c541908b4a851f05fc1aa838507360e7436a82d905620f3c3c5979b051e1ae468a8bc5185e1dec5a946b986aa1ae45db8bcd165e2df43b99551118a4dcca67807704551ae636a880316962d6434b87730a861c24469911f2aa10b6652c88fd14d61f5449c428f8dd61bb434286b902fe0e741cd838506aa0ac41e7878b2f360a3c16c8d451a2a2f146178b5307860adc34b80e90402084c16b8cf7104b5d8440942d98dd61bb436a835505b2200c5aa88ff16b21904a6087730a864c54334932f244d200e3ea8c371a3e1dee08686d38d2e200a16cc6eb0dda1a1435c8bb7179a2cbc5e38b7d056e1dcc1e195510402084c43688bc851f1b54364817f073a0e6c1c2835505620f3c3c5979b051e1dec36982d90bba2cf216cc10d05b2347c3eac7730a8636f23bdc17f070a177463746d38bba2e32147c28f18050b6653987730bba31da153c10d0fe505fe15883cf0f165e6c153840302fe1bb437586e30cee076c0ee82f70da61dec3ea84bb05b11f563ea84b90cd51f562378033004203fc85185188ef71b8c37586ed0cee1a1c322877b0eaa11bc9dd80330042141c07f90a30a290f0e32094c10ba6103c252846f262a0b66310866882ff0ac41e7878b2f3624240ed81dd03aa2384201830d0da60f7c3af83d90eba1574a6886410ef605fc16c88250b461874547938307861f546b88d3317e22db46238d870a862cdc34e814f01d25bc23eac7d516760da41b18bbc967747ec8fb86fd0ee6453461d814f17bd1f565f98c491a1a1f545b74b3786c20d8c5f943c3991231a464e8b41166d05fe15883cf0f165e6c48481dd03aa23841ec8403061a1b4c0bf83c30bb631d21e1c6bd040a0a3c2ee8d1d16ae33ec03c82b7021a0f0cac9486daec22ec2147c5dd186905fe15883cf0f165e6c48481db03ba07541ec875f0aba100c18686d30e760f7c0bf828f10da1d7c3ae877b0c3e4e0c30e8b3b017a093259dc6412d9217645f685dd1b06150c6b5486d85621e2c406c253018a19b23bdc09d0c42094a147c3bf05721af4406877b0baa2e646328b45040e0434985828e901b2e2c59d8c6d169e316a3bdc233168247ec8ed8289101a2cfc4368b99191a2d143bd814f0a865e6259fcb3717222cfc62e8b4f840e1e9a5a0c36106c62e6c5478b92966f08cc8fd91db0ee60a244058a050c2a47dc30f861d193105fe0bf8b77181a3004602836123f61dcc2ea8c0f151e301a0bfc5d91682177461f8b37188a2e14074861d151e0d8462585432bbe20643f5817f0122094a5a0cc29184630945bd8a8f1ee230aa412c75d0c821d7ca68855d07b20b644128c471812178c6214825969e2e546348b41192603a4147810d10492d3e5a78c711af62dac68387d517d131c61df82b90bc6342c5f88b6d04060d840a7828f021a37d49854b4f99e634cc5de8b4f0fab080c3d342d9af3a34645aa8d4b178e31c46a2810d0d2e03a4539812d0ee61f546a689790dc62a3c16c81f31a915e764708c32af370c8c1ca8402af3303a434e837b2de15e5e32582130c9d5e56021824101295a0623d841c8b3b16742e78413006d37f637e85871bf906360c69680905311cc4145459a786098424d9458af275e4c8ee4d799af2222abc9c261240d461e66991871f711a6e088869aaf230d8c5cf4cd3a30e334ab44c05125d558b6283954b0af926ce28989b30a2d57ce36395f2a9d3161cbbe93d290d721acab8548b8bda2c1a703c0452ab5380e24796889bfb3e6470545c79ae635d43ba8d5483cb138cb03416583ca05946fc85c701ca3acc89b8163008237f43968ed92c0e138c21e8ed49bfb3b6476f8dfd1da2595476a84e32c0e1bdc76682450b4e522a6fec43d1daa21f427185252a663b748168ee08b8f44dc6fc8165008205c46fe91f10192450c9d791570b8e45c4a74823f0b4a1ef43dc8a29108e1854b1684188b8f37e46fe816502c644dc0b891f101924ebc8ab8e071c0611fc3968557088e117c2e3978b086a458abc5c5c51649171e396960708fe155c234845f1c0e380c22393af22ae10d48b1806b164a156c2e393ed0c4a19acab787972e1614a4997953307fa1c94a5593ef03be0ad41d654e9a286556c8b851798b5651ccb168614a26753a4a13512f8ec61e5a893c6410f2d40b624585851c1753a4aad4dfd82ca44dc21e93af226136762678d9c9bf307940b280cb1d9d1cae98185ed103e003c98841e58886) (q (ReplayFast.packedGroup 6 0x7540bf839b070a057403e814f0366150c1fc82b1079e1e2c0ee839d06aa5e6c21784f70bb62dba27bc2b1079e1e2cbcd817f06aa0e141cd839d00fa0754147864129821d7437593152add10be0a781b309f2150c1df8321021a1e9c27b86d31a5610bc67a44f98b0611448588df91f2510be36182ff0402081c1858d350a0253021ecca47123e277459083130da505f6090817905620f3c3c5979b02fe0d541c2839b073a01f40ea828f02ba077406580bd2ade19b4320861d0c42155c500802b0036020c07f817d085e053c0d9854308a22c2c512820707b111462c1858122e910be4c8899511da1b6c3ea43d9829e06cc2a18b210f4e247a0bec8dd0d4e250c0be814f036742ac0b28f8c82fb175c4c5417b829e1fca090c2b1079e1e2cbcd817f06aa0e141cd839d00fa075414783f903ba0f7c09086410c8e18fc0bd86770ebe06cc1ec88e902f90f6617f86c30c8e191416c809d06260f6452180d087b318fc3238641057201dc06597050c422804504892512a2043418ac5c30fa604c216cd43d015d06ce31f86470c8224d40bed31514021884b82417b85620f3c3c5979b02fe0d541c2839b073a01f40ea828f024202740bd82b104a10276045809d140105ee320878b0c3a188450088dd010625442ea895a82430ac41e7878b2f3605fc1aa838507360e7403e81d5051e0774af2875d0dd60484474817c82430f3c3c5875d0dd65794158979b02fe0d541c2839b073a01f40ea828f024224d40be412185621e2c1e7979b02fe0e6c1aa8385073a01f40ea828f2bca1d7433b86eb03660b640bd812085b324c40be41b385620f3c3c5979b02fe0d541c2839b073a01f40ea828f13961ae20bdc69d0d2e403c5fd412186260f3c3c5875d0dd61b54af282b12f3605fc1aa838507360e7403e81d5051e05f4090892502f61f4c40981b305aa01dc10f822b125106ce0868313026105f698a866a82f70ef44e8417985620f3c3c5979b02fe0e6c03e81d5057207740bc894916622e045dd83c3021a0c4c5d9817b00ee032c09887d30b862f7c320866a82f705fc1cd817912920e7415883cf0f165e6c1aa838500fa0754147817b2bca1d7437593150cd21884125846f095a03420bdc94914020274310825082f305fc0ea82b1079e1e2c0ee839d06aa5e6c0be80e502f22cd46118c4107b207120bcc2b1079e1e2c0ee979b02fe0e6c0be8103099e039403e839d06aa0efc0a7817916d234bc5738ae3021a0b643f487f1105a05ec0d981b50682126428e86e108a10b661898aa3025905e603e814f05620f3c3c581dd2f3605fc1cd817d020603941aa9331105a20bc4d887eb02f205ec048853905b22d34aef83150ef62d9a16cc9b100fa1b6c15883cf0f160774bcd817f0736040c0728355070a0e740ea828f021a1fcc2ae95e5038a28cc50084bb0c4213ac24241c58626577a0bec07d02fe0e741aa82b1079e1e2cbcd82d9085e05f40e28d271ac20c4c074869d2662578c16b417d80fa10bc0a782b1079e1e2cbcd817f06aa0e141cd839d03aa0a3c0ae81dd16d21b6c998882f0fd615cc310817d02ca42c40bd86fd215905f604e817d09f21a422b9c90b0f160f3c50094bd2bca1bac2ae846f0fe615cc08a8b5e8d2302743108f8e838b01f4217814f02fe0e141cd81d502ba427c158878b079e5e6c0bf835507360e7403e81d5070a057421781c5021a053c147816501d234bc51986db26621fcc417855d0fd621dcaf2817d0d0e19dc3758645140213c4a04809d1f1e13e637e8f92838b592c0e28556885f0ac41e7878b2f3605fc1aa839d03aa077459a8c2318820c4c07495df07b320649b9812b00ee01e41158c0487870ac41e7878b2f3605fc1aa838507360e7403e81d5051e0f0a16cc23305620f3c3c5979b02fe0d541c2839b073a01f40ea828f02ba077439d83df099e155416c8983166a308c62080eb0626577c40989f526aa30741e1c3d90dd61ae216cc2b9029e0b645a68b6901e2151485542d981d642ac85090b11bce1514697877d06261a8447282d70f9e204c14482d905090a3e0ae83cf0f1607741ef80330042115407f8557051e1d7433b90a3078624344c2894b15d22a64075814f17b642aa1e1c3c3085d0a9e0a782a6878711542ab8021006603fc0ae8691078625fa217c8eb26be24dc4b089450626286c07789ad2bbd0a3e22a8557004200cc07f815d05721904323828f085e1a444a988eb26be24dc49986bd040e0efc086831309f2286a348c54121a2164607880eb11f510be1478021006603fc2178997124e23bc4bf86db21461f543538992885f008401980ff0786254c4a290a30d4e1ac44ae85d5129d0f0e22a8557004200cc07f814f213e0f0c2178920878703a45248a310db6428c3ea86a714890a3e15c890d15aa261451a894b15d2285408686bd040e0efc18980e92616577a0e2c6210cd901f60ea817f073a0e6c1c2835505620f3c3c5979b051e01f42c88d1d14d230d45e58d4f14ce0adc189810d01d2577c409881926e604a403b86910d0a1bb437586b919f6170c6a5864129820f0c98a82150cd2071412580d08d731e2c15886472bca4c543348621288609c2348c3d90eba33ec3208d4b0b871af435c459180fa0ac41e7878b02fe0e741cd838506aa5e6c401886d0d2219dc35386a50ebe0f643ae855d0c62) (ReplayFast.packedGroup 6 0x172c3208ae31626178c57e876716012c4e4ee88fc95cf17942f38af895c7260c207841304e61b3c0bd892b153a172c32a8643081a18745718a2313ee09ec91d843924792b8e2f3892a953b2a7447e492b82f6260c36788fd12562a765848b0d0ee62b52495c413081e24ac2e5498f8826103c5788815137124ae209840f102a19044e289c90ece27320bdc98305fe09cc47e846708ca1154209840d004200cc20786c1141a05ec2e588150b9e53643208a1d05ea0c041338a3b0c5a1a9c4c78a730806581cb7e83850736057c0838a9d0bca26944d78ae312552a760108033020e103454e8a39129e2b8e3f580f11ee529ce5488a950ed229ea4c7ca0d11fa10344c78a7315fa289c13f918d03e62922539c8fd144b1ddc3b58aec931f27243b589cc82f72834360898305fe1b3c2068a3d02f6187c4d486a30e5227ac4de81b503de2894541417b8d9e23f4586817b16221da456a417b8d9e2c344c1846708aa263c541817b00fa18b24c7c8fd0eee2b524c1c8fd12861b3c1398413081e2c142e782fd05ea0c041ac8a731512100c39489388d9f263c36789830bb62c5a4a1c46708ba543c4a1498b93162c5a4c1c359065e2a22367c98f11fa2b9c360828b06b22b8c367898315f62bd43118b0b96361ddc56e4afb8bb22702573c98f14e729cc58b4ae386660d62539c8fd0ef22b72535c6c30dc62402533ca8d0baa29fa532cafd0eee2b42438c30f10e129662eb8afc948f175cbbf4a438bae29fa519c5d7153928961b5919a941303bc85c49dd96462c9c3b48ae093a3103420791fc931f1034207898f23f9272e5e18fcf1f8208d47cd498f9216195421c898e853f27ec4fb877313c509ce14f8273121526b67ec85c11fc5254e206840f24c61704934490b881a103c8fe85c1240d0a7e14f890b0c36103c20982730b9623f44c882b112a52646209840d0d4a16e2485c40f082609cc2e5829f12162bc415785e51379242e14f846708aa242c154862c92170a7c4d6890b0c3e26424d6c661081a103c4cac0bf1abd264620685d713ce5a847d7429f88ce115414f862513222bd42ea85d9162e26a44e0499184e6104c20785cb1609250e20784130b96103472d8e630b822c1214fc8fd04e648e420784130b9610342dc86230d4a250c14f8b17160a262e2ee89c084e709cc22e84670cae543c22a8413081a103c145835905ea1b3c2e789010c961b8c6d6498388aa104c20684110b7250621acc46708aa099c51d86a50c490a2e178867d147509ce22e8657131616fc48584670c9623849d8864d2a1e11542068b1714ca17542ee8af513820a2c139978513e62a244c183591c9d262e48582791152262a4c7c40d23fd262e22e84670cae543c47e8413081e2c1440a85cf1ed25e5c57a89391307119c22a8413005e11748d086e31b2d242e47e8467081a117448589831cc6195ca874983881a103c72d86c30d821b142e08b0916221dbc1fd8a8292a7254c586490b92161984206840f12e347fc4adc43923f9254e58487751505254658685df139125263bb8ae0921709e4454890a92872c6c58b8775151124e656e8b1b0ee62c5a49aca350ee22932498c0791241249e0b6914890db11944364925902a26aa2e9c20f0ba5247ea258a749237246c4ed835f145d246e1ac835713a523fe362830506121b0c58e41f7802607da47ec8fd087a23fa485c46708aa0924b9348fd91fa487a484d30521b523fe206920891fb10340659209081e598a477c23d23c123b6a348fe891d71d243cd48e99f163ddc0b48ff291cb2e7cb458ba2912b1164b83488382e254e2440c47909c6106a43cc08f0a565b1a43bc58b0fbb1f74095486d8066056c1c78160905f06fca6848258f86211420c4803a8ee4d723f9d10f0b0644223f8d1170b0a44423f5d137131e43d23f4d7971386192a3eac43d1e491e9e22084351e611e3e441854c8efb53ac26044cd8032007427e84cd08be10b239bc17121f51b4e3d28afa8a231b0428846b9a3f608ec8f5469199da33c43b68ce08cdf35646aa876d1ab91916afa847b083d188608296872b6115ce63089c318bd15c618087510b9913e604185e1162513de03582150b9d12ee25a92e7099e168c440854c897308fc054826100024c8a217ca050efe161c37e9643278d0f6637186a30f021cc2004c0092bc10f0e3748736862b1a942d942d9821a0ee425f428f8d261dcc3654231862603a434e837b046106d63c788dc82af055c1a9417f8d6a14620bed5a70c4d05ee352900e82f3138c2aa4115821a0c4c18a407d8f1601f443c857103ba145c289809d8d4e237203ec07d13960f0a03ec2b10f1605fc1e7979b06aa0e141cd839d00fa0754147809d024205e41fc81dd02fa05ec06884bb09720b64b2581b5022a25c44ca88ed01d2150c86842d9ae8a52f20dac02b003603fa0bdc78b079e1b0c17f82d90c8a4d0204ec24b018a02743344115824201f40a7817d02f20ac41e7878b2f3605fc1aa838507360e740ea828f02ba0fe40ee81b30a82150c27c81b507b21b540bd810d022a2d742848b6087b31b0c17f875f0eba18fc32282d90af203442848943262906d63c581d502fe0e6c1c2815d02f2048403e814f036613e42a183bf05620f3c0ee839d06aa5e6c1ec842f16ea34ec086831301d205ec0da866f2b9e1fc2217c1790242)))) (q (q (ReplayFast.packedGroup 6 0x11940198a6702be26de4db88f894cf103490081692261299620690ca926b06740b18e828c5f2ac40788a4c8c43058c2328455081a008401989bf15c21b0c371862f05fe240435686af0aa6041c5548a450a820e9607890f4854724ac47e41cb88261034579419d833a2cd415181cb2b62068433941cb8546072c59a817b11fa18843ba8b1d11fa0e9453246218546072c0ce8b3502f623f449a862114cb1abc9cf89be926b10340d183a12a4227da310c8fd02f610349028b230dfe47b2151c621054623f449581ca854718840e588fd05462b74317c779162d0a8e47e81cb0c422cd40ce89bf0d86153c317817b0826104417f871914ca1de45228a6703e607d449a89f70546066412b4a67937e1154206919b06ae29a4a528d5694cb2b8453285e313692996209840f102a175456a49bf937e2bb43b78ae0937f1de43b88b26926b26d43bc89c48c43072c0bd88fd0c421a8c49a89bf07b2298c4da8771139928fe58f877115b926fe360819d082610441458718926b18843518b35033a18bc2d181cb02f623f420689350d12383c39883a703e124d635186c108261034208871912020f64374893503e6466c1ab8a5b0ee229c2310c62f0b4626fc310896a937f18bc2f281cb11fa1ddc0ce89b508ca115458d462f839606740bd88fd0c5e26fc18a8a64937f10342db8afd0eea2be2317c413081a18bcb06893195a21de457c462f88261044360831515a21dc457a8b131601072e0bd840d0b6e0484209840f14fe072c4988a910c5e26ac40a93bd14ce2a0a317c12114fe24c4548817b081a072c90282ff033a2cd420984110c5e0e9c564871903e23842317c12112622a4453d89bf145e07cc31749bf824205ec47e86af2b621cc454686e30edb1db454a493182f610340e592050242182c4ed8931151a28fc0ce8b3502f60a8c4df81a304a126fe59a817b25b524c6090817b081a072c902860b13b623f437f819d166a26fc49889aa937f26fc206919b2b6207cc51749bf881a481430589db034626fa58dca630d4e1542564c3a507422a4430589da947f178c4d5419d966a06740908a3f152205ec39c83a713b60e94517840d26de2d1453f4a3f824205ec47e840d0b6e29fc64286fd2409072e0908a88833b072c0ce4a09884e2c12498c17b054628fc33641cb91fa05ec20692050dfa48020cecb35033a072c0bd8739074e23f420689312a4227dc3bc89e2926305ec0cb87388c5f10348bf41cb833a2c7447e419d966a2c6c0ce81cb074256c20e5c1cb02f60c5459f46218826103c40a85d71619072e524817b062a2bf434f840d139207cc8d5862111fa1194206845d15d214342c191ad039615e2310c40d0822248431085090d4e13c456480e5022224c43174621924210340108033155a188450443158826103418a4b3f8826103c40a8b3d94b22c320cecb1b13f62cd40bd8413081a067418a8b3c833b1034ad88673033a548259ecb1b15fa27ec5a28a4896372cd40bd87390d462cfc5a08ad1074a0e9c2068b1b167a274a58dc3a5074e1a8c5a0840d168a27cc9de8b1b133d2d1620681f522fd2d062099768967f1a8c0bd872f0e720e9c37188fd081a1dc44ff8b3da40a065cb524b35824205ec47e8941166a2cf44ae894b0eee1dc44b089650d461b8c3974b3d8242250459e88fc966b04844a088fd166a257459ec77912952cd60908941132a05ec47e841308221b044a5877112b22594589c2ff0e320f624cac46508aa155a4c5c76d162d203623286a721451b3e47e8021006603fc083850f12710f2e1e59666853f11540108b348527104c2078b128243103420786cf053e048414982a502f6094a367c413081e048414982a515c6173c0bd86cf160a032c99a8afb13162bd435288dc8d9f0a944064293824205ec209840d081e0a4c4ca920505622b8c33680c50b9e2cf493386cf1f812cf64cf85df13d52656090817b167a103420789f3167e031c4ca4b3f9f5e5dac8f64b3d824205ec22a840d0042076c4f9809f24ce3f0492186cf848e48d2149c12102f6104c206840f102a0a4c155926f266a0f3c36780cb2b1219b459dc983143d2c6e0f8917e92d727242f28afc8fdf2bd43058b1a829f10342db412191fa119422a840d004200cc20783fb03b607540ee815b029e0e541ce80ff0aae04842c980c5053f02f46af412188ca25644a5896102421da44b2414f82f6103422a8021013e0a7c0a7892f0fd75ab4902414f88aa008404f803308ca056c206814f0b271fac3f7429f88aa008404f88fd006603fc1cc8a0d230e0a7a0a7c4550042027c019846502b6104c2068557070e461c4b589d7029e164a4eec9dd16762bb43b38ae896771db43b98b2a854f26144a58a5b054e243259bc10d04612cd60ed809e96631ab42784b2f8826103c32192de83e35a8c0f781f114712c864708a68944b2894595877115d124ae4958b1d96461de45744a9d87b64d324c1d793208525263b98a7a92571dd44a446cf80521174139c1d5015d05ee13986cf130605ec495861f0c362c742f08a9c963b104c206840f16122be44fb85cb102a190c4e28a2303e209ec8c64b138c82172a571c2f526652496209840f124a2a0a54ec61b05fe23f4209840f15e21b142e585cf0c821ca417a83011602100c3b78a7e925705ec4c186cf11fa104c207892b153a) (q (ReplayFast.packedGroup 6 0x491c0658f0c851f23f43c1828f14e3176c1498b0c94630bfc3c38a310545299e5548a65882e2be2526c41712212906209976293af0dac4eb4a3f94fe1dc4580498b93162b72518c6a314d528963568a6a943b104c207802f0b952866355969a94272c7c3198b0493ff52347dd49c98aba158c08e8abc9027204c4e4402f88ce0084017802908ba00cc20797970b3a192a4f9c3b5271225aa2ddc46708261fbc35985ba93c7104c20882bf2d61276e4ed836f13a527768f08261208d174e209840f0ba50476208840f023a141a4dec3210d9526e61908319151926de34e8693148926ae93f843925112696523898f0bc22c224cfca8d14d225ae36d83b506ba0cfa4acc2a30822103c08e95c30a0d0a8e151830315210676181819d16551fbe3f789f292731594566492f86de0d745154813934a0dbc4d5429f8a4e0a7a146c047051909561238254860b0f3c18247a98d425e0a367c4111c750a7614e8e808d0f11d4b59464786e63052103c525040d0fd63b495c8879b129cbc5439b893a4cb21cbc4a12e9d0e0e2398ad886fb0a54b8c41b58d4606d21bdc4a71c350d661e795f686071bdc03e42b1894e4e52154d63d2b1d0a9e22b950c853f1a1c509428d848256ea12ac0412c8108c6020961a841b1164a32420788e657120fac43d2c2507c620395ea83b308d472541c58826103c40a41618bb626f20afc1f1137226940fa899e81e30aa454c407d8546071403e899114fe041c078841714e903c64c88a7f0d4e298c06cc5e5135501f60e2819d08ca104422e840f00fa0c0c17d83cf079a0f2418283f315da29c44cd857d0d52141c5268acd06c65cea03ec15f038a0cbc2018021006603c40b0839b2f3603641cd81c5101a26440ce810700fa25fa0b0c1db02c1073e20684110d4e13c20b0c19d038a057c4c88bdd02c228341d84161853e00cc8c389ff136e08c2078c15f01e20a7c4f9846708aa18ac8c340f182be0714197840308ca11541cd979b0aae1b3c406832f020e23741ac86a512b203c457a8bdb0b4a444a0afc0c3033a0ac458f83f5038a083415881c508ce115422e840f02be0a343268a1d0c4a057c1fd825482bf119c22a82b10c560fec0e2819d08ca00ccad8820711c2057c0ec81cf02c202742328455004200cc153415f87f606742338455056218ac0e295b1040e238423285570d9e057a153c1050aa20692103c9ff149a0de4a4a415f88ca00cc0af8207292a21d44974207840e24bc1b489d6840f0df41b3893a838b23f40e28773054629ec47e81c50ee61194019837b02c6277449c83cf00fa07540ee89e3130a056c486837d0462296c15c86db077e4cc4153882d0aba32d4af294c10c8e2b541038a1486f7076c4a541d387920c8c1c18402838b06741518a8d164e0f3c0e2832303a65e6c20189f7053e0e5c4ae846508aa2b842ab854322ed074e1518a8d11fa0ac449c41c5948a0a8c54681c506f6204a0e2c2a3151a29140e987a9123a0714074881383b625723d4c2a303ba2a32118c3cf0f51074e1518a8d033a2c9c1e784650066204c4fa8231123a074c0ec899302b6257499887a914d108c60ce8b27081e08c4086811113265dec562423185462a3452281db046225720cec8fd0e7606744ee430588ce119418283c92d2506764c8896b132223f43b48ad111fa1da40ce8a19013a2a6250cc417020d067639d819d11f924d6556841715f90a8e1518991126a25ae57e8107082e2ab43538a6312d5283e4dc89bf8bbe2bc24bfcb01082e2ac249ac2a311fa1ddc5128b0b126a25fc4c88ad092ff26d414985d915a924d647e8777020e569c5318ad10d4e105c54c4621881a103c6af45d59432105c50745919312105c4bf43a5954604c2154c41715a105ee20684110d6a13c2090c591146203a448340f1954a03c4520410791fa0484083817b033b2894539417b874a041c2ea86c1033a058c090817b11fa119422a8413081a008420880330d46188449a89010e321ba40af862f013e2524154824e929328fc544493585fe28fc49a462f8c5e05947e781671f0d18be87590a502d63dca310c5d50d460e940ce816302f6119c22a840d08ba1ce4397937d14ce432a1d2c6210baa06740b1802100660362083c5d5141a17540ce8163004200cc1d280d981b2041a1d2c121129218bc5178a910baa06740b1817b11fa104c2068411132a5db41d6936b0d4e29d42a283a492931754351876d851629aa317c5d5033a058c0bd846508aa103401080330c4218bc2878559020e1db40ce81630042188401985d50c5e143c0838a49155a03c4532462f8c5e06740b18621004200cc07f899502f610343b6d20511fa1bf40ce8375081a43d454a91468c5f06740b18621004200cc07f8921149203a45324621941a175647e85d5125617540ce862f0c4223f2317c5d5137e25243b6862f057e1abc53549498546175609088fd151a25240908a8d137e24d453586ab14fe178c2ea89248edb06740b1802100661db456449bf824223f44df8ca492932524548476d824223f415f86af14d61db415f86af14d626fa564c10709ce06740b180210066041c356812102f623f439786e3137e1db63b68a7a926b0bfc544462f91fa104c20684110ef21dbc31786ad09e226fc56e86c30dc60bfc3d2462f833a05ec49a873914ca18bc54ac19d02c6) (ReplayFast.packedGroup 6 0x9040988a1705b21f4a08ac903145e282c541897b056e045208bc92106de23ea07fc0f901fe19cc14082a30c4203e407f87ad0d821aa42098411057e1a3c233846502421bd41e980210052052404080b3019200cc0808509022e1b04354841308220afc347832908ce115422e95b104524df418381c882430a041518621081e03e407f80bd0192119c22a878713221894b4b82510b75045e232845d0e9615da07fc62102920a04151862100ee1d9407c8021006603fc4ca81cf0a26077c08e855d1322045c49a829101e204845ed8876850310340108033081e07740ed828107fa0dac07f8d5f03b603e44068465006607540ad84550aae02f44c88875022d0dae1fe80f9065e56ba140c4650066076c0ea815b03ba03e4181819d132e2834574896108ca11542ab80f908260084208803301fe29244068281155a4dac84e8a6c850303e435186a51269072e0e58a91050228ba0e5c1cb14920dac4fd41cb86e6276a0bdc77112fd03e6209840d053a0de450c82e9053a03e422e838f2e5a072c0bd438f881e553a0bdc02100661e5c0ee81db02f50de610d8b1685d303e447e82e9053a03e40ce86ab14810c6e130804528390ba64c58b1e853b104c2078ae7148e26944c788150bc22712149c29315da24e44cd4293852626142b189808527159c2b58ab485232934483428f881e55e207cc0f9043603e458b421b8826103c2f385db04362702140c2c706f2276a10dc815160905ee07f80fb0a31055e1fe879c81f7119414740f985fe03e43c5830315120a4c1f78b0d0bb62c8a07cc8e1144e03e41b7835d01f629144998a6881f7289c47080f906de0dcc17482ff125623f43c18413081e03ec49789d310da280c13f8813102a0a4207dc9310d8610349ab89e281f3289c17f88e1125623f43c182e901f226dc07d817b0636086c4a58a3502ae2f6c14096cd08ca25e4442887105ae1c1c2d580e515a20a3e35890a285032f6c17f86c30826104436a8a2482af0c6caa884d9117e25e44428156843723841748a2701f203ec0bd831b05fe24ac14788c5111e086c49b8543087a163a10dc2ff11c224ac1748a2701f203ec0bd831b051e22fc4bc846511fa1e0c4db887105ae039410d85430a7e251450390a284370a3c45f8885136e23f43c182ff0d86104c20684110e121c2c36a86d90c0a1a3c0a784cf0b6e1ada0bdc2ff125626dc570895d148a150c187817b297e0fac4c983b7053a288a0bdc30f107620e44d888850f52055e43887090e161b640a740fb944e03e44db82ff11c224ac36184130822103c07d8281148a0adc187817b14d21bbc9b586b115f2055c1f5883b106e26c443892d903e627dc4e2838f10da205410d8a231612075c4c985c31239055e1ea86ef11c20ee40ab899282f70c3c1da86db02f62be42c887070b564f6a2c8c30f2bb623520bdc2ff08261034208817a850303ec17f86c308261034208893102f71ac49ab868e829f51cc99b956a81f7289c07c89b705fe238449588fd0f06104c20880fb082e053c35b80f114ca34849b5853f051e3204140414f91c2289c07c80fb05fe24ac0a788d31362447c0bd94c72aa2075c48e417b946a291418d828e829f0bfc470892b144e03ec149817b0e1618140a742918bb628f20bdc53f12b22b8207dcaa90526176c55040f9944e0bfc470892b01f203ec0bd80f10b222aa418d86930d9622f446389f526c225ac14086ef05211646532869506361b2c45e88bf118e27d4442936112d64bcc14086d505230e2c10d94bf0b210a0652a841714bd05ee361841308221ad407e936b0d1e05ec36a853905020c6c6dc428181fa05ec29c8a6915f20ed434c870911aa4d8449d82b5123903ee07c8a2705fe238449588fd0f06119422a855705022b844ae893314d2299457c8543076a2aa434c829101f6235448e9361127726e41f5428181f224c208bc945082e253a07cca2705fe238449588fd0f061b0c23284550526278c36a874b0dde03e42ab8281022d03ee07d817a850324ec1408a5a92771a4c18d828f117e2214384854312760a061da9378822f2b844ae8a690a860ed408b891d13720fac41b89f5133d045e5848411005211742078117158a109c95381d10aca264a07cc2ff11c224ac47e86c313c61d24377874b0daa1acc51382e914ce29c407c944d2b6a0e844e2828113ed29c653483b515c209e4208840f123a26e41f58839110a4bcc55480fd2b6a145c4e2850704fe519c5114a678d86278c36a82ff12560c6c34986cb117e221438386050395289e17f88e1125623f43c18a7116450ba617488e1951a0a4c2ed8a8290db1bbc47095c1053a21b2512c68f140f1ac44984977842e04e2498c5e714e924ae4958a6b144a1aac498841715321de455442e985d22b8414989598bb62b521f7c6ab14d50ba617f82e912561de453586ad0d56299a174c8fd0f060fbc18d89b9061e2c8c48e8a45126629a436d835d05d220e444292f3056a2aa2499c6c308261044377936b13c61ad453343ef91fa1e0c53982e925ca0fbc1aa83b7076a2564513896f140e0dd4377821b1265256647e878314e60ba41f783b5152a0a3c462888f25ca2a4c55293ef12ee25640e88516954b157421e858c952b0d545904a8995ce29d614989a494e720ec88f828f05262c2420785df086a10f422089c5055e))) (q (ReplayFast.packedGroup 6 0xbc01981070cbe0c54209840f0cb2172c51c85d7147901f60148033020e1e4c017865f062a01fc187807c80ff290c492407d805200cc083802f0cb2242c0148033020e1e4c5188413081e00bc32c85cb0cbe0c540ce840d240a2b544928af12346169c438402f805e10e401989d0806b00d42f385df161100d60b089c4805f103401991fe8053115422e84bd00fa00cc083807901fa00bc1bc86cd120200a43a683050f3100a6209840f00fa01e422a845d097a03f40178033020e0de4366890101e2172c06c840d1abe008401480ff01f61d2c01a8513010204744c880f9015e2cec019840d081e0a8405f87ef2a42507c93e4035806a00a403f897681ff01f403c845508ba12f407e8033020e0de4366890101e2103c2068d5f004200a407f813901020a549c840ff88aa117425e840f081a357c010802904164dda07ec033081a103c72b84391cb901e63638510805f00bc480828f0d560a72017c4110066041c20996e508aa117425e807d08ca10340108029081e19dc3718d5f0b6600bc50e80790a26020406c80fb06fa0a5409040fb9426287a06cc033081a103c4d54079881e10346af807f00f101f6019840f081a036472b807d08aa104c010802908ba086c25e8d5f162e052435380811202205407c8b052676175c57a40d9881a115422e80d9097a103c0a48d5e81b31154206845d081e12f46af843901b103e6019810708ce1154209840d0e1e36b206cc413081a03e427685b9081a115422e84bd0066397403e80f909da24040108029010203c42e980d915ea14247bc40f1806603c408340f9881a115422e84bd0066397401080290102086403e846721e603e405e80c901663f6c91e906b008203ec31292872ab612e43da928926064c1c12c81c50c9903ee019810701f626440ed879c81f300cc083840d08221ab42788711120103c63a4802e81b32824560407d928600ce019815e80f32bd457d8b04806701e401982a308aa104c20781cf01fe4e742e5895100fa26d42ef8ad480fb080c102807908ce119401980f914620bfc36080f10d4e240437a81cf05461154209840f01fe4e742e5807d022a03641c582e280fb03c407c8203040a073c0198a3100fa03f409780d9839e01f4209840f00f200cc15180ff08aa4e742e58a0f01b2169434c807900660a8c331865f02f60c6414c83550396031412b420585fe03e436080f10d4e240436a817b00f200cc518880d1282259428480e50632251c08885630775080e0e7817b024601e42328455004200a420781630a86155c04087a681e301e407f807900660a8c23284550aa201f4209840f0cb2172c07841cf80f201f423284550826103c40a81cf0aa203c6078820300fa01e449a80ff081e110421a8a330a7e032c798420380fa2a8420b8af0839f104c207881502f601e401980f9146201f42848435033a073c5868a8315aa1a6c55e41cf886a05ec03c803300fa29642eb8ad114fe1a6c55c419d9602175c588417b80f200cc15180f900fa104c207838f0cb2172c0bd850f1222175c48a417b888205ec209840f00f200cc151838f0cb2172c33180f9146201f4232845d12fe0a4403f89750a1a082c2bb85d5086a3cdc799863305ae0a4a0bdc413081e01e401982a3071e19642e580f902f6143c47985df122905ee209840f00f200cc151838f0cb2172c03e8a0f082e17944d7407d80f200cc1518413081a117407c80ff0d9a5cb42d9403380660c0c0af879301f100ce03c807d164600cc0afc07908aa117425e80fe80671dec019407d8d9203e2019c07908ca1154010803303ba076c2a8810100fa0ff41818aad1242258457480eb0a82434203ec07902be03e40ed8465006607540ad8d5700420774080878905c601f4232803302b611542a88aad12c229b45748997213a29220afc079033a115422e80f901fe1e4c25e41218afa519c283407981f206d40bd812111fa01e44a44115939a177c5884079824223f40af82bf0d82104c20882ff277a264438c81150a1e14240e780e500f204be58085e5139901e635d828114b629ec55a890d136a0ae41e080790632044409787d3097e080c1028a15165e2b52140ca3f0ee20362090c1210f1a115422e84bc82bf048422a845d02be1e3425e415f82be23f414083d9057e04844a493bd13220ba4062825305810ba60af8739004200cc32482e285af272456a4281819e04820afc12108aa11740af865f0979057e174812108ba103c36082bf296a0bfc30f861b277a06d4506872902be0a0421a919c85830a040af917c857f0b04374828e856f0b5caf18340851f1b0435189008503246c52889d714550806b6c8e1682f71a8c3c0876c8243103c07c86a3024255e45354121881e5d1c14780f908ce0084014845d017a052404093bd038a0ccc32580f90d461b0448086f7081e28ec9c781f50e265b9402297392d2e091ca45411581e205ec48f40ff81f203fc08a8117ab62064c339411581fe058c14082a30c4202f4207938f29ba1ef43ff80f90d821b3420984112af21a3c36a80210052075c0408333038a08640e680c900ee1d944c89699045208041058115056e045c09086bd161a28f44c6836f03d50ade1dc83b712dd048608b83190242265c4c489730d3216941b795dc822f244449088fb022e16942d6830f2bb9048618c81eb021a) (q (ReplayFast.packedGroup 6 0x24560b28bb9202d1ff602382cf03b21ff407b48a782de229a3f1cf5f1f3e3e2c7fa8f770b52059c06a81d90fc6229a0fbc1f701ed20ceb0b9106870305d41f28701265620cc1c049118086010485e42e985d2236400193f6921b0904712490b88fe28b233ac16f1f150b2633a82c9104d241e05080d092074c4c0ec44cb8872132a480d38f1fb523f6125895e91f705940b590a891e70104b1f48e1a17a443c46ac2210485234e89281092381213e23f86251b3a1542166c815059a10e49d7884e918f0934b7648c5a642090a45fc09101a122766f78ded0d1d223e27396232dc2050439080de910b05dcb3c917490e303740c094168f27065c8f8454b8b063fea28fc03b02c1132e21d8e92859b0b3440a429d835a0a72166c0c905990b4621a906a859b10e48f08439242e0b3405e8814859b132c3c988710c6211ec0318495010e181421c8407101e10ec77f8e2f1c6a38cc718918100a21d349f182210086509cb4085a30b5e433c3de87b50f72133c97c93e702e61ffc981939700261b54a18930701ea09740868005059a0b4497c81e303c2152c3d0881f0a3e2222438c439109d21b622091fe909f10d48ff44cb8872411c21d80b3099520e60778b38902b10e4409c43b1dfd203e11b9180901b02cc82347efa6ae1fba3fdc3a72c311fbeb2f85370cf616e23cfc79f04423a1a3f4d7330c991a6634c906e8fbf023ca2e83048b3f3b9c8ed44cb88723bfa071c59f006e132c07147a78f4e3bfa3d4c23523011e9e113822323211e7e1138f808f2710e47d9478d9d7605dc761478b9d9e05b476d478982da3b3a3c1c4c90a0d1e06234838e869308fc04b87bb26321ef451483490d950fce0cd83f303bd1dee0bb91da828713ac0a181028e8b02cc8304711816641c2369c6d30d1d1676388855089ef4f9c3aa874488231604b234349882257e20e2c1c509ee37aa0aec18506920572083c1070b3916462c88f7a8edb194c645474d88f64e2a3a4cf61275e3d6a35ed0010d7a3f8a394d0b52e7e447238cd0b9224223348d6471388fe139cb86850c8e171cb40f2426b87b609aa384d13f21ba3c2c6cc923e8e0f509c8ee415182a251c22ddc0d50b751bd62d189988ddf53cca12454b800a4be416681e103c6152a373c983014d1b6e1ae89f28db3366423f927301661432365c7052d962b7a35ed3af1d351aee0c98aea8d6f1ed425580632606213c053947104b2069c326937527511aa62c28e028d471ddc144469b82ee59e234cc5f91ba91a5611b80430d27161c7014649aae6430a310c3fd04990e3e0319303109e029c1c79470885f161c25b886529d21044217460b8b0a490204fc227013d00be014802e8bef14742c091052ae1179e05e8f068bab17fc3d245d3817a3bda2a9c2270aa5172e04d861d172d16ee0b382e88b5b11946334591808e05d411a82cf03ee08d416793ca8b1f065cb60456b85e60b7a2a9c2211d69152e41385f685d3018c174453b95361204b70962307461432288d6e10746588a286ca2d09b358744b195f08977060ca09446f847208d48fb428f89560a3a233c7052c861f7a232c4ab08c909ee13d8cfc88cb14bc300830488bb1c84bb7949e88ab17ec1bc44178a4a12b418244138e4e3062208c5a31a11103e19182de881b12aca888f6a87df0074a404381846a0b3c3808380852717ac14943d9897217946e643bb8cae092438b94b887271d243cc438f834e09649c3438b86e614da010c0212629047e010811e8713008498b437d80425b6a1bcc02128190dce01086e686d70084a59434180424c3a18ac02114010c16010846e806f008401b4303acae22746da42e9aa06042216bc21900090a9ea7382a70e221e942a942c18dfe1614bbe8614857f1614b5e9067096d0af626b84050efe2114411854d098217aca3c42bba68a146215cc4d70a910a8e38284ba853b4f649b642158b4e088410a42998de60d4214ac51d0b02152a149c6f71ac50a460b38e3e851f1d3c3f4428188da1164ac5424387ca0a2210dc1772741085630a800506de0a22108c70f27f5083e28c80f30a2d082e0c08392840b0aec15e879e84070d541a88370839f1ad419282e483970e8c9b241c5841e270a0ced3970ff505ee9d7906e82c306b424c816d286103ce35880f282bf245cac394bb2d122a5c2859748827317b4a2c412f874654ba090c02128c65b6c47c411d864a51ea08acae31495041e0108211042a00da07fc021101e5d143af40fd86320b644dd40fb8d4a13a44cc40f98082059404c40f1810a14eca7f40d98b461534267962a813f088477a407f88e24e7203ed1270f3900d61d082e2806702cc829402f847a466a014c2432a15008620680290066041c017865f0042104c20786590b9600d410c85b713490086209840f005200cc083802f0cb2172c32f8315004217944df402180fa036403f802106aa56c203fc033020e00a43c6846708ca1e4c51882ff0d8201f406c86a912021bd4078802f0cbe0c54209840f0cb2172c206920515e2182c4f583892b610086019810700521e3423384650f2628c417f86c10d52240437a802f0cbe0c54331865908aa103401085d712a60e2c1c4809f0fd6279a03ec0290066041c3c9802f0cbe0c5403f80f106de01f2078c0290066041c017865f062a1e34209840f0cb2172c59e40d98052) (ReplayFast.packedGroup 6 0x7340dd8f131e963b74110865302da2e5a49cc9392e96096458c8ef692733c4c1108b1904b225b40e681bb172205b476e493788f61f7c29a93f4926b1dac647493388862432498c1752cf124ae35f801900461912490c16f11b1245623d84a70bf2195ca87824907764faca2d85af0b6213742669358921b013474448c5809a2312481c4411e6123562218f30918b0b34425c4431df920260b691348fc7205c867477da75e3fa2026c0b300991b66a1794268d53240c26044e1a8d241ba071ca5706f6140c071433d801650c219dc2371c050ae69d7920c838b24847d8404d817a01320a3c48f202101362fc81c5028e0ceca3483cd009a11fc43c86d901920ae4396892b0cfa0bfc6d642b9a3e2231c19e82b90fc6011447d823b01321ed446a90392382236489242b9a322415c7e2925321c224348a1404d828e01ac52b84fd0a0613cc2538b250b7e0dec1e6946906760b3427088090192013410886a910960ae48df91c7238221fc85e42b98efa0ae243fc51d0b0653da3bec045284e1ee4423877c857347ac928925321c2160c2d4851d02e6130443f82b890973d7c7cf8fc51fe63fec7fa8f770b5208842c184990a3a135c260884b108621243d1885d263217a42b687670a8d202619d81c523fd13860a3806b14ae13f4281837b079a51a419d81c5059a47c406488c5009a08442708809237e471c8c891c104764c6a404c14928d209042d4880911aa59a411488f70666133c28c48d58b522352470d083102e407246ac2412f2a1ef454587ff03b22382404d1eb24a24c6c92944e1a8d23d7c7cf8fc51fe63fec7fa823504420e047bb8d8f1f16090c0b788d9101101361788e71009a0804b6782290b5259a427048c5a3e246a47ed8e5d247a272c10882210e0e2314945477d8b52106490b84d7219d121e26b877c867b47c48d48fdb22ae4a2c91e89cb008605ac1f28221090e026219dc1472db20cec23f892b067a051c19d887908fe5b6403581c5079a143452b850309fa084449889152d3a032448f80990f7a2a2c48f843d206a418482988d520e924c621e8f5a867b051c19d847f2db20cf4495c19b094e0f341778446867b051c19d887908fe071406488c728d2143419e843d2d3a272c31780950f7a2a2c3da8e03125649048d691f511aa4a62495c8d92f0d0cf621e89cb1fca3f7c3178f9b1f9e3e1c7e088d904422024121433badb2051c03581c506760cf40649469079a295c28184fd042210f449546a9a8d21aa2495d06d206a41bc83a870709161f6c527433d887a0cf248ec16d0d335534a6f433d86761a64b6c814700d607140649469079a295c1bd850309fa084419e86a9acd2064c6c7822907f2258c3d6433dad3a0cf48d5923f251a4a4c11b86a8867b5a74247833d123a46b4a8e90b8923b1c1c11b87b7284a490234cc43d038a051c19d891d1256409c836903520c25aa412087bd0f6e2a2c43280c920a62c64110824304b255c434c9074925710f4b6c806b0192272ca3483cd14ae140c27e8211125649948ac928d252605ac0fb492b867a010c8cd9121235a46c40bb81f6923b10f448e491f9fa640cc11d9030923b0cecb6c814700d60714a3483cd1b1e295c28184fd04222474836903520c241bc80c90750482160428e870126392476b4e80c9139602543de8a8b067a48fc9329293048608848d5433d812a1edc4328e032ae2161c94c433b838a10f47d74211894e0bbc1bd865315a6084415441e983d2116c01b42c99fa6463c11d919c83ef123c2c288d92a51051e0a382cd019207140fb924723663f9c93b82370b5254d447b87bd099e1b643ff96dd21fa07648f841f7859a071421e91fc83c70404992821907dd0786167817103ed051e16680c9038a247492391b31cca39a483b8fe7253a49dc11b82210b5254d452e88f725f205243de87b521fa133c26a84d1002607840f187ff2602013c27a8005264a458c0b18193028e53e4b9c833d067606a4164491d859a03240e2832b087a17e483491a724f248ec34a8043046e2c6494082591c06194cb6f858124f50cae21e8fd8838b4ebc0e2806b0d7e03240e2891f08f621cc0358a57271616bc2d884a705de0dec59280510bf2142cba493fd04520bdc17882f306561f7c07981c9299a077c0d28717123a01f419a8ffb238e443c8f5908b258e45d411b8e24923f11ec9c585af0b6221cc26784a705de0dec0358a57164a01442fc96d90fbe03cca3494cd0ab605242818deb043208a4195896303be058c0d2871700fa247419a922700fa47ac2d1891f125647544c390c6925708dca1392f90f6a0034981913b20a20424916491d894e17e448e491f80fa129c2fc839320120cd448ec0e327750e4e2c0851d270a55c20e2c2cd24160b3490696d9019201442fc8393095605243a696810b5e0714af993e70c8a1d540118651134637aa1c9d6d9059a0324028847b123624ac48f874d122e4f8cb4085a328b6133c497891d284e1edc4328a4f12621c5cab892b30ca60ff41c94931a84e1edc43287bd0ffe55c487f81d923e924be925898721bd24ae6e18e151c92376c7368925808608dc2c08e02924308dc8ef491f859a3ec248ed0bb130e46da48dc48b091e41ea48bc05109ba5a0235ad3692995011e023817303390a3623d82e70d6a16c4a9e419d859e220c146819d0f71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc436421195024ca2039c04d088601cc07141f788863bda039c02d0fae01ca0f3c6f3069901ce0398432839751749734073809a00b4039844301c601542c74073918a01cc27f95e701fe090c0168483011650ac2968465094e5b642fc88ff08a204ec9e287430a2e1714353868e81c710f477d409b98aa31cc04d8b9706c20d6c1b48c6b18f6328419181ca80e7090c22180ff005a01340f382690116120ca1596d92cbe129c17784b527ce1bcc1b984c5099e4b9ca1c8055045617e4071807304223d2c0fb82d3046a0884299861d18a514ce241862b194231cc1b485ca85a73c748fa8ed31d7605a41c941f79e22476c75c8ed123d63a84789817503ed09a602680ff088600b40f3808b090650ac3f782430eaa195c1158f0104d23d2c16942698ca61db464a85810b523c9a0f3d6d9005a079c134894283cf013407f84430cae013407f844304861d5401681e71e961f54169c64d046a0b4c1f28289151621a425b9571091e3ab2169c43d1e59079e25385f90ca6543c0c1822b0116120ca1585332db21b4c1698f010c96188c38d81e72809192ea8b93d5171d0b4e25385f90ca6543c29a95250e36501417385c505a6192c1a6878506e11d5621e8f188da7129ca87818300a603740a09421282e501417a85c50fd1195e110864d887a3c2a228c1c70eb215ea1e2c05303220f121ddc77706ba47ea1c4c45118f1038e25380e284d309a4158c183144109a630e92e68313014c0c483c4848702c401641e7894e17142d081e70fd103fe061802c81e70f6ca5b402d805a03cc8c0402d81e60b34905826901fe01340168de501a203cc07f83bb1c6211fc1c485270a5252843aa402d809a090c06880f301fe21e412184a7077644d42fc86572a1e09e4454802d23e20904021816b01321ed40fcc1f9208d090e07991f1048203fc026824305621e9c02682b1045611fc1c485270a52528432682ff0ea91936158824d18a90ac613c88a90561090e07991f10482010c07f8879121a01347918e5d22ae088c158923d2dd21ef45458243118e4a2a07fc0ff04d11146647876b192107e646c921881ff07e402680d103f203cc22880ff0da514160c98a7688a308dc8f040ff81fe03cc90b40ff8c9a0eec23d83890a360234021804d03f208ac07987a7094e02543da930123c214143298b190f6209644b6974b034e070c0e680ff110a11440b693d717122e443f9861d28151146228917518a6324430f8934910b45bc963816d17221dc45ce4505a3c211ec1c48071094e554cb2f9219110a233c0b68504919f114464548859c6224e2326c1f90c9920ce03894068c9b01c425380f3280e096458c91e08a0b2a9c5cb825927e10eee079890d23fd07e607981f91f6509a60798fb283f303cc0268eff01e6243402184a70bf2195ca878279115207e4119824123e209a432691ff08f64fac1dd95f528b6008c2828a568c9b17e432b950f04f222a48ff847b27d61f7c89a9217208e486402d816084d3195c253826912da51fc32685752a7d19361ed93392f0a11ec8ff41f981e6243425385f90cae543c13c88a9017220cc495822304f222a432b84a720d64a0c02d90db0f721eec3d9931903f2048c27f864d251653b48ab816d0a421d0c26785170a9a15243538a3b065e0ccc3bb8c7a9067243407980b90446010c13c88a90cae17e404a87b50f721eec98187b3263247fc4a18833034e221446792bb1be6420a467c2791152010c04a87b5122a47c482389212431221632b82791152250c079902b22da45bc02d9439122a07e40d291f1024624ec4424833808602543da9303128a233ca1c8832919f11ec02180950f764c64a19816d0fca004c97c85a30c4a233c20d4945a0561d048b7494388f6129c2fc950f011e1f7ca048625083e106c00c86ad265a1714a02490d88821b4e02680f31dfd193635f8073278a171427f93df0a5a0842079c0f3086701344a040f3809a110c16680f31df900b66f286570bf20df4292802d0c9a00ac2d885af15561b4a079c443121a01344a280d1011a129c17784332db211fc2fc956923420e2429496e3128e03cc4a1862481e754fc17796d901e6581a4a3c08d094e0bbc21996d908fe17e4ab491a12dc6251412689430c552516219887908865b640268de50562251421e967f008602543da894714c23a7c75988d91d9d25166f286572db2013421e89451e05251e7528ed52a8a3c624a2c4a70bf2543c1be8525005a19340158aab1df616c42d786d38da61c54aec4943a942190c4b681cd29cd1d56a2d88808c9b0df401584a70bf2543c23f947f0c9a1d542e284130da500b61be802d0056129c2fc950f08fe189439387152e6e1b4a158c4a70bf2195ca87847f011a5b0c13483890b8a25b429383792342500c15886a50c560a9403e4433809a10cc4a0c4431dc510ce02684331267110c7804433809a10cc49980d08677010c19d4933888624cc02188c5094e5b6402685f90cae543c4a089430b0210f477d847b128a08cc31494b90fbe1bdc3c48cac928b010c7014943887a129c2fc86572a1e5b64781892b1df525062218433009a3a7a49dc40103bd10ce499804d0866110c05c8581091610f436c8f0b287255cc75c4939aa7e13f42818210886724cc462804d088602e4115893904b22c642198f12927302e449c896d2e96) (ReplayFast.packedGroup 6 0xc3639f8d76839703240e542d5aea61d6c4fc96fe8397072c2218f26859b11fc396819b0492090ea628556839716140e5824300860b341208e0308863a92166c4431e31090e2218ee8839711fc3b2872d289e51f412483fb2ea659dc3528856837b1c0439941b393f235da0adc0c90eca09e4454815b037a00b421e81b2837b47c4ad692831fb61b4c94287010a3a259439941b38eca06ccab684b710ca1edc3bf81bd03965e5416641cb88863a3a0ded19b235a46ac34d8f9a82b7056c0de83fb12f103f608680fc837b0fec124815b005a09da0d9cf4b088225720adc02d0366120c12586df032e189ca628db703962a04510824326ae0b541a9885703aa056a0d9c02d061a57940de81ef01a20d6c0ed81d503ba17e43b795410e9a06cc2d795f328ba0574107435b81f62372186c02d037a07bc1bb8953061a10e40688653005a254c4b080fb14760bd4179827513ba0d6a1bbc02d10ae1f0406887612ea61d6c028830105e61bb4114897528110c36016895301a2194c4a1814901f6298cba441ef88f609241fd86271b6e18ac2d888570bfa28ec50682f30ce906f60de802d03de5794354876e83df00b40f788570ec21d6c18082f30d0a4d5c2e6822925c106f60f7802d12a6283416a8233061a0f7c0ed81d503ba02741e383770d4206f416989610da654d44ee83e086ef30f46ba8b65166e2f82186c02d03de254c186865286b7343c688876b19fd0c3613881bd12c2277468787770fdd0b56506862726ae1a9451d88dd05e60eac9ad83b283df0d54016824907f6189c2d193570eb6215c50686a52b4e0ecc2dc8a3b01920acc0b18193039a075c0c2868b061a096427883c706ee1c6cb4e80930f6a0d6c1c488cf03de0b521bbc6570ca50d9684c858121250d8667385e119d90d7e1af8bab19720d84661435f86be0ddc1b28d1a86bf2f241af8bbe92f300b44fc866f813619bc3bc87711b1525de6b985db1add25d63ea84b092e710d491e496f880a36424b2c03b008a3c8a38dc71b1fe909de4d4827704cd258695f8583258925762c38585251925660f39347011e0c124a9c7610eb60bcc33b8a3a8f1b117cb98478b81221e2a188c3110f1900be13c802e86ff08f41bf44c9803a1322286c6c30a191676294859c9237122448d441388fe104a090c81b024125460479758929f125cb2c494b8916583a395c0870e5524ae49593fe929318146694935805a5c1216cc31905b12076043881c8f0705dc5c344f9a54e459446c9078823724d40bb8948820f13e428b8d6d0236041a082c5131b4e1e0c082494982de3e224a3c1d7041d1cce0bb93e4861319e4342873285f30be4184822e928b47d48f8839324d9250e4a1920a84f7571c13d8c789287161c2c292a692735b6473349359fa2452c0b6926c925f0cac7f3491587ee0ffc0a49500921b052428b477b9f861dec92448ff887a49e2467cce519921dac67148c7918e3fa47ba81691f11231e0b290cc918b491c7e1892f249117762ee8d6e86c70f941b144c58d861bb42624885887a48ea264c4c9023d21e68aa816b24c521b621e9262823f047c2834819aa6a025c0b5916087970f2c13646a98d5248643f8c583242d1fbe68087691a051f5603593768f0b01ac2ba864c8edf5d746b9476d894e0dec3acc2ef0c991d5622687690ee6329a38dcf8b1fe63ddca828f5e8da74a0c2c192848d6b23a40b29645008a44248548161220d06ce0d988e902ca1fcc88341b38d6a161c2c281b3157e1fc235acbef1f26059485846a98b0e524a350c6a10b06161c92946a1a4b2161492846539aee35d43b58d5485ab0f1c6b286a105aa20649b986528ceb0fec35a435b86b641ac94288d922ad195e22185852d75194e61e8a1b16c91936a1b946f06150d5e6678cc506ae32ea325c3b123e10d8e69e8d2306c6356a323ccc1196e0d5c6644515a47e05dc7e044c7808a4f92166c2cd23e1131634784c7098a1452322d6e7006d06f62c38585087a4a32026c1bd009909fe5e78b9704fe2ed21e3cd37184e34a469c83c71a59182e2269765191917e65f18bfd17ca2fea2e5c4ed020515d636394548a97182c8f542ada6960ab42ba979684db5e5c136864e8a6747b40b5817722b114b61b491f087af0f6c1eb864e8a1b1ab49bf44339ff64b048878a5d25150ec61d88ff302ea3dda1d8c17702e2441a1b4d6610cea3fca1adccd714ba1fca169cff30a963fd2166c4430ea90a665e08baf2f222e8204dcd771ae61dbc6aa407380e633443238d2506be34fa039c3df267e3342026d34b286e295a016c073059a482c016809b0116120ca1585290bf2366c02686df0496068c396966d04d3072c1a9824383960bcc1e4937b0765072e1d883af06464dea026c073009a3bfc039802d013617e46cd808b06fa090c8f8829904d2072a14cc269226a411c8678e3f243109a6241850c839744d40b390ce81ff16a4354409b809a01cc77f802d013601cc2c7805510d9026e0399181005a09a402a824300e603fc04584a70bf223fc04d8e310c89026e016808b090650ac0e5829904d203fc169807323e2129c97385b105ce12d4262853706e6026c51081db1f0a478204dc07323e201343d3822b005a08cc30e809a85a750e413441f983f244d20e5c0ff048609a40398e310bf2129c01688ff0116120c0e5942a84d3)) (q (ReplayFast.packedGroup 6 0x3a408683211ade170c3e98128854b014421c86f7091626a415987d505920cb2150c76503de35cc3378ae3266a17342ee8c8a83e75b643b2871703e61b040f78277922e516c3a641f386aa35cc337839f07320e1c0ea81dd17c234b46a38c3d16ca03a41898697056d07be4d48c8b013e110c78b415b8b0a0454016847b0eca35d40d9815b0ece35cc04e88dd0b62106a0bec09d11ba16c4a1a409b81361cfc2c2817c83671d94166417d805a1d940be81b304ed056e3b2815a81370454061848b0b0a1d9401681ef046609dc15082a513f2188c645809b1ad22834696832d03e63e9a196c4b710ca1edc04a9489008650e486242778eca0a940adc15b0ca507be01681ef0b0a030c13b42b3a0023f5c2fb817528723dfa13bc9ff19c107be2c28765022a00b423d82491b6e07bc1fd8765013602e4124827682fb1d942dc8d7707be27e4ae685c702fa0aca186d7530eb61bb418242cd9aee57944fc815b92a6171a08ac15b2432056c08a9203087e02cc781415b861a103c0ad835b04f20b3439f81150eca00b40c380b110225274a318bf9031e47c41f28d5d03a60f242018d39065a0d8c5b980e91eed0d8e8f88171219d0c36166811507520c34202840f02b60d6c16684970e7e01142f3802d0eca11fc8f8823b07ca021489a852302d602643da881f0bd6174c3b093ef2bca27e4179836328f618922e9d1f1226a05ac2e945e7861a0b3408a8765005a179c3b095cd0166070c4b695148bcf0b34207815b03361cfc5fc816524e6433a207c40f059a0ea408a440f82b60d6c1668115061a103c8f8823b2636485a2e9cbf903b63572207c40f241602cc409440f8e7e1d9401680710952103ca0395cd242e160c6bb440f878e485c2c1913502da53dc867819317c10f860b69156878f50cc291916c875302c47d9435b859a045405c91e0861b47fc166c30d022a1d9401682cd0ec2573405981c312da10fc1a9c4391df90c3608a8765005a0b343b095cd038625b44ad42cd82b6161418642bf887248ea121cdb719e1072eab990dc82b70a4c0168115240e10fc0598f06822b072c90c81cb02b61d94016835b057e1cfc1668115048647c41f2827113ba0ea208ac73f13ba1d94016835323e20f941d495cd022a35721d4cd112bca33fa1a9c765005a092c36f819706a602f414d85831a223cec8df83a9043e5d34651435b8396411c0e582bf059a4604b978fb285ab08ec1e342cd82b6072c8f042bf83960a4e016921c842359f48b941cb82b600b40e58211057e02f412191f505264794166906f087e3ab2166c2cd087e3c0a166d1ad1e4e08d49c6429385264a5a15fc21120960b5401681cb04220afc90180bd091a0b34527843f1e890b36431930327863c0a15fd297017a0a4e21f8f4e8423072c2c2848b05260b3405e824305aa084482083e5096e21a4545902f046a0a2410f8e9e8423090c05e819909161614130835b096e21a44318a8b260651aca1181a707c20f9415f82851d9a08cc10843e1817a3be21add54327850b560ad81cb05aa056c8ee42438332120c396824b04850b36149873f0b0a072c3b2802d059a0d6c1a9873f0916161425b886910de4104ad1904886b71cfc2c2876506a610f4130873f09160d6c15f92652ae2218c05e930327863c621adc5852356466cab888672b450d4e241824b06a50b360ad903f02b6072c01682cd05ab10fc2e942cd891648fcab88863260602f4785805b0dcd0a4e0e5815b052600b405e82cd0332462490382d50b0a1c4c21f8ec91e3e0b3c1f28d2d081e355216ad6d9005a092c47e951b087e17f42fd8db10f490b3616692448527072c0ad802d052610f483942938b0a0b54245835b240e12dc4348a8b05260f841f282350512087c2f343e1887e02f478f42938916161425b8865108a1dfc20280870dbe02f421f8ec91e9258c426086ef0822168c149435b810e46bc8e684052ae21bbc43288630bd61dfc422835b234a1c044909679082244ac0ba84cf2e7a43121adc48304961b7c31490c50b46130216ad245017a0b320e5c2d5039610f47ef41cb82b6072c16a802d06b64794825848d0eca00b41309185046e509c89987bd15165af41428bff0eee1cb41388d0e878f0f84a9a435b887a4a5a16ac3c706b60b522dccd772bca35521adc43d06b513c61388bb486b7161424591331f5d0b56016815b03960b5423f835b1eb21cfc24585850eca12dc431885d29e23e0c6bb89f9159d0d6e1e3802d02b6072c16a873f0b0a40fc021847f0eca0d6a1e3c02d02b6072c16a848b0b0a0f1c2788f5501a2098425b843910d2218c7ce88ad10ba253a278d02f0916161425b886310ba4c0c43488ad10ca1edc21c80d104c2238c97882330bd6257c4a782c8878f0b5439f858508fe1d948c68f97206201141adc35b1c050b56245858523120b542c283c7067610f47f143c7887a49121c4d08d0b0e44ca1bbd26123a6401c9688695212d072e21e81ca85ab417c8998f66859b10fc78b41cb92ba00b4ab684b710ca1edc8bf815b0e0e3eba0adc0c302b60b3438981cb06ee056c166847f23e23e7c7bb82cf1fea00b47fc873f1fb61d9416a85a91b02505469c4377839600b40ad843d1fbe16147ef8fe30e7e11fc3b282d51aed072e06481cb2b5a072c8ff435b84660d4e6db8d76839700b40ad843d0395) (q (ReplayFast.packedGroup 6 0x122c0a482f3096e218c9818331047208f445c8fa904fa3d52198c25119c10bce02887d502924ebc098848b0b025c6c6e4900307920bcc1ff83310da213f428c879d0f364fcc1e6850c84fb0ff46aa8b6504fa07aca8f43c9816610543a48087275e372402887d504320e9c80085ed015209840078283290e202c2b0882286c710e486641318872122c059813106c644cc25b8e0b10c600040209303206e42ec08484eb1576448a1b1c131275e10e42c0920c826308fc028848b0faa08640989133096e382c432886910c6000402087b715164c0c04b828902c60f7c05987ad0556069c0529010826316049d782ab0262489a155c4eb079104c644a8051047e04c49e485810faa086405993af084e1ef45458283051209641ef836300d6052425383cd14ae0e9c15582a886c70d8c25c922486c701ac9d7823f203e4244a4480410bda1ef45838a2915161bdca2982890b460f7c9c5836313310e9e0a495f300d64ebc25383cd14ae1db427e83f70ea20d6c154933d04a61b9467883d70ace305a08dc11b00ce110c784411b80ce0acc201822b0872046c271953304ae22e47758c548237116c1d3823f00ae050427581310a2613d4018811b0993064c58144038566100c0334427a84e522485f44038456100c46084e327722204a9982571172315406882270f3e5b8c759934f14a62eaa201c40300ae0504275851908424d3cb7180d08807116c11f822b08065b2462a825707fa109a22dc22b0f3e322c2c084431d29109e115840301a236ac0be84431dde56fc7a4417dac7a05f2201c48b0b0255cc8998c8b044e3ad21e8c1750725046e21c88d508721604ab8811b15ae2b6c43285f70dde1edc3048705012e3f421dac70502ea17da1d3c43911aa10e4245858108863a44ab98ebe86c310e4425432da5ee0762161c50d0f350aae368864f09fa143428c406780ce486a107d4a10586083a0bec2a92a7e55a427e8b2880cf0d8403387a704560acc19692e7096a4f34340868d0b2a487c6c286d10a120aac64384310aca158ca1b8c0b07b605f21b0c067065a1f5c201921f241608ac3d38c55049e0aac11587a718aa0d540cb83fd172e31ec90b83610a86320c6508391074631cc63583b5061e0fac41d911f1546554464f850f0a122d0c643843b0f550cb603387a704560e7c19643618a8214fc5cb83a71941055e0bb95750435047e3928156820f19ecb9a4067817a019c083806b08b60e7c08f938b08a6156c1288360823f0e7c2ca96510a12094467585db19d9041e1cf805100ce01ac212814908b613ac03b8415279a4e2c229855b039e094465c8ce7168e33b434f844507a226f2033c45b09ba0524028839f023e094467380670bca175c62a8ceb06625692033c5090a0e019c083411f873e04c422d811f279904c612889ee823f16542cc84eb09ba05240288077082a047c486867304a2336c5a38cb919d6044418984270262111442a87d888b7132422d45b999c2305c2b38cf087930f24aa044c9829213161e48518856b3fec95292c121160ad48ba445b9332014420e845b0292144c28c80fb0b6a1a2c2cc811e855708ac3d38c8a841f12a4038953f2dc6156c28585950556083a21fc5a72a59103e8df8ff32b7e4afa201c233047a1e4c5104011a8a62084008889e833b05c40ce401380264be21e4c05110e61084229934f16490ea6042903921120ea4a1342b582da0ba20e7c2b5039e02021d4c497281d00c601884c8873f08e411f8f9e85670acc8f2432d84a23152159d2190566110c78142b385660cb490c42b3817a48641599228869305dc1a443638f3a114c2ad42b380a202cc0a4904b05661f541288949134627bc65793c904c2461471c922b0b4e0dec1e68ce726924ff4107435b96520aa21a7c5a70b4a46b2196c43d24050c86afc880100090b36afc91f4856f0984b0542b38872483a155c3730f2a1bac2628304854b1ef44568a8b0f6a397c83786d7252d0a86a7e94f4848717b4130849b1b9a12e42ec863683e709c468241ef8f7a1eec51493190c2506f6416896a836b51ac3e5881c8367011411f95d52ab5056e11e8705069d04a629f88f6813f026c08a8765005a027c0de81290e7e056c4fc93af02fb08ac3d38ca282b700b43b281b3022a11ec0be875b0dda4e6a04fc0c30136056c04f8115005a1d94149873f0e5a11ec06480b903de06d41218623110107be8f88e931ebe23043898f8b05223dda0dac09b23e2045412090391dda2304389912525fe42f204fc02d0eca056c4fc809b013e1cfc0d9858301923cec8df822319460aac4d4866e813f00b43b2815b13f2026c7fc92bf12c2147404f802d03de06d41fd869123e209048e241ef805a1d9433789a90192471464582231e81056e08a8279115200b4094873f037a06cc0be86c302b505f63b28d8d0eee1dcc6ae817d1b1506f6094873f013600b43f881b282b7138c23d9559286904a604d8292813f09248f891c5008606f204dc02d013616140d9873f025200b405e822b1916027c78b8223233104a6016858503661cfc39e876502b627e404d811503e604a49d7876503de0a846b9866f0b5e4cd46b485e3191504a601681150b0a026c0ad876513f206cc39e873f03e60c241508077016638f41528d730cde076c0ea81dd15c6292c41f8be1187a2d942e68d051a5a) (ReplayFast.packedGroup 6 0x22a48f5859d0cae1a5c9d780b31f8e3d6428e8581010e36ec1fe835b0d3f2b6ca368fcc8d2f1674345c43d1f81195e159801123d60b0c2b7859d0bcf10e47e1459d8bce4ebc2a3811f2a661674035855a8bcf179c45486570cea0ff40a495f306b6478c33dc085091614742c095730aca43a233ac43909164924a8e90de8caf0aac324c1930c6f04f42758aeb100a00c428945e79152167404283fd2c7a0d6c21e9245247e14742c085648b3b10e44424013848a004c3f2456f802247822a3c45308be56e2161c01123d60acc2b78547058647842f388a90c520a9e23c84e3110201e42ce80d12dc616549a78947054d18a621c84431e19179e2218f0a8a8f0b0c9d780b31f820b0c8ed90530c4e44fc0c38fc11bd201dc29c91db0e1205c49a842c3a3c222a424591db05863f1c28e87050b0212dc2fb88652eea05d43bf8f6f0a8e133c55d84431d150b0e8ed83a7247e110c78880b320b2476c1d38627228a37a421c924900d6363c87180412912380c3de82c314524974a2985a30bae17849c589991296114c2ad8b148ba757bca9a456f802210f48f043a79bd214742c0815680cf10e48ed92490ef61c142fb401180ce0e9c00892048acb2b6ca36401180ce0e9c314801107511586931817121e10f56482813e86db22b4121435daa9255f45c44343847e5222008c0b3002100be899917e802302f431483a70022019c159802f0686179c9044343805e15942e992090e4a0ff408f82512686588c33941b58a4606b40da402f805e0d0c7cd85a70add0d0e12b802f00ee0db4670802f068641848a48e2509b243aa1a1c02f13e227b424583d5012e2eac3de87b5039a076c0eb8a29182e33345a385610ace0ee41f194cf103e33c43e985f11aae27d4661835d068618540d68cbe87ab1364317436d84ae00bc0c383d51756305c0ea836d23f6366439b436d805e095c66691ed030e2eac6cc836c8c53019c1d391fe8c4f55143da8e008c27110c7824609830e4ca40ef972b07dd17e60a48187265258a43d6971507dd0e9e21e83a68ac72f845ec856317f104beb1184e7025d179e0cd872507fa1e642f1c25125da0eba2eec239047e3ea22e9c94904a2305a2b2c94904a20f521b6c37506da33bc65c871d05cd0f560d3962907aa23e4678856719c10f560d396292652061cb5f808f19c215942b38cdb19e200c41ea93ef0f5a0ffc3b643a7874e486a0a7c5ed029d0e9ead683a7243d170e267819c8b335894823456f8b6e095c67343a7874e004403385a50b6e02f41cf8ce704ae54cc392952b07fa133cbb788f71f3e053c2f6835b1ff1143621a9076874f019c00885a50b6e02f41cf8ce704ae54cc26788f71201004603382b300220e9c28645698fd6436a286d2870a1a15a20f9c26103e515a62218f288a1b4a1c388843924fa4a3c2c0848b017a3f8425b957310c643dcb3e8d8f22b9116eacf81ea874f10f4008921a809701ac11b85a9102e0dec55b910a8023012c1d38067002202f41d4c4431df50e9e21e804b80ce47fcad680bd0023012c008806705660e9c1d4840f88723f621d4c48b087249e42c09133234d0e9e21e804a842310d494e404b80960044a93404b80ce47fa008c04b087a0042025c0671f5e012c00882b300ce480403b848b0b021474ab895732266219443190b923621edc42e813d2b3e116c8cd404bae02019c7d782b30022019c02584431e49012e24585811c1600ec77d40118566019c1d391ff2c4a10141cf85b70b4a08446e28ffb1b8e3e7c7af8ff30442012c24c851d19ce004412b8ff907fa0d6a108c2b300ce0e9c8ff9625073e54d43de87ff151628a410892c11ce639c48df840f0442085414491f107be0d6a108c5a5073e54d43de8a2928a623dc26787b5080a01ac28e850d009e04f455d80810a8608441d4454386f608a419985188a1b0e7c2d287e287ef0fdc39543c98a3a08fca9a87bb26321ed420283c91ba2433c21fc17314ba135c9e843c98b4a23821d3c067045616dcb80843f2351046e21c92a91fda1b648dc4067874e046c033843924210e9e1d380bd07920e9a237c05b043e11bc05443a7874e4ebc1d384e311020344b71859509eb4d3ca28851903ae1552201c79b27e60f6c0ef43a78806019c08d8e7705660e9c7ff957110c64c0c2c080b31eca01440a487d516ca13d48fb89211f1e363c7be81750726133c07789992b6a34b227ad00d02922d946e5807706aa0ff41ad8d55201607aca3543a789ea488a161c14900d6295c1e683a709fa0ffc368851905860aa21adc06b14ae0f3427e835a89eb14742c0848b096e44ccab9886510c61edc42e959f23ee01dc0a491d708b70ff46aa8b6503d604ac18c856f26e620f4a6144038236019c22d8403056647dc24584b710ca1edc27a8fff1e8e08ec86d44f5a3ee567c7dc445b88b60342233c6492395116e03382b30916100c08d96e30846015c27581930282108408185950d664d62211cfb9244655cc86a440380ce046c15985812445085611e82148237100c05e811a8807046c1e4c055275a0f221fbc8d10ad251aa1e4c067056608ac4998e2d044e08847714331abf2108c233427da84e1ef43ff8a29047e088458c85a7042a0a2430a96d70bd107ee21c877c826308842d381fa82370acc033811b04fa04c4179c4391f6109f6059813100ee)))) (q (q (ReplayFast.packedGroup 6 0x1e72055c47b27c64ebc01684b101563884923925120ae438492994492e26450a055c1e9208e02ac94f91c100c608dc11080a8815707a43a685a3005a098405582f105f60bf449c820104ea08a42e082210ae502ae0f48261005a12c423d93e312221d342d885af122e4ebca24868f28361c3c3158233015602543da8b192cfa4492055d29d220e45b40b280aa83d300b4258847b27c64ebc84492a3257e4b148868e7b2e2651248b941cb891a44cc49e8364806f00dc0f4801123d6072c059802d087a4a6c83a972f236107a67f2843d1ff5072e059817b805a4b3484582611632471a01bc03700220b940bd868b05ca052401681cb08fe1c840f4888f159e02cc21e8fe31fbe3dcc7ad862f121e3e1a0e5c2e5005a02cc21e8fdd1fc63f7c7ad858103e505ee008803705ca5b640a495f302f6072c23f8721111e117456780b30b460c2c26784db09ca506c315823311ee490486e90531c4a44fa0e5c2e5005a072c1fe87230f3a1b44104843d2ada195c92041cb85ca00b48ed83072ada1454920923f0b022f840e580b31b1e0734b918c3c860f10f4172417b802200dc1728149005a01dc0bd835507fa1c8c3ce87990d9a1b449f78209054e02cc138843d13062d2467f81cd03d6307a0bdc011006e0b94b6c81492be600b4183853908fe1c84447845d159e02cc2d1830b099e136c272941b0c5608cc47b956d0c5e025c3de87b50f6e2a2c981886506f25594201817b1cc2397c8ad858b04c24c44a3581a9111a0a14ad0806107721fd2201d043012e1ed498187bd115a0984a3595830ace177c31d4379a0e64a5c87c8e2522bd0c2e390847f2be6154428c845f08d6149c3668b250b2a0de2183c011006e0b940598037002200b421e83070806103c185906f04c22c648d6440f881e35f4932440f82ee5dc2185c14900ee0c2c8368261163246aa201d56d252e43e4a8e9290860f052403b96691b1e08641838533081e41bc20191f488b705dc493440f8616499483684038476560a185c5812ae22d945f0886503b607343db8d5508b630f2183d56d20e6457c94b929122a6538a172d1e11f6647fc0a4802d05ca11fc39081e9111e2b3c8f880b311f6011411d82bf01310b96016806907fa1c8c3ce87990d9a1b449f78209054e058c0c280b3008a024c15fc1f90f690ace8449173257e59f4962420987fa0524b3481930166363c114886103bd01a68f880690c9602cc016921d0412420c1308b19237d082611d8209102e03fc2f295832071082680e9721217901a68f8823b008a00b4b3480b31b1e086404a87bd0f6a2a2c03489dd050501a68449173257e24849624037806e01a421c9214806f01a4008802d029200dc1fe872303d21e649f782090566490491f858116ca35d46aa8d4706321b6a159c14903d210e493d8fd924f21b648d34209887a01a201bc43d057e10f4207802d10b610e493d9263047600dc878856100824ecc2c0927908fe1c8456791551c4a06e201bc4391cb649ec01b915510f2025c3da88d9037302cc8344069802201a49458435254901a60a4802d00d206e40f4c47f2b720ff40cd85292c6e5a420dcc06923fe47c47d9847f0e422b3cb11802d11f602cc104406980d207a40dc83fd0e461e743cc86cd0da247fc9c781b9005a4fbc1538163016600b4104c43520ee082494f41b9a3e221d40dc928501660aca0f4c069029200b40f483fd030a1c8c20187990d9a1b449f782a785ca0eb20f4c069037247fa0e4d23d11be41aa0dcc02d03710466325811923e106e632591f1016604669c78119086a491a08cc23b086a41dc94e90fd254629742f2958280d30524af98069250a10d494f4069837200b4059806902c6064c15391f080d306e40a482c50166013c016830b07fa1c8c0ef879912c652ac1ed80690d0a17f49ab81c90c4a0c1c08c81e8861747c429682a7854e0ace91e8fdb24ee455c835823b05d10a9e2969047271e0826a6e87b5260623648a1916311be45ca0dcc181006e1b1c3618dc71ce65dbc39191f102ee158c73a4037ace2052457f80dd009e59cc047802d054e07540dc93f3065201a41858081041200da153caff01ba06040ac92dd2c4e079a0bed483012d0046008817d054e495405e8628854f05f400891eb056649544548439249a15bc9d782a68b3b495421c924c85670acc008817d0ade495492d8fcb0b3a18a62218f148b3b10e4926859d0556439a2cec581091655ca2b7d255058710f4921420f80d6295a0bec17d002247ac15982c300aa478405e820f275a1aa2107d1e10ade110c1074565acbe459a107c055096a022c23e92e709d2083c05e8ea1010e12d497385810a3a159478b822b279a322c2e285df1add15be8f085478872477a161c011058647742208ef686b710e48c742c3817a05f62ce835b056615bc161801123d6151c31485471f8e160428e83fd115203440be8ad70d3d19ee2208e8a8a8f54cc08f85470ab601c40684629802216741ad82b30ade0b0c31486970cf61aa62218f108cf747ac1fe88a901a205f433d4697832628dc02b814109d62c0c22984210a3200949a7932c8c5300448f5835b05860ff4159856f091618a406896250caf48fca8e90dc8c53122c0c9814103be5c0406881bb1e1648fc89f803b0b0205b49d9459d86b615bc008862886b70acc2b782c30022) (ReplayFast.packedGroup 6 0xa3e05984ab0e9e0c1c156846d08d216b40ea88b0839710e4853843903960a0621e927c839710e4382843d1caa41a4004927e839310f48aa4027885a009c32241198b4a121a089d1250b4e35fa02fc0bd00bd029e8b881692215017e8f0803700be3fec0898dc71b8a046439183fd0f321d2c13b803700be029a08cc0a708f647c40168ff928d21d349f18fe71f3e0a34ac281cb1eed029ea34890080bf044c01b805f02c6029c997852523e25c2c1eb40a780be044c01b80a7258205cc0b683ca814f0f8c0b1872307fa5dbcb6a87990e9609dc1f1946907fa058c05980a7037e1eb2053c02d02ca046405382370355029e194816d014e4a0a0d5d1bf02da449208cd2bf02da0e3a02fc113006e017c90f93af01664cbc23f8721159e1494b85819523e2524411d8525005a51a420984db065204dc02087212ede08ec01696e90f6a4c0c0e4884f1c62506a02fd21f00be044c01b872307fa5dbc3cc874b023238c413b4119806e017c08983fd016615740a4946902320b4483b4119805a04641aa807704c209c41404119851e4a8a02fc113006e017c8f8802d016651a408c80510e9a168cb4084cf013306ac488823b01321ed498182ed11be40e40ce901c85db244487e819d236506ae48891c5033a443208cd46923e208ec01680b3026e23cc3da93030232072202fd1f10476017a030d72f2365017e089943b006e51a40728113005a02cc176805f27f2072202fd4690166157402281fd01321ef43da87bb115a4c0c98c829300c2029c290805f0a9a5a542a4858d1116235c286826128d60fd42eb863a814f4a7418d908280bf02cca348061008a02643da93030f7a2a2c20280850a421354268805f103d018624d849320ed017ea3480b30a1a17d42f9826106364c44a358e6900c2017c0d588892b421e8200ac0d50a42010424d85ed010a53843da87b90f764c0c00a881f10b24e5c98c81ab0352102c00780f701ea153405383130d3a1bec131930c87d306fc0a4962682a31254031813d0326077c0d38151000650c21f1c52d119a192a1ebc16b02e20f2e8ba88cd221d0e3e8b988cd22190bb619488cd026d0b7646690ce83934a240e49276836716940d94225847e134c404817d8e9e12540be8097034e1ed43c088b0822700dca3482250226494492393af12e5044e1128113006e51a40a480b30aba01dc1c782dd06aa09c490f921d07fa0bb21c7cff3275e240216ed1f1047600dca3480b3071e0b7484392a1257a0c6c9d7928685bb00dc059946923e20e3c0a4855d05ba420c83b93af05a10b7611d82dd02c6025c1bac36d0f790b7613082dd02e213c216ec07705ba05ac1ba88df21fa458c6cc929c86eb098411d87c30f92281454594fb06ea0a121c7d2a3257e4ebc147c435251108960898037029202cc2ae807704e2487c1128fc524ae2774147835507fa0a02147d1f102ee0a3a112c0370166487c08981490aba01dc112835507fa09c490e82ed93ba0a066828cff1692163418c889329a64d841764225822600dc7d991f1016651a48cb8177044a23cc140921c851f495c92a91f1051e4384172c0411cdd0a3e6f49469248e101c0599057119a450c29096af1039089611d946901660a3c11d94690166157473c92c91cfa4a8c844910d119a025c17291730f7a1ed40d581a90a422a2c9818157260e163412d888d0fea0f8c112828886f31bd46e642dd97c20b745994329a2e6458c815831b22ad0b96951817d21110a3e04b82818f6a4c0c3de8a292bd2421c46f92a0826f443487e901d063643ca089c037016612ac2068113243e38c43a792172c020a041364113806e103425594690166044c90f874f05ca0ff409b96c50d9a1bdc718830b04da0ab414783d71156058cbb9851b27160ca44804365892a0e3a194d4e10f764c642a684d723fd0c2e23495d712cd0b9601b921f09a6044c0728539034a094c8f88539006e0b949658ffb0e721e0a172c25323e214e420684ab01661d3c15686010bfe0b9422c8051083a4f9c9a28dc52b2232f2172c0b309561d3c1568469116211b429c848503aa16b2156c26d07960f5c3d641c18382103425582ad15a61b4409b4113a19e14e401b946901f6044c0f9c973248d03ee027946902924f8c2759541084211640f980fb051e28ea089c03709be103425581490166487c3a7811307fa064c3d682c503d2071c4b3826c822700dc90f8485119a05242ae80770a5a47c4129830705ca23bc0894307839a076c458846b0b590b965d38b2d05bb1f742c641f3809e0ca4199880283d30b742e541cb859e17046984037817a00da0bdc04307d102ae2479674806f00440a48037275e014423d80b327c65a0426780ab23d63ef4016817b087207a4ba4821903e6072c8ea90c7130e473a0f9d09b25a64b5c49291d883d342048de972f257102ae0289681099e11ec9f180b3275e052401695f303d212c405581f32db210e4a248fe9118a3d747ba8feb1fde3e24130950483e711ec9f193af005a3d7c6e28fc51ff20984a24871a815700b425880512d02133c3a685b10b5e11ec9f18917275e02acb6c843928921a3ca0d88c5118e1c3c3158233012e1ed43db84f910ca55c4958907b2e5e46da0f4c1492be60144b40874d0b6216bc48b847b2e9201ac54b8431164a14242308463158e1a3c387862b0c42)) (q (ReplayFast.packedGroup 6 0x226044839d13d22d1c5d580e9197102265b88cef17ee03a41ca8d3680bf022402f8149001201dc90b80ed01e21bdc37f91f10336581c26780f302263e2c7ed8ff51fce101402481ad00c638dca3886071049044e37c86ff047e0d0c0b287bd16662f845d58a8b0eee2f3c142828903aa0e1412e831d17062f240f7833e81e744247bb90f321fa42a411f840511ee018c3038e3681e303c40cd90cf1f661d9411f816517c22fdc5d5839d0ff62f3c079877117f103c68f880f101f63e2c7fa85bb1fcd03ee8f880f101420d0c47d82be81e344247bb8627215103b602f921723fe3ecc0c380dd847e16942e940db830e1d945f080db17ee1ddc3b48bcf17f2075447c957681b7061c3b280db23e25a0ca5b8bf90ee22f3c0ea83872aed036e0c383e5179e0754b1095768113017c004876501b64af400487650112036e027814901b50226027805f029200247f99283253a4aec022955b00c61ef43da883126060424a38916d034e59cc044820b058e47c419c837e80bf14e405081490012037407d86fd00be50cc07880ed039a044c08c86d322ae546461e4113a2123ddc85490fd047e0ba2078c0a1118e164c03186b480bf017c0c2800901ba02840a480f081f73fdc94392c310fe442a07bc51d2ea103b63b280ed22123ddc87987f30a3a131a078c0f10dfa03dc07681731f6503b629c876516662fdc07d8bd509ae03b436992852ac63f6a07dcb310d5a593a07bc53922123ddc1e490f281e35a5c94340dd80be14e400480890292064c0f480e506aa14e424280a10eca01dc06e86f7043a1cbc36a83730dc61ba4258863101e203dc1cf80fb0206133c089816d1201044e8b79157224a16ac45040fb8eca0e8c1cc965c81e32ccc5fc8bc902560f043e989f511ae269c3a388d92cb503760c985b701ba03dc37e80f11afd03deb358ff681e31694089816d1fb503762db8bf717d61bf494385a9238502260c9814903d2013c3b295cb01ba59cc39789e5028a1d7c0448a3b10ad02260ea81d30415017e29c80090eca47c439c870107ca022402f83b1010102268f883e50e0214e43b2873906d202065088bf680bf00240a4804f0eca1ce4b3991f107ca21c41918d5a806f09849124009817a017c01b80f1006e017c00496d901f611ec028841f0b5e5a040a495f327ce1d2c38787950f3214240ea857a80bb0984a1393270f6a0864981808100b24c42004c00900be00dc21c946923bd002602f8037001210e4a3492108013017c01b8009087251a47d8400980be03ec0048037087202cc03b814928d24ebc07b8dd9210241e480d834929c2418c02e87b507d20ff483f9301205202249ee891903d62a1a07bd469087203dc90a415b839603d207bd3af28d210e4906848f28d208fc21c80770692056c020817329c255cc3de87b50f721eec5148a8b115a4c049cb9319039603d407b84d31bfe017207bc43903820fa4121916881eb148406a93dd15de153407a80f707da0c4c0f7c82d1546533a0e5c4cf0a7e4eac4cc41c1847e10e49388e510dae53ea02ed4e102e60524af993af047e02cc255874f09a601741fe96c50dee1c7c0f7830b08ae5dccbcb875303824f7a0add46906c503ee02f8439006e51a48fe843d00bd017626981a510ea4d42004c05f006e002402e96fb01f610e4a34924881f7017c01b805d001203ec21c81cb02b503ee004803700be07d4004803700be01748ed843928d203ec7e1975f249d07d621c815ba8d2493202ec009006e017c21c94691109002602f8037001201740ad81c983265504506814282b710e40fa81c908720bb40ad41f58872072c147400382da1f94001833c8397064c2758251129233545d5854119c1017602f805d006e03c621c94692429017602f8009006e017407841c9a8d254c4954415ba8d254c47f440f1887251a4a9888fe80bb00dc02f805d087251a4140405d80ba00dc02f843928d224ba02ec03728d2002401b813d03260ff40ef81c7034e017c21c82c5119a02cc0f4805d01e210f483440f1847e123ca728a29087203c40b681c881e308fc21c895717c2025c3da80f103ea49fa02ec3fd2c7a02cc255874f061609b2004c03700be072c8fd805d2df6002421c966e801310e495b8439047a0d24004405d839600dc02f82ad02b60172156c439256d017602f8037039610e402e94691fe101760e5805f006e233409e855d00ee51a48fd823d10321edc432843901ca45ac02e92ad02d612dc0ca88771665056e02f8037039610e495b85390e72056c8fd41cb80be00dc0e596fb08720ab418382d11ffd0c1e156805f087200dc0e596fb11da0ab402f8439006e072c176d6fb016651a407d84eb20f20de495542ad80be10e40e58037055a0a3e147843905a302cca3480fb20fa4ad4b9791b8855b017c21c81cb006e0b441568439047a002638280b328d203ec6df8f5d00123fba168c05f087200dc0e58349016651a407d906307b249c2147d4691fd9072e01b805f03960a3a156d4691fa10a3e21c946910d9072e02f8439006e51a414080370166017c4668439039651a40e4813d01ca157403b805d065638040b587bd0f6e22b443284b70b162234551812b166606542429079051e090c95541cb8a72121402f8439006e23340599469051e072c8fb92631fa2418c8a59271080a537c29087bf1039) (q (ReplayFast.packedGroup 6 0x463c7e192490086161c0e28e02825710e401a40fb813e494a074c0330a8e00cc0f94035a3c200ce0598035005e04ac016800900664ebc21c80bd01d100d6017802d001200cc09580bd087211ec0288149275e4f8c01a8fb10872017407d91b4806b10e401a8fee8257203401993af005e00cc05e8fb3052650ec03088df0f861edc089c911284e024c8df8173217903ce016809f23823fd4b9792c4806700bc0168009022a03cc01980b30872411421c80bd02263ec41308439265e242c8f783e504760b54142950721e1044e21c80bd265e3fbc938927f07ca040416a40f3817a03ca080c261242503ce0198439001200bc059802d01e603a67ae903720f241fc2c380e881e700cc21c8009005e045401680f31f6210e490680fb891e10e42c395730d2a42ea079c439009e04f44668fb1087200d402e91b5234e011424784390b0e1a549d9816d224500d68dd8695255500cea9391fe805f00bc9d78035006600bc079800924aa496c2c380b320ba123c05e8fcb055655cc87340f38066167401ac02f275e002401a802f01e600cc05e9469020202cc155811301f6108a089c113211e40f436c90948227123c19d84668203161c2c292ce81e700bc9d780bd001200d401980b308723fb483e91b90d2a4aa201ad21b006702f401793af005e03cc0598009006a00cc0a494690d4204047e380fb1f921bf425b88650efe104426784c4820304048c99031232a1bf424785f72ae605b43944101848a010ca578e030f6e4164a12905a81e700d4019835b006a00cc2f380b3001200d40198245008610e482a8693249100d68f080338066002401780b3275e00d40798f551f42123c4a4842e81e700d401793af016605240198009082a08e4079974928d2086407d842f1ffa161425b886510d2218c5028a8b10ba0a242c280770b4e344c35e820f25ea1854279844f0ed615b207dc48f09163d8a079c009006a00bc059803303f610e4217848f1eb900d601793af016600cc004823f01e603eca3482ab006a472485f8041205900d611f8035028e10ba07dc439236a40dc247842e81e74ebc0218dfd205a03c4a34922081e310e415c403581da23c426787bd133228a42d193d2806700bc019803481df052402884eb0326050c4cc8101058e168c16b83ee806b4ebc90b403380121d941cf802f275e1bf401986fd073e1d940e48035217a3e7ca4480ed046224440b987bd089e28a40e593e4806b00d42d393d3114a1efc1a18fb2806b3ddca1385a7274a1ef2019c25701dd00be05e8035005e0b0c01780f11f8246340219717006a00243b280331c0610e42a59469247500be01780f1240900be01780f11f5d03a6246913280bf2a2c3d18b250b7e09f2017c03501e200240178439037251a4059903520de010c816402f81e2017c01a800912b651a43b2802f01d25a7c8169202805f51a4247895d005d03be39c8cee80bf03c493380350012017c7e784391fb251a47ef848b29aa0b0202fc0f100be03bc3a2405f806a10e4078926700121d9424780ef24c651a45ff8e03096e010443290eb0f6e363c02f8533012d03be00486ff07ca03c4933876504ae03cc67780ef0e7103ce12b8cef199a20fc18f81db06bd03c621e803481db05cc37e88f104621eec2279652806b478405e803481bb54d43dc88470f7a1ffc0279473099e078a06dc8d300c646ca044c5ab0ba50206b1291fe80bf59a4b1182e12dc100d601a859923fd00d690d80350012017c0448fb30102066c06e91fe810351a4079823f01b60104583844f01021b4c98e92828103113c1a187bb26320202044c05f001200d4a34876523e20f9411e86ff01123f6c7bb8ff501da03bc7c580d5035a059ca1f87e71452574a077c0090eca17e40ea8257199903b639c82d31ae9022600491f10dfe0f9402f803528d21d9407880db011203ea06dc1b321e502260b880da80bf002401a81490eca363cb34805f032607a416280e91f660864050823f09720222074c193029207a402784e72cf5022604480972a6a0f849414089843251a403587bd0f6a2a2c15982890506129c52b83cd06f60f7c12c857509fa140c34789670c9e23e43ab86e307e20eb202fcd8f00121d948f886ff01d25b845069608806b486c7d9803501da002402f814900ee08fc077819b01121bdc9c184590256044c05090f321fa04dca9a84950d6d04ae11f8149037e0b741a187bd15161822044c23f219e0d0c02080890f6a2c1c0ef9303089e069c0df94712c2103be076800901de03ce37e921681df08fc867834300821eec583931923fe113c040c43f242d00d6076800900be05243b2807723e20f9411e86ff01e204ac7bb80f31f16059c29c855d010204bc0ed854f16b633346a8851901de00d4691412f82ce2f3c5998be103aa27a42c48b83177e22340d482cb074904ae00480ed23e20f9411e86ff025623ec04b87bd14522a2c30a85e5051104ae00491f10dfe017c3b280ed07ca03c4079c1bf0bf103c639c864b010103b602f855d029201dc07280ed01e214e4097839f168e3384877812a81e33ecc02f80ed0012485c11f8193119a1bf40d9915724ee14840b68bab17ee0e740a840ed919a00243b291f10dfe03a451696232dc2114c35787310dc63b5c0e387352b6219ba074c00923e20f943b287390a5a020202fc05f2435) (ReplayFast.packedGroup 6 0x140c5698da9094e2c941bd93af017a01443ea946902920aac12b957d04521b4428c807d099e13a437b83c3023a4e9c8fa91f70916382c2c091f2823b4ebc1b8835702c6025c3de8a29023a050c88991cb0bc201040ce41438bc2185208ec349072648a2017c03300a2002ca3487d5017a002404093af23e200bc016874d28725a04146861d0c362a5c32596510a1202640ed87a902372ea42ed8bac81331e5c9f78072805f02f40178fb2801700cc028809902360474016874d2d0250e42d184cf017a07ec6d984391eba3fbc7e88f751f3a09840ba823504421ff40059484823b046c04c8009010200cc05e81fb08723fb47e88f9d010604147ba411b817a3ecc04cc0330292002404095f3275e014417f8091013210e408d802d0e9a5a04a1c827705920a3430e86170c3603ec08e874b0286418c938805d233904760289681099e50e401693af0962512408e8875128903ee21c80fa8287567c0bb87bd151604dc3cb85090af607344724137829257cc1ef8a9f12290476a1c828d04ee4ebca248875034a0a6449686f32811046e0048033010202646d48667020a024421c93af00ee095c08d811d09a621d40d28097174e1ef43da87b90f7628a49809397263204dc93693a721da47dc0ad914a826f024412b8da9087204dc1a480f0826f46e4880822106b9047621c93af23ea4abc1a492a682370264019809108724ebc08d80f1074e1604831833b23390416aa087872b6213ac9f1814900a2050c08281cd2ee502660198091275e01448f8802f005a1d34b4094390b46133c3258098805f00cc9d780090102199c08e841500ee00bc048864b23e208ec04b87bd0ffe2a2c514876504ae04dc26981a5174e051c2c6817d111a214c22241478ffe2a2c5149087042a40e209bd1c1042a4b0a017c033275e02440048081023a192c8f8823b012e1ef401993af005e147490d812f812e1eec98c87bd14521b2c0e5821a823b47c411d8091029257cc9d7805105fe4f8c275954108a6115c4cc8abb0f0e1b4429680970f6a07e43a997732a02073408e814282531224a894089848a022202fd25b249a55c4a34925e8067017c01991dc81b709048bd405f887a4784019c0bd00663ebc0598033208600cc06d805f240e5cbc8bf405f805a129c902917f284e017c3de4033817a57fc21e80b301b600cc094812ba08e4604b97921c825300b44078045243646042d4955b0ba61ed4a348163030e07e206dd54f12e1013e17395b105be0c8c33b912e809708fc47b4033817a02cc06d920101b63ebc01980db087204a4027907320d21234097804b203255cc2c084e080970024040843920d204ac119823b00964182097c03320e6123421c9069240a08fc18185ed0256406402094e12ae62c1c2c094690549013e06d8033009e256c247946921965474901404f8252036c019895b027a013ca348d8f025e098402e912110d646b2097d1af0db24a5a094c03301b610e40169205025241a4097901929c21edca3488652ae241ba097c23f025710e483494691b1e41bc81395710fb64f02094c00901b600b401980810252123c902823f2d3e025470587bd0b0228a4902895b28d203741a782cc8253002401980db010204f44ad804f28d21f546c780dd0a86116c2678393240503fe11f83750129037617f84a7164a190432180dc81f741e421c92ab00ba46d2079c2611f7503a67d382611ea9036e21e803281572b4c3cb4083847a0b3c11085a7064100ce05e800900661d94040c66d005a19aa034c39f046e470a019d1ff016600ca01ac5a914b900ce7d980332a4e51a40349047005a07f4407803480971c8ca3496692af60c94104403586aa54d43de87b515164c0c01a8261262251ac14295a1077252fc41d8b191c3256ca01ad469257e47141598d8f0b52297488640338012199c040803528d200cc945928724ee4a0c7ed822520d500ce01a9469120200d4a348149001201dc33685b700660d541fe80aa806b036c00483cd00d6129c99694d90c8218f452b84fd0cda121417f85b701ba095c8f880351fee3fcc7ed8f9f073e169438280ff010633a47bb830506e6363c29b4035a3e2012c01a40dd80d6295c363850306f62b4c27e84a7265a0f34594807d0d9a1b44347878504520d1cb3483dd0ce607341d6404b9b5247c4a9a87bd0f6a28a401780dd210e4b0c8e18921009645c206ec5a52bf1036e0a480db25163fec96592c7238e17742d582b50866060406e40db9f6616dc0a4807700660d541fe91ff01575a5c1cf82110b4a23dc26793090dee02ac5b18d5303d62f4c0e68c388157169409493088137036c81c4033a3e200cc01ad287250646a4a5785a70f7a28a4afc4033a3e236a4a9a87bd145200bc01995f92d2d00ce2d2921a805f1ffc5458a29257a08548df4009806a4ebc01a802f006611ec9c585af0b6202cc05e80e9001203cc0169469299a026c05586a11f924964ab990e481e700bc0048035006611ec0748e211c9a24ac07d40e9806a4ebc0748035005e00cc23d938b0b5e16c401680090eca02cc05e805128d21f54a66809b01560ddc10c8a63152e04ac0798261071240ea095cffd0b0e25da079d327218256548e440e9806600bc00480bd016651a4079809f210900d6019802f001251a408a4033816602f407493af006a0024019812b20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3d32041d545035a1ed443d800301260a54000836705390186177806080d711ecaab406188f616c40304069869a1bc44ac4067894a1afc27f93c505de006403a93ed0b9a107c3428457276e15dc0e3875d2c7204ec587403388f600ca030d41b0fbd0176123811c80a339043fa4033894a0bbc495401389560bbc1bd84a709fe4f1422885c5027613dc3a1400b894e11f404592e7096a0bbc08386b1279a159425a92e708fa022c9e284652e05002602e8013006601ac030800b001202041fe80510faa019c016872329b61d340e7861d152e01a41d540678012020400580dd0ccd0186030805da8d2004e02e80bd05e6004a030c00b0066192402fd4390d2d017601993af001201843338081001600cc041805f01060024040800b00c2199c391803308f60ff4028805d00d6536c9c581cf0c3a16bc04c405d8106019c01993af0012020400580610cce1c8c019847b07fa014404d800900c2199c04080330016020c02e805f8e460ff402882ff02921d34af982772d0218743a587970a1219cc2bd81cd07650176041801300c200cc42d80b3087201440a480fb00be160495891b700ba41ea041c033001201840824067802610e433a924a80c302cc0418033001602f40048081005a019c06e806100260d5403b8129014e4934924918f21be010c12294af02e655cc3de87b50f721eec2c08a2926024e5c98c924b0396134c07a9140814f10e400940838066002c05e8009010200b403380dd00c2004c21c924d231e0914a5787bd0ffe03ba033c3fd00cd018605980090066002c0408013005a0184255874f09a610e405e8083118e03c49088013087200b46b380970f6e21943de8a290066014405384b70892112c15040a7802610e40168d67012e1eec98c87b9272e1ed498087bd0f462a2c5148033112a0024005808109561d3c04184d306aa01dc0e580a7224642ec02080f4814f2c6413e82590b7e24d2030c91b0872192490780f10b02017e21c91332ae642ea009c0bd1f6602cc8f080090102002c02f86670e4600cc23d801307fa0144030809b80d6536ca1c81cf271618742d7946901331f541d5892300d34fbc451965080c34a8c030907680cf11e40cd8725159e019a02fc0130016002404080dd2415004e05e8fb301664784095805f0016002404083fd006602f4016801303361c94033d53309de178c12887970ce60eca02fd1e10066002c004808100be004c095405f88f24e02009c0b300120204009805f005a0244034921900ce134c841910702ca05f2033c02d012201a482384d3005a05f411280a680bf004c005800901021574016809106aa01a402f83c700ce421c8418ddd1bbe591481c902b203a169c0bd8155227a23243de87bf077e1b8419f85ef1452035c41686150e0620d2033c55d078e2444048806909220214203842500c6044c3de87b50f7e28a454587ff2606207c102809b021251c4983822122da45c470290a9036206bc12d828901ae169c2f785f10c2a001438194a280bf06141fe87ad034e044c3da930328e2411a009c00b001202041fe813d0326017c033921903be069c0168099210e420c81c902b0b4e08840094099805a0244034817d28e25d0c0d54083827a13acaa086bb112a0fbc4cc86d1269e0a5c328406787d2486202fc00b03261094019855d0c6d011e2d38004801702cc01993af0066011c05e800b23b60144004808100be199c23d94db2716133c30e85af0c36019ca1c828d0faa51a449196510a1202640ed80831f8e3dbc1e88fc88107036c8f181770235019e01980bd01063f1202fc009010200cc023800b005a019c15580bd23b651a402f8fc71f963dbc1da8fc880bf0bfc1bd806b094e15d452b850315a601443ea8149164a190405e842523b6095c114957d232e1b4428c879709d21bdc1e1837106ae058c04b87bd0f6e28a4432814300bd019e0168033017a002c8ed805124a249547e287051bd205dc03390e1008223cca7787bd0f76113c51493190c2a5adc2a640678016476c0198047017a3f140bb802d24aa37a41bd806b156e04bc8a1404780664ebc05e800b00ce478401980090cce04dc23d91db00a21d3420e85a3099e10e49248fc321be011c8c7413780ce00cc0048105a876199a041c47b00a21d349f1841d232224442d185c321c1019e01993af00160024040802d0066041403384d3010602f48ed8875087249349248fc3228237a4097c521025d020e08291db24a2495404191430a4202f48ed80331f8a37a409740678012020408280bd00ce476c0198fc524a2495492980831bd21474097410580660414004406788724934033924a823b2b7c227815681d313bcb0f4083817a0ec2017c3750685002e01993af00a2002417f8081001602f43ea9469005e020c016847b0e9a50e4b40828d0c3a186c54b84cf2ca2142408e8fad04324ebc028809901d2051c7da40e987be04dc143823501d1051e4058a8b0f9a1fe443495710b223e8a08ec149023a47d40a389870b0242dc19d9016828f467c93a805d20c9047611d8099026e202c3db959f084d020e01780330016052400480812be60bfc333837b041e140c569811d094e2c941bd946900a21f5405e93af02920aac12b957d1faa08a4368851900fa13a41e18fad0c8e3ed42c090051f46020c7bd411d85fe0524af9837b041e) (ReplayFast.packedGroup 6 0x1c85441fb800e44d20fcc00722e507de003916c83eb001c8ba41f3800e3b620f7c007228507ae0038efe83c7001c71741d3800e47820e7c007242d072e003920a8393001c8ff41c5800e48620e0c007243d06fe00390468373001c90e41b1800e38ca0d5c007254506a6003929e834b001c87e419d800e3cba0c5c0071fcd05fe003929c82fb001c7354175800e4a920b3c0071e75056e0038f4282af001c7874155800e46420a8c007238d05260038eec828f001c8c04145800e46fa0a1c007238904f60038fda8263001c7e2412f800e371a08dc00720ed04260038ea88107001c82b400d81520a0c0068083101504162528525060903be0038fb281d32a742bb40db84f6036a071cb791821020e3fc813080fb22e47df406b9f4a08848c3828280cf1bdc03e405f8b4e463a003c007096601560648008804f1cfc053400780d6110c21c8efd000e122c22580550886009c0978e131de1001e22184391dfa001c0138605094e041402f812f0211017e21e805f00aa44cc4a0400781c610f402f80550872009c221800700ce0f64753400781c610f402f8055004e08fc003808301de4eb444080391c1900be756802f1d89020e221843d00be009c08d8012800f001c221843d00be09e40138605096636bc009808281c703a424680e281d30d8401386052dc603a40b1813d110205e42ca9450827b554c077c109000d03a6b7185bf2aa612a4038802701c617b4003843d00be015411f844304f21814259809703fe03a43de85a304b228a4456888104e6184431a8f4b0dee1cec333879881d310f402f8027047e025c3de96e3115a32c2071c443087a017c21c8f37000e09e401386050966554c041cf4f0b0a029a003c443000e020c246848b292e554c7a74083800e10f402f80550872009c11f84431c1612dc09e804110ca21a4227851b0f6e281454588ad0c1e184404b86f70a7a058c071814304b221f40748f30800f10f402f8055004e08fc221808310ca218c3db8a052606522404a80970002001c0b1844f0a36184429e80e326223a740778eaa81c73b240778f48800f10f402f8027047e110c04188650f6e0254003808501c503a6254974b01d220cc2918ece81d33d140748ec4828710f402f8027047e0a0c2ec960a827b10f402f802700aa382c00380850886038ea368f0680ab01541b040a78cce004202ac12f0886038c7448055275a029a09bd30307ed029e053810988863c0c2c08f00814f009c21e805f0886042425b8863260621a454588650ff2281409b89331e06367c6d180a71dc6169c110823927a600141448283061e0edc12d83eb10761fd4ad981af014904de2218e9e825f110c6d0801282574f1400992e70b8a19f42da411b8236364a094c5a71dc5038e05884431d11036e0948caa814f009c21e805f096e21943bf8a050661022e1ba813e804f10e422180271df901862988304804f184c2218061004e1f5c0714027804e12cc21e805f04f20342030c06108865b64045806b1e0201542c79439096a133c7818ef907a23ada045c03301c50186b6c8443004e0184259802d087a017c13c80a7096600b421e805f011616047a78ead1d2e5cbc7784061896600b40198060814f3aac74a8eef2d9224f47a4408b887a017c74f8e8906763b8a041c4b72aca123c7584061887a017c7528e8f1e565cbc774402788863c1403096d9096600b4013806b8886038a030c4432db23c1407180a701c611ec259802d00e212a4a50808d087a017c13c80612aa650e4b71953f09fa026404194092cbe14dca6b85cd0cee0dcc37993f104e60bd41534061896600b421e805f0256038c23d84a92942023413c824d2aa650e4b71953f09fa0264a04851b011620cc49b81bb00c2096403580db0c5a133c28586f703be058c0978e9507263a5a097c43d00be09e404b95810f76594cb64408badc609341158875034a597c5c494d70116167a095ce89046e3b8a094d4471991036e06d94a70f220c22013c0552a7e13f4a1c847b00e212a40468027083d0476466913082371afc9e280590b7e4c44a2b82b682271afc03a8019004a129417795bd03160d140a2864c8213123c2458eac804f018401340fb83362b6202fc4431df6110c1a9844300be03ec02a93ad1e0103ee221805f01f6129c259802d1e0204169d684e31102006499685c509e903ee454844300be3c0407d80a71e0903ee2218e891e0e56fc77140f1837e58a2077c47909de48dcaae855881bb066c03c8447276a5c2206dc47b083618b49cc82ef27d1035e9f7829b0e460eba053c4e3275a2204266809b8b5e16c4271847b00f252c4a2d405f80be07da04cc47b0bfa4fa4bc4408b895201c44b6827303a20d2c1b882e302fe0b9a041c47b095201c4a0381bb030a5b8c974821304de056400e841e80bf110c02f835280cf10e479b405f8752110c05c80c31152017c0418e8900263c14781957110ca1edca578ee28027004c0334083896600b4783405f818622a4744808b0106017c04c85811e05026624695731d6d022e31880668107020c744863100ce14e4188848d1e061604ab993b300863ad2041c0830a725cfc045975f0f163b4c29080990b025d048fa4099810a1234a3680072765022e7468e850e0a05bc2fb97411d2d020eb9f848d0a7250e47578e9923ee3b7c8a880832e82)) (q (ReplayFast.packedGroup 6 0x1a6c7a9865915a60aec36888ea8207050457f84a70302022c177876d019e0dec065835307f20b6c081822b0ab60cda025c4a70302022c02582ec81170bfc0458dd28097050457f81810eda16940d9804a85db050457f8181019e032c710876d1dca52b40d9c4cf0206146416d95b081a311040aa809101a20024b8040d181920bb2052c3132409028e0aa803501ca0284051831301a248141bf865d0cb2032c06f81b31e42396472a923b250249e402d803b044e04fc11f86fd0f6a1ee43d88aa7116e4c0c3d9825b06ee02920d9c37f01a2032c0d9437f83920346051831302aa00d405084352a9e197432c80cb01be0dfc0228395047e556c3de8a290b4a110448193d31e7102fe00480d081470c6c05191fd014602fc0d9c43b1df5028e1c28155006a02fc05181b3086a0dfa06fc4e7032a11ccb8680df09b106ce21a83930b4a0e540d9844100961bdc48184cf0a8a1c1441581931e350e562208f0c87271284aaf438f8122241a1c5c0cb00110e1606782e886ff110479a43799af20ab21bac6bf003200940a084ff0a2e201c9ef81cd14dd0be617c8e8e86e33a242208fae832b06542738382840f10ec7d8415582aa03141038fae862b1e7c7c042f9886a3a4206fc1412dc2139ca9880de840f055406580c508823a220aac3690012028e1ad81ea807b139c1034029858a00a411e8154806b0c6c1b89205006a0dc48654035806a0de4048803d05f212ac1b8805b03920dfc18a83850f7a1ed43dc87bb0f464c0c3d99319087647f427f935305de0dec9e280a308a2164c2df838b044e01ec09187430a2e133c36485e90b4e46ac1ba91b087174d4c710923f23d644fc09d86fd0a42453c3a14389899e1d0a18ac315070f10ec8fe4385a9c2556c91f437f819e07221bbc0fd00f50be61b890cb06e2480c01a837106ee0de406782f886c720dca5f42f989324bfc04896ad21b61ed498187412262069c17c80a10dba48043dd931902e65d6c3dc87b304b2128401e805b0876477411387b104b6389c7148e2b241247f403d83df0cb24e741bd8123024e5d8415484592c4e22f437b93710fd2193c12988990ae237046638cec85f344c423980772d7e0d8ca5286c50d021b0417c933b192d0de61bb80c506e23eba1bbc37103910dd611f80ec857719641bd813b0eda0ffc36882bb05510dc6220803486d3030c077436388e612840478acf294a0d141b985d486c3030c0e94035817e3bec05f8035086a3bf205fc0bf0196072205fc0cb2caa0022044c6d10a3100d61b88efb01120dc405f83611d8e3bcc01a8f4686c302fc04483712caa3adc2d28361048a205c78043619dca0da4777408986e23bec1b88f0506ce11cc1b880bf094e557c9ce865d0b6e0d8475a8eb91d9602240d986ff03363aea1b0c091094e557c32e84730b4a4e741b08245011252bc98481630336061c0ed87b51192095c1b19301089e337c66583bb25dd0d86253955f0cba0c541b08ee486e3032c1b3436989ae012a1b3c05503d502fe1af81eb017e00221b1cee10dfe3b4a1b0ce070f7a28a411f84a708e64c7c2f58f03068a389476743158d7e008c23996652a8e149418a435f8196031474440bf817e03ba018c5c500610d7613c800903d50d6e22081c886af02f40f54353803200942829436869f0024143434d80765bac09f913e869711cc1b5434980b6147a1a3c4051c6d0d16047852b06090cfe1c58304867b08fc077433b811e58ea051d39d08b219643a788b501465de219cc603083d0cc616690da86573c44060829682af0adc0228156826f217c09b4061893e0182194d5bf028d0c960048284864708ecb794321847a387218fc2f300823af218ed6f91da103d60b480f480d701ac7e5401582d2005209bc49b026d078612081e0813f157404f403188d21e32015c02b00610c6e1cb802c86271954016431185de25420f0c04103c10c3e24d872a861737a486d421986e61cba07fc29d01fe0862184c23f05490c1e0b2809282bb14d40ae408b88ae12f2021d6c90116010c1838309046e5632184d5bf24b50c1e78880ff1e8d022e8e5919301163bba181d0db11e23ad217ad3c303d5055e0ab80ff05550bce78580ff1e510b9e21d95bf249900beaad87bd0f6a22b4981849b11a204dca35873b05ce00ba176d65505090ba6b2a81c8815311cc054403f807e016c10f87ae85cf069cacc422184c2237ca2b97248153198c25e400d844208e4006800101510036110826104720032074c0e90af1001e003864a85c7001c3d442e1800e1e9a16fc00712210b76003943285af001c44e42d5800e203a169c00711d10b460039776859b001cae842cb800e1622164c00725910b1600391f08587001c6e242c1800e3fe215fc0071fed0ae60038e7a856f001c74942b5800e3e2a159c0071ff50ab6003858c8557001c79f42a7800e4a82152c00724350a8600392c2853b001c885429b800e48f214cc00724ad0a5e0039250852b001c7f94293800e4af2147c00725750a360038ff4850f001c79e4285800e3c8a140c007250d09f6003928284f7001c9424277800e41aa139c00721e509be00390ce84db001c8844243800e4432118c007220d08a60038ec0844b001c887421b800e37ba10cc00721c1084e00392888423001c962420f800e3d02104c007257d0816003915683fb) (q (ReplayFast.packedGroup 6 0x28a498c80d90c2900a601a80030052012c06580cf045612840518471097a0bfc00980c5063601fcb888949008e00c405f87bd0f6a28a406a80db0b464bf4b15841f09ba13a400d8967043211949f385a10c820d9402f822700fa485206dc6150dfa10ec90a40d594523c2437e81290c2900c60018035094200a402580cb08e212f417f80130061012e18d847109c658bc56c80fb2a6e1aac0e688ca808f000c01a84a1018a033c18d82511292032c1158471097a00a403f8315133a314c06a8fb5008e13a410c804b18b103561a584e32c5e54dc2ff9604814757cc0e895fa80633c0421d920c805300a4001803508e2128425e80c5019e0c6c065807f2e2225241288031012a133c05f87bd0f6a1ee43dd80a315161ffc98187b32632016c01d80d523d6089c141828900f6391c86c8e43231648b412d83190b4e07643a082d906c50356076942d21a502fea57830281471eec784931901da50b476240958a7258ac039934903ae2b2c5d24031800600d425080c5019e0c6c1288949019608ac014847100fe5c4404a805b0076436c3de87b915161ecc01896c900f6314c4ce812300e613a410c8c592306489c8f187772b2d01ce975962b0a32144c00c81070d4a28ec9a782f70736141a018c94921b61ef45458a2904a2230427195370b464d24018861504b21bdcb038555282a0d440ed975501b601cc11386a323f502560658f0109c654dc97585a3007202543de8a291e12185437f86f72c0e3be2018d48f08961b72014c003006a128406280cf0636032c03f802904560c54018407d8dfa11346548c8f013a1dc463e403188e212f44a482511f6a26746298047099e13a4018807d0dfa086462c407d8b4e3ea2023d62b18a24d2429f8acb18b100c67db88a11f7900a6001803508e2128425e80c5019e032c03f971109c64bac1158315007200a402d8f6d0636138ca9b9349006201f45478257282a15546288c4f03ae20e2018c4e32a6e168c18d81e503361bdc4a482510c2a31445c4889f01d656a2014c35f000700b400182a480170154051400386ce00d4001810f2f02004a001c1c50016000c162862702a1000e018800b006a01541668003050e02fc21d81a8800705440d68499006a00c402a8029001602fc001810302cd00c6014800b006201540fd804704da08a41a48230808f015400581eb25fe0712014c035275e00a4b7d800b08f2138c07d82c5048e00c406f87bd288209bc0fd80d50f6a4c0498187ff15b2058c0f5805b15ca069c4208047043a0dac2f58254805300d423c8a37006a4ebc00580310051037e07c90db045100a60f581c503f64bfc137400b86d2002c0778035005a04ac0e9810f06b9002e1b4803501be11f451b8009006200d43eb800b058a00a40a682dd05a20a8a005c009006a1f5c018802d032e073c0a8815305fe002c13781c502d20354b898e450339054e11582e1172e05a41374151806207ea0a6c1f704620a3c148816681bf0da40048906817f13ac02b8421028228dc2538193099207a4012956705d500c606f80a10062024405f40fd88760a9a06fc0df26a603f206fc02d054a00c4166803501be100432d80c92e7e09e445488c101fa0aa437b81eb00b6073c16f80950f764c643dc87b30f7a1ffc0a381c504de169c111851d02e600149e7807a821f10ec0e54047844a05441678046820710ec0bf40df806a5cfc01880df059a0714137971d038103f606480a3902a072a018c035118200b401884ab2da653b427d8369001203f423e81830562028c41782e10456093c2748391171e073a07ec369001200c49a9804d8996062a018c0fd06d203bc01680310eca004417f803508fa060c00482b1046612d497384dd09d2168c11581cb094e0dec177831105c2140c284850b15a6077c0d3804d066e0b1c0a381c503d600143fb8740806300d423e84b509ba13a40e584a705de5e040479167280a020401840fd86d2002440a40478446011a06fc03501a323040e740a3895614c47b583408117069c935404b8dfa3ef201ac0350146129c0a0804b09be13fc04580d08097012c05184a702aa00d405080d10636037c0c0805b007603f40529295251e12f424c816108ae45749df8103034e47dc0bb926a81fb05540c0803b00b6028401a80d1019e037c02580e5029a06cc72f8e6122b64904946816d0a425bac11f87bd0f6a1ee41138a8b26064c043d9828300f60a2412e825b021e03f418c926b02a61fd40de8f98836705340aa81810076016c050803501a2033c06f804b01ca06cc1a681610f7a1ed43dc913f1bee37ec54593030f6608fca00874104b6089c03d80fd051106ce91f83d522b105360c0803501a2028c067815500960504072814d02062bfc18587bd0f6a28a454587ff260606cc92091f5042a1c620d9c741034e082c0f393be83030344065804b1df503460e4804b806a050405184a70096137c27f80d101170dd417796f5278a145c22b852f09da17149ce828b0d1d012e22080a1006a0344051831b01be032c0aa804b01163d347a38edf0f121a62045c03502aa028c06880cb1e06012c06580cf0142037c0c0808b1c0e1ed4b3e8ece8303032c780408b9e263b4448e8f108097028418d80cf01be0dec25382ef019605040c08aff0096022c3b68f4d1e8e3c5417b8ef3284e1eec98c810323ee) (ReplayFast.packedGroup 6 0xae00a80d4803f00541748015003e037a010c0df002a0d6c06f8021093625f43e187b729c20054020809301a20592010c021002a000c06f82c915660a64b2a802b00624bfca0081f90f8623043db94e1041100c600a96550056000c06f8031092a1b741228142806306ac10882b9002500ae01a82128043005406f802d004222a4018802b0f6a4c0c9839401035608440098441042500ae00a802d29c2082401582c51106050a018c01501be126c4be87c30f6e53840e780df093625f43e187b7002a0104015953b058900ae997801501be063c385816529ba081497f827a8043037c13c8015003f01dc1c7401da78a1afcb878104802b037c0018021002a007400f803129c21ed4981802b280248aa015c015003a007c001922b01be008400a801d003e00ac01894e1000605cc3da930325fe1d040d380370876040201bc687093a11d413c80770456089c01b892917220c346ca4037a27248cc8c48185070247e2018c00325a200dc1138499000625f43e48a8b239a08dc141402b803a007c001922f01be00ac24c8003003a09e4050823f0dba00c40218cd91305010e01580df003a126411f86dd0006008401b403181be00ac00e8499047e1b740108003006e00ac06f801d027e1ed49818741035e126411f86dd04b609743dd931902e61474bad8173003a037c09f87b90f6608fc001801f1c7a016c02080e5044e1ec403d812700620fac028883a806308fc03b8705006100ae001801d003e38f413c80150042037c02d804125a239fc96a94e1047e1ee43d982270876110455387b100f64ac494b825d04b60494093849d08e2209c25f84bd112620dc3328765055a01741f5401d819e000c8f4801d019e037c24d94e10f6a1eec98c87b90f6605cc93581a70f7e0054001804123ca4bfc28e81af225a00ac02191db05ca479c343843b23bd010e3b293031c3e388c24d897d24d6069c02d9627030a0ff4091807b062e24fc40e91e70cbe2f3a015d1eb1262160c39f91db030a05743ad8be6803b033c07b401581be040c24d81290116040c00f802b08e2337417f80130146033c24d849f0042000c06f805b002a5cb400e852f28ea58ac97e93e72dde16fc2e883010eba15ec27991df085221443db94e123c5007e07680de803b01dc1158003014215e427d82710132502408591eb04c2089c4d04015805611c466e82ff0026033c081802101be016c03b8087002a146c02194e10f6a4c0c98880952bda0b9c8c740158056033c001847119ba199400e82ff0026028c081849b093e008406f805b00ee15e42be875309e61cec3c38043045653843de87b50f7222b49819397262225f404a82590bda58cc31a85bf003e133c53e80152259007e97585190032007c10b813a803b11c466e82ff0026033c24f808f29da14c403084fb0a0258b437586650ea604ac00e968e825711c419c4129805611c466e82ff0146033c081849f0042037c03b817302ca023ca76806109f60264021402b819e040c07580030142260c015410381d6000c903800308e2337417f8013242610ec06f40ed81da55fc9e140f78042478a015c02101be126c4be87c30f6e5384076923e804300ac00d80f701d60e1c06f401b929a149423984e32a6e4baca20801b0d56165c010402b81ee00ac00180df020610ec958410381ee033c015853901be03b421d924a81ef03dc302800308e63d4424e82ef01f603ac067802b0a72199408180ed06864a5c3de84e314522a2c3ff953323a608548fa4103a4c256fc8ca40f7800611cc7a8849d05de03ec17f80eb019e00ac07b92410206497a07bc00308e63d4424e82ef01f60bfc075802b0a7203b407b92970207138ca9b80f9013503ee17f9685278a551c07081c7112e58e2070d6852a8e13fc0e889c68057033c075802b01c223048ee40eb8882037a015c0e12d7e14e4076802a81c3037c97f853900060384076913881c3037c97f8e0880571574239800301be14ac5678187294a230407084e509b603ec07b818f0e421c543ad810302e203ac3da93030e82069c994802b16fd040e2398e5324d2506c19d843724e103ee23994a50a56061c0708acf0aba000c06f8343047e1ed49818741034e58a499493ef0dd200ac5bf8c1302e20e448fc402b804a136c23986c72a9600ac3d283450b360e6a07cc4fd0a4e593207bc003245d03b606f805b00825e3498887c30f6e03b407b80f921b609e406f8237088203ec04887ea81f711cc06f88c109c603ec8e892ff225103e607b80df00b64c443e187b70082063c18340f781be016c98887c30f6e03dc07c80df088232ca07cc05b12124c4207bc0eb11820594b79823722f903b606f8279012245dc70e40eb82e20c8a06fc36701960d9c00180cf01b23c1a06dc1730f1d036677b972f1dc5035600181b8817f000c783407d81920e2a02fc5a51b99012e004820e805305cc0b681fc800700d400184a108e201fc25e831b019e00a402582ff01963c1402f801300f9025621d924c80bf5c4406580c51f723c148c3825104560254267805f044e314c9148583246101f621d921080bf497c8f580f721cd012e0148003006a0314067831b04a2488c23884a1097a0bfc18d807f2e222304271953700964bac0399349020e00640a581dd03ae4dec101855523ee099c023c0dd118500c605f87bd0f76)))) (q (q (ReplayFast.packedGroup 6 0x168c30686f701563ef200bc0011f62005c000952300a6147404381f10f8610ec00093111d150086001802080a700047db4021800200840188fb6807300041b8403780023f9474780358e7e00ba010c005002e0e2c01a80010142008413080370cbe08ac18a827118c500de00b838b0aba00d4000803700023ef201bc73f0b0608ac18a8c9112a627e4af28c8d191e1dd463c40218082005e06780058066030c00240098b4a5922002c05f000a005c0e9800901aa0a940c482330041001601b8005038900de0fd80030072157406a81d3007e1f1c443849b035a00dc053403981aa074c01c803f84c24f0ca11800903e500e60e980d5002e1b7c162855d04c2000c05087c30fc207ec0d6816f114e034c36f8053032205041e28233282e09c44b180e2802f074c0048017058a0b8c06a80219c3a07aa00bc01703a603541308031038a09bca8281fa802f017c0e982a504de120c125858f00420ac401c805d0012035400b87c305e9005e06a849b010e2114030814703d6072410f805b278600fc20284c10f8a039c00b81ed2b19018615e81c880bf074c0a380d529320d7202ec51d0389010e15b9469031500c6000803101de0016002803106c1001602184410009010e13c838b03d600c60628005088200c2020c0011f5500f6001803580023eea018c0cb00023a22002c0010062032c0628e89000a00c4062801f05fe004c0008206806300141b38003037200c4019c00101dd00c61b08e1d046628840cb82e3058900be02d82610c71008e0008fae8043060c54084ba800b00047d780c50391000603e80230062008406f803b000a5c44075802f27861f0c3db80012dd60472000c0eb00420014b88800100fa008c23a8a2d240100be01080cf01d60084002971123b90016075800100fa008c01080cf01be11d40188005005e5e3c21d8cdd05fe028c01990ba805f437445480330876437a010c00504de01f40f5800128720d6a000c021000201f40118005005e0a7415580352df60a0201ace77086e0104153402f804200bc000807d004600142398a2d012a439a010c001004200d403e80230a4a20a40b180650dee010c123803d1bd211cc24f80310c62253405482af23f6042c18283732d19010e01885ed1586025a010c07d03d600c4021807d004600042f6803500760724273852508f248dc43e94410b46058c0d086f701260b1401087bc808701f40118001005e22a401a954f0083139c03c852509fe1afc9db95470a2601d41ed8134806b0014137803500fa008c000801b000a1104865403580fa008c000801b08e600c431880051d7a00742de402f800200c424d807d00460014050827904c200d411f86dd008208a400d802f008a0c7a020c0350062126c130823f0dba37342d1827900fa008c0008525012248dc02081570509010611f882900ca058c37b809725f653ea01ac00100fa008c0028035055606547634035807609e400080310c6201f40118005006a018400d805c806b0004018807d0046110401a803d1b52387201ac281277203f2000c041014201f401880350002010c9e187c30f6e22fcb888091088215a2021c03503a60104b888001006a11048ee4041806a00148648001007600c402d80050081000601a803100fa00140008ec71d72154c25c400186ce00c403e97110086017c000804526223ca41b687c880bf010c1b39711006a00c403e82f300be3c12021c3672e2201f401180350062126c7858e211e2a3c4402285ed086a39bc78691db02260c7201ac07d008600d400280d12402110478040d1ae224342021c1cf006b01f401a80cf03d500d602182a5088200d4b888043240900d60218034812b033c14e4043819e010c13c88a92caa01f401180310076021c46680cf0392004c04a87b503f61484af681ca812b5bac0fd4031800601f405f844100fa008c00280951be243e40098030812b0354b88920681170c240e94061800a03fc1214041af1a435201ac00521a9008e0118041000a00d4b888061219100d604580230082033c8ee4023808200d401193c30f861edc04580952e22509c8bf40a3800a432a04ac023006a0014bc790b28117110401a4061819e010202ec44121ed01060a381c5006a01046f987c30f6e0184b5482c501161c2c02e408b800a0174220927304e5010602081fa80c301040fd803500820714030803b1be61c343e181450f6e37841499439038a00d401d870d088209f2030c03b000a07f4386823080bb0cc41524051830e14aca2296e12c4651841c68890808700141374041800a09bc01a973f06b500de28e8af6806b07ac01180cf01b1008e05f8023000611049034023817e000c01d805b000a008c01a816122325c441084035817e000c01a971100ae4eb410440358046001412191191be244546f984e30f864314975962b0f6e52bc88d809b099a00c621d91028047001401181f92e2242ba011d73f000a435a00ec6bf00460072015d45f0859008651496b4803f11c466e40158826506a002c02b00420984454826304ca126c00f80150006037c02d804103a6078c0d88329028e0a9421d822308f6072c01981c525fe07ec46081cf02e6538493587b9000a069c3d982c500f609241fd81850246049cbb080d7127620dc0e083e70e7e2f42002c7b9272e1ef43ff822304820b3c0f088db0009) (q (ReplayFast.packedGroup 6 0x8c00b803d002e008c0178027086e008201ac023006600e40178027002e007400180010582010c15b85ed04c218e439d9547086e062a011c03328d200bc0138435002e008a019c017001a014a017c017003a003401c800300024ebc01790071d2e52647d1402fa75e005c000801b2dee0132013c001002e00347ef813d003a00e40018fe301963a3c09c85bf278a26b200bc039002e007401394990fae00bc8bf4027804e03043eb802f1df5009e019802f004e149416281a310fa0722019c02f004e007413c8033018a5d5c1924033803a005c1908038805f031400b8039003a009ca6484cf029e02f42208148802f005c0628027000600d200bc0030372110400b4027801a000c9158033090200740068039093617b401787d7008247d40d180c11de23c9c11c8026808300bc3eb8033001a01040608f268083007401c823d003a00e4130849b0bda4c7c44d885f2bfa22943e785df050500ce006800324560074006803929324612017c00d0389007601781d301860072017c0c5003b00bc0068003000200740988dbb1f9200cc7e1803f81f65992019c001003a00bc098800d1f92006c21a8fc0803b00cc00680011f6e033400e8435003a00bc00d800108763a3a00ec001000600bc239801c806f110474d4035aeae084a017c06b000a0104032400d801a031401a400d806a00fc0068003000a00bc1048a9b0a22588c16286f700e900d601a8441006a00fc13c8077001a0144025971100d600dca98809280970034028802f806a00fc01c85ed005e1cfc13c855d012d00fe01a800d000a000401f804b00c20a5409e93b90876062a028c00300020b04b888fe28097016c01f80030002012c06782c0809700fc00680050002012c030829500a20ad2030c0cf00b5012e025803880b700fc01a805b001a00e40018005000204c47e38fcd2e2206342f68fc1068e3e0a01fc0c5000a00fc0618296809717b44b78034807f00d402d800d0072000c27388e7018600fc14c806303dd00d601a8357009500d60258035001a126401c8003010e11dcb8880c700c2067c54d84e7018208cc78b8f0b0bda1014a5440618096031c01a80050655012e02580350002032c0678e8a809700d400082b7019204c201ac00d000a000401a971100960a549d782b6809713acb888005014255840b394110a7500d600680390006000401a804b00d606340658e8f1d363a1420281b4809700d413c800107160ada01ac0c506b9009e01c85ab080a021ca5484cf0c1e4cdca39400d801a0314006802700ca00d4061803f8fae0a6a01ac00d004e0d5c02d80950072000c20280a905325c7c0f740278aba00e4001860504f20e2c0138035014d009e13c80390c0a157400180950096009c01c827911a222bc3e5803e809700e40018279012a0034030804b03f237cc3e18291140a21141628143047245e43eb8212812b00342ae80390006181404a80a301520e2c33481d3002200d424094a5099e06e41c580390bda1cfc0a7802f029100d601c8003000a00d2054c0c30019028e2ae80390006181400280c30cd20044051829b11820a5a051c00501860e2c01c8003014600d610481670bda00d2051c8c10391025e0018605014d02562ae800d0eca00e400186050186029a03ac039000608f40dc80392bc204dc44d40098b4a529456784cf0dee106499b800880c717b41a3400d801a00ca01ec03900023a44a4c8f9c801b0034067803d00023eac0008fb1044200e201bc039000600047f18fc10bda00da006c0cf071601acb3280610aba00e40018605000219940068e9b08823f8c27188c12a66018a006c0390006181403596650cca0e2c000800d1d1601d47e084e3118254cc7c1829123b501d61c580010cf5003601c838b000201d42df8139001a3a1a03ac261007217b4001860500d65994332838b05fe12741778499010e02841cd842b2a12006402c8075275a18e49888ad30e761f0cace8093080a208c2af825304e222e465540938072000474783211f9d018603080c504dd01e627186732a6e1464193937a80c300047b6405d88d217ec2fe86192c69010606391e2807300e406280608073000401c80051ffe01047f684351fc24ebc21d8e98808301840658061000200e40028fff08e63d44001900b00823f2c02e8e9908de11040cd822d02f23f82020c0cf00c100e603580610072198406696650046000421d8e8880730104035806101961c2c01c406b800a00047da406380023f5c74d8f7f1f220a44803404180ba028402080610196000c0008315045601ac7eb823501e6018a035c0011f5a01041308061019601741158001062a0284001823500c709c41268c4c80c3018401940438002016c031804280c3017403082a480cb00140e74061800a073c0cc848300c20b1439686df0496063c2ab852904d250a2030c0030372030c0e980bd046a4e340f5405f853e1b3a00ec01d1f6101760a380c500023e5200bc0c1017d001600b80c5000900c639f85831921008e0008fb0802f001406580011d12110400b80228043000417c40178042000400b8e99000a033c000800320163f2c13093c30f922a2c0354017807a00c400280cf00023a2400b80530082001424e82ef0a3a17b42388001027200bc18785bf0e761cfc44d842b073654247a8801900ea0bfc975841f0a12) (ReplayFast.packedGroup 6 0xce01580be805f003406580128057040c2208012804f17243ac813b0111003e007802a803b03f425e400f810600bc2f68105012a004c01d8085092e007409f823f15be2c1c3de87b50f721c0c37d86fd115a19c43d996330816003c20495bf004e00ec4598837044e2a9c3d8807b04be0c641f5401d8026020c082802f012a1104018801d00c65c4406681732b36028a017c0310026020c01a802b001a11d41158125093a1a1c01f855d02160c3401780608063033c006402f844e00c2015c00500a1008e2b5804e802700cc0f54009811a128c182400581660014045849f002600bc0828095001200f4024803b044e008c02193530d0e1afc27f93c501920c6c0358059005614840b696eb0cf21ee43dd87b3263201ec09187430a2e26cc267809d1476526c2a688970dee1da4084403d8166022c0658441007900be01780098166002400980630116032c22080d8805f02cc017808f012a2334009808b000a032c9a98041008a038a020c23f00b6010442687bf027e047202dc0fb009101062d2844109820102022c069086e0392017c02f0166031a017c05b0166022c01780c5012a011409f87bd0f46004c2208141044e10ec02184ff278a145c2df86c901e617a202dc0b3011600bc0628095008a08fc002816d002601240a085a5086a5a541c480a88093032c032404581660114045402f811602cc01780458026038c2208068805f00bc022808b0166049c00285210026002404580b3087608fc55388bb034e110402184ff278a201c2bf845719ba19044c140458166014a017c08b016600bc0658040805f00142908013011605a40658efb09ae012408c85a50e0a1064421884926021f4498c80f48027022c06580330876022c059801f0026016a011c08b0037032c21d80328013033c0454005811602cc09380b700be02cc011808b08e600bcb0a80cf0036018c002939d010d001602291db001200140b580c28037022c00d80b6805f008c05980cf0182037a011c0b301a6008c01780690046032c01780d3016e017c01184732c2a36a405980a1032a006c0208efb02e25ae49ce80ea805f02dc011801b088202dc011805f016610ec4a680e10085008e0598055004602dc21d8441005e5bdc06a40d381660034060c0b700be1494b8587212922127c32f81db039a4d8c3ce40b78166000a02fc0b3000602cc02f81050129023e062808a80bf022c06780c100be149404880b3011e094c0cd964b043a00fa047c0b3016e022c06781010182127c292808f03a2075c2bc850b2b55023e4f0849f08e612f4067855d11ea0b2c446888b15461fb4069881b122627544e783bd01ce25a40ea808f06322762073c10d01cd023e0478aaf039a277c496811102ca04b2069c08f0a4a1574acc81c7039a0754b25972913c227f44ea89d90ee20de2060c08b08e6127c292830501a617fc25e82ff0c7e56642bb81cd0181034e045847300be127caaa84bc8183149424f8f6b01a502de059805f006901a606580ec80bf017c99780b30182022c0678061047601a407880c702d600fc1f2852501fe076c4ec8a8514f258bc19a86a7019602da07fd64b12aa187c49640d38706130c106405f8116127c2928f6b06fa017a034c473093e048403483d32b3102de085821d14c64cd419a405f8826007c239849f0a4a0c1402f8454811702cc006402985a605940148230802f022c00b40b3817602cc0f59553021d02ae3b2808118a9026e02a815a806702ec01e402189c6026c20d401f85fe02dc00f8f51017600cc21d80aa803f22a405b82ff0042007c06982fd05e202dc13c822f0cfa11d434682ff0042007c2d995530b9e0bfc5eb40b780420bfc24f80b701fe12f2010c02109420bfc0948471097904a606580bb01a700cc22080d2824f031404a4021915202ec13c82fb05fa09d401086890ec60bfc17880cb00661a0c11782271946326c3198c62824b10ec02d411d91e20102054c0cb015103ae06580ea816b0d3c05a8286823712b424f800c822710ec0be410998fe32a43bb8c90816302c408240b5816a0032082c0c50019040e065800c81ff032c07f803c820308fc03040ff888203f623880be81f710ec02140f7811a105a000c001123d03ce0008cbe81db000475740eb80023ac2073c001036d0396000907c81c7000483840df8002417206cc0011d410356000827681a700046eb40d180024082066c001202903260009026818f000481140c380024092060c001208102fe0009042817b000480d40ab80023762054c0011d4d028e00090308143000475140978002404204ac0011ead024e0009018810f000482f40838002413a03ac00120c501ae000907480cb000475240638002414a030c001207d016e000904480a7000480940518002412a026c00120dd012e000905480870004834404180023a7201fc00120a100f60008e9e8073000481e4037800240da01ac001209900ce0008d92805f000408d40278002373a011c001021100860008de2803b0004041401782620cf415f400d800206fa002cde92d71000e8248001802e03140068001003a00e400180050412059ca4c8144801b000400e800d0072000c0028021051e0824a34822102fd0086060801780d600060018001002e00bc01380230066008401b40338066149401a849f1ed6000c01f4021803a))) (q (ReplayFast.packedGroup 6 0x20403d8071047e04fc21d808f0f7601cc12c9319003a016402d80290042133c043806711310026003803700260f7c002802d002200fc17f804100160a8411f843b011e06a412c801d0012016416e400b800e004c002802d002200fc1ef82ff0a3a043c004c01d00a2016c01084cf010e019c06d400380a6001c0e08001039e001c002806508f6004c04a80090876072c00e801f00d2016c27e808900661a0c04c804d0a36000402b8005011e01fc12c80db00b2012c2678003171d0026044807f00260014048800b058a0dbc01b8009044e00cc0118039189d002e0b98013006e1bdc1ef82270066005412c800f0f2e002c00e801f010e012c5c7401580262a9c01b400f800e00149f78013006600dc11383550dee019400483df04b25b5c0e2800f002a0eb40c281fb227a069c027810e802b0e843398b98801f00149f780d70756045c62b4007801a02c40778001001a073c002800d001e001c37b801300aa08fc0e290db0f764c6400c932a801f0004006800f000a001c37b829301020a840b993e129c1003e3b28005001a071401f809e800f001c1ef8013001a009a003c015001a1d9401f8007000a004c00b800e802b00343b28014802f0ccc53180350cee0c043af40078036000400980b1001a001400b876502c6001c0148031010600bc47c875b0ebe05640128060803700343b2803f002e003c0ed8bf4802f005c0ea8001002e00ac00680370eca02c40e68031005200fc13f4017801a1d9400d8005002e00b44a94017816200340778017002601f40238765001a001400d8049007e00ec0228043065e0f3c33f403b8076015c00940478eca00144a9801b800a00343b280b1007e006a013c0b1006e009c07790db0f7a2a2cacb8146803700340e2809f002e006c2dc4015807e005201dc077191500be02b87550c15009e04480ee803305cc03f4015802a194c3bb87711b1900563298d5d0ed2356a000c00d016201540008017002a004c11380330036006200ac001001a0054002806c802b0034000800500ca000404b800d000a004417f84e3002a014402d8021804e00bc0314015801a002a000c0130002003404a4001801a004c1ad80010a4e005417f80208003004c00a82ff00ba11fc000804709c6072400a82ff00ba11fc000803b003e10dc0e54047802a04cc01f4015801a011c0e08005002a1c2c08a4047805a0054396847f008e001408f95332b72143c2948799011a1d8a023c3fd002b003405880ef00a600dc162823b002a11fc0bc84e302c61544a1a85290a4e168c2d885af0116004cb7980950f7a516c3ff81d9040100560068721006e02c4162801501360acc03a805f02e25bcc3de8a8b00ae10ec0ba8283003a007c12c800500b2011c91696a703e9005601b809f002a021416283e50e4e1c8404e88dd1352015c63d4015816200b4390847f058604bc146806b0a4a024c27d8014813b00b43908715013a19bc002875a813b00dc162823b005a0d6434880050c46220408a4097801a014a03ec259011d005e058800d002d01de63d8777194100d603b8034806701dc019401380fa004a013c041004d008623d802080bb116402e4023ad56008a04ac0510225024e08d80e8811f2a9c02a408d805e0fca045c00905ad001e004800681130b5401b4029801200a2043c01f0ab5021600280b4810700c40ae408180120a7203fc00904dd01ee004826c80f30024118407580120892039c009034901c6004821a80af089c02ac00d006d002600481cb016201c401e805309d6015c21085a300b616fc0a0801700aa004c01b90db044e1ef43d196030bd101c6a1c805280df00b400b406d807e0042029c053039100f605880ee8013015401e400180120002035c0f70001006600c80aa80d354fc00040178032005a032c019014d000e001833e802300640084063ab6e0002030c26b0001017e00c86b880b75b8c0004059a80e0002029d62500010146a508000809f25b4000404d80065022025d3f1000101269718000808f02bc000404580de0002021c06d000101062578000807f0064040403b80060c1201cc019049900de00c81d2806b00641174033803208aa018c1bb000100be0e18000805702b4000401f8952000200ec0710001006e128801981720002007c5c7001e1ddc3b98d58801f356c3bc8d88801b02ec0004003811a0006015800d00025c4405f4001800a003400084a1018a032c04a801300060034000865900360064007817329c21eec98c8441009a0294bad806a801f11040494003801a110400e40018002000c081800e8033014400c801b003e00bc0068471273a00fc28e858300a60034062809500760c6c0b993e50dfa00d200fc00d001e01dc0af80a880370004001401980360032000c005006600040068473003e01fc271953725d60c6c0399349020e00640eb814b02f2099c02393a28003020c02080310066003427192eb003254dc2d187d7012a230400f8473008600dc04b849d01f203740b28021000207fc01c404380664ebc0098043044e08ac27195370b461f5c04a88c12b7e08dc02280bd01ca0594385817b065a01d2022c033001a138c97580192a6e01e43eb801f08e6127407c80dd004247dc12b96d101a1010e00687d7012a138c00f84730146012cadf849d01f2008406f404180664ebc01ec43b0025) (q (ReplayFast.packedGroup 1 0x9640478012800b000403c8005051e069c018913d03ed001e0038002801302440374007800e00041ef8005005a004401f82ff0082024401b80130012) (ReplayFast.packedGroup 0 0x340098027001a00f400080030012001c002800b02fe10ec009400b809e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37434 : (runProg 6 (evenMask 217) (s37434,get4 s37434 0) p37434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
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
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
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
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7025,(R u1 Z3 1)⟩,⟨Z936,Z4370,(R (R Z7591 u21 21) u85 85),Z936⟩,⟨(R u80 Z1652 80),Z5195,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u101 Z2740 101),Z6261,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3747,Z7144,(R Z191 u100 100)⟩,⟨Z1212,Z4534,Z7740,Z1212⟩,⟨(R u101 Z1940 101),(R Z5383 u112 112),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2936 121),Z6702,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z507,Z4078,Z7262,Z507⟩,⟨(R u91 Z1387 91),Z4692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z5540,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3174,(R (R Z6812 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u80 Z698 80),Z4224,(R (R (R Z7493 u21 21) u82 82) u85 85),(R u80 Z698 80)⟩,⟨Z1526,(R Z5066 u112 112),Z1526,Z1526⟩,⟨Z2437,(R Z5859 u56 56),Z2437,Z2437⟩,⟨Z3291,Z6916,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3575,Z7050,(R u65 Z23 65)⟩,⟨(R u52 Z1002 52),Z4410,(R (R Z7618 u21 21) u85 85),(R u52 Z1002 52)⟩,⟨(R Z1762 u100 100),Z5235,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2795,(R (R Z6402 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z300,Z3814,Z7176,Z300⟩,⟨(R u72 Z1239 72),Z4604,Z7773,(R u72 Z1239 72)⟩,⟨(R u101 Z1987 101),(R Z5413 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2956 57),Z6736,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,Z4116,(R Z7310 u82 82),Z560⟩,⟨(R u27 Z1404 27),Z4722,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),Z5602,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3198,Z6839,Z3198,Z3198⟩⟩,⟨⟨Z716,Z4258,(R Z7517 u82 82),Z716⟩,⟨Z1543,Z5090,Z1543,Z1543⟩,⟨Z2537,(R (R Z5978 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3321,(R Z6953 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7096 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z1112,(R Z4456 u56 56),Z7647,Z1112⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5296 u112 112),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2837,(R (R Z6443 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z392 72),Z3860,(R Z7210 u82 82),(R u72 Z392 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4636 u56 56),Z7807,(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2086,(R Z5447 u112 112),Z2086,Z2086⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6756,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4148,Z7334,(R u108 (R u80 Z604 80) 108)⟩,⟨Z1470,Z4947,Z1470,Z1470⟩,⟨Z2342,Z5674,Z2342,Z2342⟩,⟨Z3232,Z6861,Z3232,Z3232⟩⟩,⟨⟨(R u80 Z757 80),(R Z4300 u56 56),(R Z7541 u82 82),(R u80 Z757 80)⟩,⟨(R u27 Z1566 27),Z5125,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2600 52),Z6066,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3382,Z6972,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,Z7118,(R u1 Z100 1)⟩,⟨Z1158,Z4494,Z7680,Z1158⟩,⟨(R u101 Z1896 101),Z5335,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2901,Z6551,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z443 65),Z3890,Z7230,(R u65 Z443 65)⟩,⟨(R Z1355 u82 82),(R Z4664 u112 112),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2150,(R (R Z5490 u56 56) u112 112),Z2150,Z2150⟩,⟨(R u57 Z3123 57),Z6778,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z670,Z4184,Z7361,Z670⟩,⟨Z1506,Z5034,Z1506,Z1506⟩,⟨Z2386,(R Z5800 u112 112),Z2386,Z2386⟩,⟨Z3262,Z6895,Z3262,Z3262⟩⟩,⟨⟨(R u1 Z833 1),(R Z4342 u112 112),(R (R Z7570 u21 21) u85 85),(R u1 Z833 1)⟩,⟨Z1608,(R (R Z5174 u56 56) u112 112),Z1608,Z1608⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6158,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3443,Z6998,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,Z7030,(R u1 Z8 1)⟩,⟨(R u91 Z964 91),Z4378,(R (R Z7596 u21 21) u85 85),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5203,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2762,Z6269,Z2762,Z2762⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,Z7150,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4540 u56 56),Z7746,(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),(R Z5398 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z511,Z4090,Z7267,Z511⟩,⟨(R u91 Z1391 91),Z4700,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),Z5574,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3181,(R (R Z6817 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z702,Z4232,(R (R (R Z7499 u21 21) u82 82) u85 85),Z702⟩,⟨Z1531,Z5073,Z1531,Z1531⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5869 u56 56),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3297,Z6923,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7059,(R u65 Z27 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4422,(R (R Z7624 u21 21) u85 85),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1791,Z5244,Z1791,Z1791⟩,⟨Z2802,(R (R Z6410 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R Z324 u8 8),Z3820,Z7180,(R Z324 u8 8)⟩,⟨(R u72 Z1243 72),Z4612,Z7784,(R u72 Z1243 72)⟩,⟨(R u101 Z1997 101),Z5417,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2976 121),Z6740,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4126,(R Z7317 u82 82),(R Z586 u16 16)⟩,⟨(R u91 Z1424 91),Z4730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),(R Z5621 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,Z6845,Z3202,Z3202⟩⟩,⟨⟨Z735,Z4270,(R Z7523 u82 82),Z735⟩,⟨Z1547,Z5097,Z1547,Z1547⟩,⟨(R u52 Z2557 52),Z6005,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3337,(R Z6958 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R Z7101 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z1136,Z4464,Z7654,Z1136⟩,⟨(R u37 Z1879 37),Z5305,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2850,Z6460,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3866,(R (R Z7215 u21 21) u85 85),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1318,Z4644,Z7815,Z1318⟩,⟨(R u121 Z2106 121),(R Z5457 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,Z6762,Z3052,Z3052⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4162 u112 112),Z7343,(R u108 (R u80 Z609 80) 108)⟩,⟨Z1483,(R Z4975 u56 56),Z1483,Z1483⟩,⟨(R Z2351 u38 38),Z5693,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3239,Z6872,Z3239,Z3239⟩⟩,⟨⟨Z776,Z4308,(R Z7552 u82 82),Z776⟩,⟨(R u91 Z1580 91),(R Z5134 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,Z6078,Z2639,Z2639⟩,⟨Z3388,Z6977,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,Z7128,(R u65 Z117 65)⟩,⟨Z1184,Z4504,Z7695,Z1184⟩,⟨(R u101 Z1901 101),Z5347,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2909,Z6571,Z2909,Z2909⟩⟩,⟨⟨Z471,Z4050,Z7236,Z471⟩,⟨(R u27 Z1363 27),(R Z4668 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),Z5497,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R Z6796 u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z678,Z4194,Z7368,Z678⟩,⟨Z1510,(R Z5040 u112 112),Z1510,Z1510⟩,⟨Z2398,(R (R Z5839 u56 56) u112 112),Z2398,Z2398⟩,⟨Z3267,Z6901,Z3267,Z3267⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4350,(R (R Z7576 u21 21) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1628,Z5178,Z1628,Z1628⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6181 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3454,Z7003,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R Z7039 u82 82),(R u1 Z13 1)⟩,⟨(R u91 Z977 91),Z4390,(R (R Z7602 u21 21) u85 85),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5208,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6364 u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3763,Z7161,Z247⟩,⟨Z1231,Z4548,Z7757,Z1231⟩,⟨(R u37 Z1969 37),(R Z5402 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2946,Z6722,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),Z4100,Z7278,(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z4708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),(R Z5583 u56 56),(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3187,Z6823,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z708 80),Z4242,(R Z7504 u82 82),(R u80 Z708 80)⟩,⟨Z1535,(R Z5081 u112 112),Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z5954,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3305,Z6930,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z7083 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4436,(R (R Z7631 u21 21) u85 85),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1815 u100 100),Z5252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R (R Z6418 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3830,Z7187,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u72 Z1247 72),Z4620,Z7789,(R u72 Z1247 72)⟩,⟨Z2009,Z5428,Z2009,Z2009⟩,⟨(R u121 Z2980 121),Z6746,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4134,(R (R Z7322 u21 21) u85 85),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),(R Z4914 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),(R Z5643 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3206,Z6850,Z3206,Z3206⟩⟩,⟨⟨Z744,Z4282,(R Z7530 u82 82),Z744⟩,⟨Z1551,Z5103,Z1551,Z1551⟩,⟨Z2584,Z6024,Z2584,Z2584⟩,⟨Z3352,(R (R Z6962 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R (R Z7106 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4472,Z7661,(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5318,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2858,Z6497,Z2858,Z2858⟩⟩,⟨⟨(R u72 Z402 72),Z3875,(R (R Z7221 u21 21) u85 85),(R u72 Z402 72)⟩,⟨Z1327,(R Z4652 u112 112),Z7835,Z1327⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨(R u108 Z3097 108),Z6767,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z640,Z4170,Z7350,Z640⟩,⟨(R Z1498 u85 85),Z4993,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2376 u112 112),(R Z5721 u56 56),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3246,Z6877,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4318,(R Z7558 u82 82),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1590 91),Z5147,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2645 u116 116),(R Z6114 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7134,(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),Z4512,Z7703,(R Z1197 u85 85)⟩,⟨(R u101 Z1932 101),Z5358,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z478,Z4058,Z7248,Z478⟩,⟨(R u91 Z1378 91),Z4676,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2168,(R Z5505 u56 56),Z2168,Z2168⟩,⟨(R u121 Z3149 121),(R Z6801 u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z688,Z4202,Z7374,Z688⟩,⟨Z1514,(R Z5052 u56 56),Z1514,Z1514⟩,⟨Z2420,(R Z5844 u112 112),Z2420,Z2420⟩,⟨Z3274,Z6906,Z3274,Z3274⟩⟩,⟨⟨Z896,(R Z4355 u56 56),(R (R Z7580 u21 21) u85 85),Z896⟩,⟨(R Z1632 u16 16),Z5184,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u37 Z2708 37),Z6226,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3463,Z7008,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7043,(R u65 Z19 65)⟩,⟨Z989,Z4400,(R (R Z7607 u21 21) u85 85),Z989⟩,⟨(R Z1737 u38 38),Z5221,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,(R Z6371 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z272 u38 38),Z3809,Z7166,(R Z272 u38 38)⟩,⟨(R u72 Z1235 72),(R Z4596 u112 112),Z7762,(R u72 Z1235 72)⟩,⟨(R u37 Z1973 37),Z5406,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),Z6728,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4107 u56 56),Z7285,(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z4714 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z5593,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3194,Z6829,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z712 80),Z4250,(R Z7510 u82 82),(R u80 Z712 80)⟩,⟨Z1539,Z5085,Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z5965,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3314 u112 112),(R Z6948 u82 82),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7087 u82 82),Z35⟩,⟨Z1108,Z4448,Z7640,Z1108⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5292 u112 112),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R Z2830 u56 56),(R (R Z6432 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3841,(R Z7205 u82 82),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4628,Z7796,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u72 Z2047 72),(R Z5439 u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6752,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4142,(R (R Z7330 u21 21) u85 85),(R u80 Z596 80)⟩,⟨Z1447,Z4937,Z1447,Z1447⟩,⟨Z2329,(R Z5649 u56 56),Z2329,Z2329⟩,⟨Z3210,Z6855,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z751 80),Z4292,(R Z7536 u82 82),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),Z5116,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6052 u21 21) u85 85),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3375,(R (R Z6968 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7112,Z88⟩,⟨Z1148,(R Z4486 u112 112),Z7673,Z1148⟩,⟨(R u101 Z1892 101),Z5325,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2893,Z6535,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z417 1),Z3881,(R (R Z7226 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1331,(R (R Z4658 u56 56) u112 112),Z1331,Z1331⟩,⟨(R Z2140 u44 44),(R Z5481 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3110 57),Z6771,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z665,(R Z4176 u56 56),Z7356,Z665⟩,⟨Z1502,Z5000,Z1502,Z1502⟩,⟨Z2380,(R Z5747 u56 56),Z2380,Z2380⟩,⟨Z3257,Z6889,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z815 80),Z4326,(R Z7566 u82 82),(R u80 Z815 80)⟩,⟨(R u91 Z1597 91),(R Z5168 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2651 52),Z6134,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3436,Z6992,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3722,Z7139,(R u36 Z161 36)⟩,⟨Z1201,(R Z4526 u112 112),Z7735,Z1201⟩,⟨(R u101 Z1936 101),(R Z5366 u112 112),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2932 121),Z6621,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z497,Z4070,Z7255,Z497⟩,⟨(R u91 Z1382 91),Z4684,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z5526,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3160,(R (R Z6807 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨(R Z692 u16 16),Z4210,Z7386,(R Z692 u16 16)⟩,⟨Z1518,Z5059,Z1518,Z1518⟩,⟨(R Z2430 u112 112),(R Z5853 u56 56),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3283,Z6911,Z3283,Z3283⟩⟩,⟨⟨Z905,Z4362,(R (R Z7586 u21 21) u85 85),Z905⟩,⟨(R u80 Z1644 80),(R Z5189 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2729 101),Z6254,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3489,Z7014,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7026,(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z4372,(R (R Z7592 u21 21) u85 85),(R u27 Z941 27)⟩,⟨Z1654,Z5196,Z1654,Z1654⟩,⟨(R Z2748 u85 85),Z6262,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z194,Z3749,Z7146,Z194⟩,⟨(R (R Z1224 u8 8) u56 56),Z4536,Z7742,(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z5386 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),Z6704,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z508,Z4080,Z7263,Z508⟩,⟨(R u91 Z1388 91),(R Z4694 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z5541,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3175,(R (R Z6813 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z699 80),(R Z4226 u112 112),(R (R (R Z7495 u21 21) u82 82) u85 85),(R u80 Z699 80)⟩,⟨Z1527,(R Z5069 u56 56),Z1527,Z1527⟩,⟨Z2438,Z5860,Z2438,Z2438⟩,⟨Z3292,Z6920,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3577,(R (R Z7055 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R u52 Z1005 52),Z4412,(R (R Z7620 u21 21) u85 85),(R u52 Z1005 52)⟩,⟨Z1763,(R Z5240 u112 112),Z1763,Z1763⟩,⟨Z2797,(R (R Z6403 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z321 u8 8),Z3816,Z7177,(R Z321 u8 8)⟩,⟨Z1240,(R Z4606 u56 56),Z7774,Z1240⟩,⟨(R u101 Z1988 101),(R Z5414 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2973 121),Z6737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,Z4118,(R Z7311 u82 82),Z565⟩,⟨(R u91 Z1421 91),Z4724,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R Z5604 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3199,Z6840,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4262,(R Z7519 u82 82),Z717⟩,⟨Z1544,Z5091,Z1544,Z1544⟩,⟨Z2541,(R (R Z5979 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3326,(R Z6954 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R (R Z7097 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1113,Z4458,Z7649,Z1113⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5298,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2839,(R (R Z6445 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3861,(R Z7212 u82 82),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4638,Z7809,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),(R Z5450 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6758,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4154,Z7335,(R u108 Z606 108)⟩,⟨(R Z1473 u21 21),(R Z4948 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,Z5675,Z2345,Z2345⟩,⟨Z3233,Z6862,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z758 80),Z4302,(R Z7543 u82 82),(R u80 Z758 80)⟩,⟨(R u27 Z1570 27),Z5127,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2620,Z6068,Z2620,Z2620⟩,⟨Z3384,Z6973,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7119,(R u1 Z101 1)⟩,⟨Z1167,(R Z4498 u56 56),Z7688,Z1167⟩,⟨(R u101 Z1897 101),(R Z5336 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2905,Z6564,Z2905,Z2905⟩⟩,⟨⟨Z455,Z3891,Z7232,Z455⟩,⟨Z1356,(R Z4665 u112 112),Z1356,Z1356⟩,⟨(R u108 Z2154 108),(R Z5492 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z6793 u21 21) u82 82) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4186,Z7362,Z671⟩,⟨Z1507,(R Z5036 u112 112),Z1507,Z1507⟩,⟨Z2388,Z5805,Z2388,Z2388⟩,⟨Z3263,Z6896,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z840 1),(R Z4344 u112 112),(R (R Z7572 u21 21) u85 85),(R u1 Z840 1)⟩,⟨Z1617,(R Z5175 u112 112),Z1617,Z1617⟩,⟨(R u52 Z2662 52),Z6162,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3445,Z6999,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,Z7034,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4380,(R (R Z7597 u21 21) u85 85),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5204 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2771,Z6271,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3758,Z7151,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1228,Z4542,Z7747,Z1228⟩,⟨(R u37 Z1960 37),(R (R Z5399 u56 56) u112 112),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),Z6719,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,(R Z4094 u112 112),Z7269,Z512⟩,⟨(R u91 Z1393 91),Z4702,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),Z5578,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨Z703,Z4234,(R (R (R Z7500 u21 21) u82 82) u85 85),Z703⟩,⟨Z1532,Z5075,Z1532,Z1532⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5870 u56 56),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3299,Z6924,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7060,(R u65 Z28 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4424,(R (R Z7625 u21 21) u85 85),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1812 u100 100),Z5245,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2803,(R (R Z6411 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z326,Z3823,Z7182,Z326⟩,⟨(R u72 Z1244 72),Z4614,Z7785,(R u72 Z1244 72)⟩,⟨(R u101 Z1998 101),(R Z5424 u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2977 121),Z6742,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4128,(R Z7318 u82 82),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z4732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),Z5630,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,Z6846,Z3203,Z3203⟩⟩,⟨⟨Z738,Z4272,(R Z7525 u82 82),Z738⟩,⟨Z1548,(R Z5098 u56 56),Z1548,Z1548⟩,⟨Z2560,Z6006,Z2560,Z2560⟩,⟨Z3339,(R (R Z6959 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7102 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1141,Z4466,Z7655,Z1141⟩,⟨(R u37 Z1880 37),Z5310,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2853,Z6461,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3868,(R (R Z7217 u21 21) u85 85),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1319,Z4646,Z7816,Z1319⟩,⟨(R u121 Z2109 121),Z5458,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3075 u44 44),Z6763,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4164 u112 112),Z7344,(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1494 u85 85),Z4979,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2353 u38 38),Z5699,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3240,Z6873,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z804 80),Z4310,(R Z7554 u82 82),(R u80 Z804 80)⟩,⟨(R u91 Z1584 91),Z5135,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2641 u116 116),Z6092,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3390,Z6979,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,Z7129,(R u65 Z118 65)⟩,⟨Z1194,Z4506,Z7696,Z1194⟩,⟨(R u101 Z1902 101),(R Z5348 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2910 u116 116),Z6572,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z472,Z4052,Z7238,Z472⟩,⟨(R u27 Z1365 27),(R Z4670 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2158 108),(R Z5499 u56 56),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),(R Z6797 u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z679,Z4196,Z7369,Z679⟩,⟨Z1511,Z5042,Z1511,Z1511⟩,⟨Z2401,(R Z5840 u112 112),Z2401,Z2401⟩,⟨Z3268,(R Z6903 u82 82),Z3268,Z3268⟩⟩,⟨⟨Z885,Z4352,(R (R Z7577 u21 21) u85 85),Z885⟩,⟨(R Z1629 u16 16),(R Z5179 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2700,(R (R Z6182 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R (R Z7040 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R Z4394 u112 112),(R (R Z7603 u21 21) u85 85),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5214,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),(R Z6365 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3764,Z7162,(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,Z4550,Z7758,Z1232⟩,⟨(R u37 Z1970 37),Z5403,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2947 57),Z6723,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4102,Z7280,(R u27 Z524 27)⟩,⟨(R u27 Z1397 27),(R Z4710 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z5587,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3188,Z6824,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z709 80),Z4244,(R Z7506 u82 82),(R u80 Z709 80)⟩,⟨Z1536,Z5082,Z1536,Z1536⟩,⟨(R u57 Z2497 57),Z5958,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3308,Z6931,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R Z7084 u82 82),(R u65 Z32 65)⟩,⟨Z1095,(R Z4442 u112 112),(R (R Z7632 u21 21) u85 85),Z1095⟩,⟨Z1817,Z5253,Z1817,Z1817⟩,⟨Z2824,(R (R Z6419 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3833,(R (R (R Z7202 u21 21) u82 82) u85 85),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1249,(R Z4622 u112 112),Z7790,Z1249⟩,⟨Z2011,Z5431,Z2011,Z2011⟩,⟨(R u121 Z2981 121),Z6748,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4136,(R (R Z7323 u21 21) u85 85),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),(R Z4917 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),Z5644,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3207,Z6851,Z3207,Z3207⟩⟩,⟨⟨(R Z745 u16 16),(R Z4286 u112 112),(R Z7531 u82 82),(R Z745 u16 16)⟩,⟨Z1552,(R Z5108 u112 112),Z1552,Z1552⟩,⟨(R Z2588 u116 116),Z6030,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3353,(R (R Z6963 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7108,(R u65 Z66 65)⟩,⟨(R Z1145 u85 85),Z4478,Z7662,(R Z1145 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5320 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2887,Z6528,Z2887,Z2887⟩⟩,⟨⟨Z406,Z3876,(R (R Z7222 u21 21) u85 85),Z406⟩,⟨Z1328,(R Z4654 u112 112),Z7842,Z1328⟩,⟨Z2124,(R Z5474 u112 112),Z2124,Z2124⟩,⟨(R Z3100 u116 116),Z6768,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z642,Z4172,Z7351,Z642⟩,⟨(R Z1499 u85 85),(R Z4995 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u112 112),(R Z5732 u112 112),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3247,Z6882,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z809 80),Z4320,(R Z7559 u82 82),(R u80 Z809 80)⟩,⟨(R u91 Z1591 91),Z5159,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,(R (R Z6117 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3432,Z6986,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7135,(R u65 Z129 65)⟩,⟨(R Z1198 u85 85),Z4518,Z7720,(R Z1198 u85 85)⟩,⟨(R u101 Z1933 101),(R Z5359 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2924 57),Z6608,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z480,Z4060,Z7249,Z480⟩,⟨(R u91 Z1379 91),(R Z4678 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z5516,Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z6803 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z689,Z4204,Z7375,Z689⟩,⟨Z1515,(R Z5053 u56 56),Z1515,Z1515⟩,⟨Z2425,(R (R Z5847 u56 56) u112 112),Z2425,Z2425⟩,⟨Z3276,Z6907,Z3276,Z3276⟩⟩,⟨⟨Z898,(R Z4356 u56 56),(R (R Z7582 u21 21) u85 85),Z898⟩,⟨(R u80 Z1635 80),Z5185,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2712 37),Z6246,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3465,Z7010,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7044,(R u65 Z20 65)⟩,⟨Z995,Z4402,(R (R Z7609 u21 21) u85 85),Z995⟩,⟨(R Z1759 u100 100),Z5223,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2790,(R Z6390 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z287 72),Z3810,Z7172,(R u72 Z287 72)⟩,⟨Z1236,Z4598,Z7768,Z1236⟩,⟨(R u37 Z1974 37),(R Z5408 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z6729,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4110,Z7290,(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R Z4716 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,(R Z5594 u56 56),Z2276,Z2276⟩,⟨Z3195,Z6830,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z713 80),Z4252,(R Z7512 u82 82),(R u80 Z713 80)⟩,⟨Z1540,Z5086,Z1540,Z1540⟩,⟨(R u121 Z2525 121),(R Z5973 u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3315 u112 112),(R Z6949 u82 82),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7090 u82 82),(R u1 Z36 1)⟩,⟨Z1109,Z4450,Z7643,Z1109⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5293 u112 112),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R Z2831 u56 56),(R (R Z6438 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3854,(R Z7206 u82 82),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4630,Z7803,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u72 Z2053 72),Z5440,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6753,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4144,(R (R Z7331 u21 21) u85 85),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1450,Z4939,Z1450,Z1450⟩,⟨Z2332,Z5650,Z2332,Z2332⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z752 80),Z4294,(R Z7537 u82 82),(R u80 Z752 80)⟩,⟨(R u27 Z1560 27),(R Z5120 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u82 82),Z6056,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3376,(R (R Z6969 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,Z7113,(R u1 Z89 1)⟩,⟨Z1154,(R Z4488 u112 112),Z7675,Z1154⟩,⟨(R u101 Z1893 101),Z5327,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2894,Z6536,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7227,(R u65 Z434 65)⟩,⟨Z1345,(R (R Z4659 u56 56) u112 112),Z1345,Z1345⟩,⟨(R u108 Z2144 108),(R Z5484 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3112 57),Z6773,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z666,Z4178,Z7357,Z666⟩,⟨Z1503,(R Z5008 u56 56),Z1503,Z1503⟩,⟨(R Z2381 u112 112),(R Z5748 u56 56),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3258,Z6891,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4328,(R (R Z7567 u21 21) u85 85),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1598 91),Z5171,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6136,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3437,Z6993,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3742,Z7140,(R Z162 u8 8)⟩,⟨Z1202,(R Z4528 u112 112),Z7736,Z1202⟩,⟨(R u101 Z1937 101),(R Z5369 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2933 121),Z6622,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z501,Z4072,Z7256,Z501⟩,⟨(R u91 Z1383 91),Z4686,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z5529,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3166,(R (R Z6808 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R Z694 u16 16),Z4212,(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z694 u16 16)⟩,⟨Z1519,Z5060,Z1519,Z1519⟩,⟨(R Z2431 u112 112),Z5854,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨(R Z3286 u56 56),Z6912,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z906,Z4364,(R (R Z7587 u21 21) u85 85),Z906⟩,⟨(R u80 Z1646 80),Z5190,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u101 Z2732 101),Z6255,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3491,Z7015,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,Z7028,(R u1 Z6 1)⟩,⟨(R u27 Z945 27),Z4374,(R (R Z7594 u21 21) u85 85),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5201 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,Z6263,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3750,Z7147,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4538 u56 56),Z7743,(R (R Z1225 u8 8) u56 56)⟩,⟨Z1957,Z5388,Z1957,Z1957⟩,⟨(R u121 Z2939 121),Z6715,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z509,Z4086,Z7264,Z509⟩,⟨(R u91 Z1389 91),(R Z4696 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,(R (R Z5568 u56 56) u112 112),Z2207,Z2207⟩,⟨Z3178,(R (R Z6815 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z700 80),(R Z4228 u112 112),(R (R (R Z7496 u21 21) u82 82) u85 85),(R u80 Z700 80)⟩,⟨Z1528,Z5070,Z1528,Z1528⟩,⟨Z2443,(R Z5863 u56 56),Z2443,Z2443⟩,⟨Z3294,Z6921,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3578,Z7056,(R u65 Z25 65)⟩,⟨(R u52 Z1007 52),Z4414,(R (R Z7621 u21 21) u85 85),(R u52 Z1007 52)⟩,⟨Z1765,Z5241,Z1765,Z1765⟩,⟨Z2800,(R (R Z6405 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨(R Z322 u8 8),Z3817,Z7178,(R Z322 u8 8)⟩,⟨(R u72 Z1241 72),(R Z4608 u56 56),Z7775,(R u72 Z1241 72)⟩,⟨(R u101 Z1995 101),Z5415,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2974 121),Z6738,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z567,Z4122,(R Z7312 u82 82),Z567⟩,⟨(R u91 Z1422 91),Z4726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),Z5606,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,Z6842,Z3200,Z3200⟩⟩,⟨⟨Z722,Z4264,(R Z7520 u82 82),Z722⟩,⟨Z1545,Z5093,Z1545,Z1545⟩,⟨(R u52 Z2553 52),Z5985,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3331,(R Z6956 u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7098 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1114,Z4460,Z7650,Z1114⟩,⟨(R (R u36 Z1840 36) u44 44),Z5300,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2840,(R (R Z6446 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3863,(R Z7213 u82 82),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4640,Z7810,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z5451,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6759,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4156,Z7337,(R u108 Z607 108)⟩,⟨Z1476,Z4949,Z1476,Z1476⟩,⟨Z2348,(R Z5688 u112 112),Z2348,Z2348⟩,⟨Z3234,Z6869,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z759 80),Z4304,(R Z7544 u82 82),(R u80 Z759 80)⟩,⟨(R u27 Z1571 27),(R Z5131 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,Z6070,Z2632,Z2632⟩,⟨Z3385,Z6974,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7122,(R u65 Z115 65)⟩,⟨Z1168,(R Z4500 u56 56),Z7691,Z1168⟩,⟨(R u101 Z1898 101),Z5337,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2907 u116 116),Z6569,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z459,Z3892,Z7233,Z459⟩,⟨(R Z1357 u82 82),(R Z4666 u112 112),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2155 108),(R Z5493 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3136 121),(R Z6794 u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z676,Z4188,Z7364,Z676⟩,⟨Z1508,(R (R Z5038 u56 56) u112 112),Z1508,Z1508⟩,⟨Z2389,(R Z5812 u56 56),Z2389,Z2389⟩,⟨Z3264,Z6898,Z3264,Z3264⟩⟩,⟨⟨(R Z852 u21 21),Z4346,(R (R Z7573 u21 21) u85 85),(R Z852 u21 21)⟩,⟨Z1621,(R Z5176 u112 112),Z1621,Z1621⟩,⟨(R u52 (R u36 Z2663 36) 52),Z6166,(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,⟨Z3446,Z7000,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3548,Z7035,(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4386,(R (R Z7599 u21 21) u85 85),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5205,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6350 u21 21) u82 82) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3760,Z7158,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1229,Z4544,Z7754,Z1229⟩,⟨(R u37 Z1961 37),(R Z5400 u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),Z6720,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4096 u112 112),Z7270,(R u27 Z518 27)⟩,⟨Z1394,Z4704,Z1394,Z1394⟩,⟨(R u108 Z2259 108),Z5579,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3184,Z6820,Z3184,Z3184⟩⟩,⟨⟨Z704,Z4236,(R Z7502 u82 82),Z704⟩,⟨Z1533,Z5076,Z1533,Z1533⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5871 u56 56),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3301,Z6926,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7062,(R u65 Z29 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4426,(R (R Z7626 u21 21) u85 85),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1813 u100 100),Z5249,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2804,(R (R Z6414 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z334 72),Z3824,Z7185,(R u72 Z334 72)⟩,⟨Z1245,Z4616,Z7786,Z1245⟩,⟨(R u101 Z1999 101),Z5426,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2978 121),Z6743,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4130,(R (R Z7320 u21 21) u85 85),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),Z4906,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),(R (R Z5634 u56 56) u112 112),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3204,Z6847,Z3204,Z3204⟩⟩,⟨⟨Z739,Z4278,(R Z7526 u82 82),Z739⟩,⟨Z1549,Z5099,Z1549,Z1549⟩,⟨Z2561,Z6018,Z2561,Z2561⟩,⟨Z3341,(R (R Z6960 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R (R Z7104 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4468,Z7657,(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1881 37),Z5313,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2855,Z6464,Z2855,Z2855⟩⟩,⟨⟨(R u72 Z398 72),Z3873,(R (R Z7218 u21 21) u85 85),(R u72 Z398 72)⟩,⟨Z1321,Z4648,Z7817,Z1321⟩,⟨Z2112,(R Z5460 u56 56),Z2112,Z2112⟩,⟨(R u108 Z3090 108),(R Z6765 u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z618,Z4166,Z7347,Z618⟩,⟨(R Z1495 u85 85),(R Z4984 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2354 u38 38),Z5700,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3241,Z6875,Z3241,Z3241⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4312,(R Z7555 u82 82),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1585 91),Z5136,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2642 u116 116),Z6094,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3413,Z6980,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3697,Z7131,(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),Z4508,Z7699,(R Z1195 u85 85)⟩,⟨(R u101 Z1903 101),Z5349,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2911 u116 116),Z6584,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z474,Z4054,Z7239,Z474⟩,⟨(R u27 Z1372 27),(R Z4672 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),(R Z5503 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),(R Z6798 u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z680,Z4198,Z7371,Z680⟩,⟨Z1512,Z5048,Z1512,Z1512⟩,⟨Z2403,(R Z5841 u112 112),Z2403,Z2403⟩,⟨Z3270,(R (R Z6904 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z890,(R Z4353 u56 56),(R (R Z7578 u21 21) u85 85),Z890⟩,⟨(R Z1630 u16 16),Z5180,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u37 Z2703 37),Z6202,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3460,Z7006,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7041,(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R Z4396 u112 112),(R (R Z7604 u21 21) u85 85),(R u91 Z982 91)⟩,⟨Z1712,(R Z5215 u112 112),Z1712,Z1712⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6368 u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3784,Z7164,(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1233 72),Z4552,Z7760,(R u72 Z1233 72)⟩,⟨(R u37 Z1971 37),(R Z5404 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z6725,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4104,Z7281,(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R Z4711 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5591 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3192,Z6826,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z710 80),Z4246,(R Z7507 u82 82),(R u80 Z710 80)⟩,⟨Z1537,Z5083,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z5961,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3311 u112 112),(R (R (R Z6946 u21 21) u82 82) u85 85),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7085 u82 82),(R u65 Z33 65)⟩,⟨Z1106,(R Z4444 u112 112),Z7633,Z1106⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5255,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2827 u56 56),(R (R Z6420 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z385 72),Z3835,(R Z7203 u82 82),(R u72 Z385 72)⟩,⟨Z1254,(R Z4624 u112 112),Z7794,Z1254⟩,⟨(R u36 Z2016 36),Z5432,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 Z2982 121),(R Z6750 u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4138,(R (R Z7324 u21 21) u85 85),(R u80 Z592 80)⟩,⟨(R u91 Z1430 91),(R Z4930 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),Z5645,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3208,Z6853,Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),(R Z4288 u112 112),(R Z7533 u82 82),(R Z747 u16 16)⟩,⟨(R u27 Z1554 27),(R Z5111 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6046 u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3372,(R (R Z6965 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7109,(R u65 Z68 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4480,Z7664,(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1890 101),(R Z5323 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2888,Z6533,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z411 1),Z3879,(R (R Z7224 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1329,(R Z4656 u112 112),Z7846,Z1329⟩,⟨Z2134,(R Z5477 u56 56),Z2134,Z2134⟩,⟨Z3105,Z6769,Z3105,Z3105⟩⟩,⟨⟨Z643,(R Z4174 u56 56),Z7353,Z643⟩,⟨Z1500,Z4997,Z1500,Z1500⟩,⟨(R Z2378 u112 112),(R (R Z5734 u56 56) u112 112),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3251,(R Z6887 u82 82),Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4322,(R Z7560 u82 82),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1592 91),(R Z5161 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2649 52),(R (R Z6118 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3433,Z6989,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7136,(R u65 Z130 65)⟩,⟨Z1199,Z4520,Z7721,Z1199⟩,⟨(R u101 Z1934 101),Z5360,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2929 57),Z6612,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z481,Z4062,Z7251,Z481⟩,⟨(R u91 Z1380 91),(R Z4680 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2181,Z5519,Z2181,Z2181⟩,⟨Z3155,(R Z6804 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z690,Z4206,Z7376,Z690⟩,⟨Z1516,Z5054,Z1516,Z1516⟩,⟨Z2427,(R (R Z5848 u56 56) u112 112),Z2427,Z2427⟩,⟨Z3277,Z6908,Z3277,Z3277⟩⟩,⟨⟨Z901,Z4358,(R (R Z7583 u21 21) u85 85),Z901⟩,⟨(R u80 Z1640 80),(R Z5187 u56 56),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u37 Z2714 37),Z6251,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3483,Z7011,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7045,(R u65 Z21 65)⟩,⟨(R u52 Z999 52),(R Z4406 u56 56),(R (R Z7610 u21 21) u85 85),(R u52 Z999 52)⟩,⟨(R Z1760 u100 100),(R Z5228 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2792,(R Z6394 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),Z3811,(R Z7174 u82 82),(R u72 Z289 72)⟩,⟨(R u72 Z1237 72),Z4600,Z7770,(R u72 Z1237 72)⟩,⟨(R u101 Z1985 101),Z5409,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2953 57),Z6731,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R Z7308 u82 82),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),(R Z4718 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2278 37),Z5595,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3196,Z6833,Z3196,Z3196⟩⟩,⟨⟨Z714,Z4254,(R Z7513 u82 82),Z714⟩,⟨Z1541,Z5087,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R Z5974 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3316 u112 112),(R Z6950 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7092 u82 82),(R u1 Z37 1)⟩,⟨Z1110,Z4452,Z7644,Z1110⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5294 u56 56) u112 112),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2833,(R (R Z6441 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3858,(R Z7207 u82 82),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4632,Z7805,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2058 u100 100) u112 112),Z5441,(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6754,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4146,Z7332,(R u80 Z602 80)⟩,⟨Z1457,Z4940,Z1457,Z1457⟩,⟨Z2339,(R Z5659 u56 56),Z2339,Z2339⟩,⟨Z3214,Z6858,Z3214,Z3214⟩⟩,⟨⟨(R u80 Z753 80),Z4296,(R Z7538 u82 82),(R u80 Z753 80)⟩,⟨(R u27 Z1564 27),Z5122,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6062,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3378,(R (R Z6970 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7115,(R u1 Z92 1)⟩,⟨Z1156,Z4490,Z7676,Z1156⟩,⟨(R u101 Z1894 101),(R Z5333 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2895,Z6538,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7228,(R u65 Z437 65)⟩,⟨Z1352,(R (R Z4660 u56 56) u112 112),Z1352,Z1352⟩,⟨(R u108 Z2145 108),Z5487,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3117 57),Z6774,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z668,Z4180,Z7359,Z668⟩,⟨Z1504,Z5027,Z1504,Z1504⟩,⟨Z2382,(R Z5749 u56 56),Z2382,Z2382⟩,⟨Z3259,Z6892,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4334,(R (R Z7568 u21 21) u85 85),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1603,(R Z5172 u112 112),Z1603,Z1603⟩,⟨(R u52 Z2656 52),Z6137,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3439,Z6995,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3743,Z7142,(R u72 Z179 72)⟩,⟨Z1203,Z4530,Z7738,Z1203⟩,⟨(R u101 Z1938 101),Z5371,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2934 121),Z6623,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z504,Z4074,Z7257,Z504⟩,⟨(R u91 Z1384 91),Z4688,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),(R Z5535 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3172,(R (R Z6809 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R Z695 u16 16),Z4218,(R (R (R Z7490 u21 21) u82 82) u85 85),(R Z695 u16 16)⟩,⟨Z1520,Z5061,Z1520,Z1520⟩,⟨(R Z2432 u112 112),(R Z5857 u56 56),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨(R Z3288 u56 56),Z6914,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z908,Z4366,(R (R Z7588 u21 21) u85 85),Z908⟩,⟨(R u80 Z1648 80),Z5191,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u101 Z2734 101),Z6256,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3493,Z7022,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3539,Z7029,(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z4376,(R (R Z7595 u21 21) u85 85),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5202,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2758,Z6264,Z2758,Z2758⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,Z7149,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4539 u56 56),Z7745,(R (R Z1226 u8 8) u56 56)⟩,⟨Z1958,(R Z5393 u56 56),Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R Z6717 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z510,Z4088,Z7266,Z510⟩,⟨(R u91 Z1390 91),Z4698,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z5572,Z2222,Z2222⟩,⟨Z3180,(R (R Z6816 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z701 80),Z4230,(R (R (R Z7498 u21 21) u82 82) u85 85),(R u80 Z701 80)⟩,⟨Z1530,Z5072,Z1530,Z1530⟩,⟨Z2449,Z5866,Z2449,Z2449⟩,⟨Z3295,Z6922,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,Z7058,(R u65 Z26 65)⟩,⟨(R u52 Z1008 52),Z4416,(R (R Z7622 u21 21) u85 85),(R u52 Z1008 52)⟩,⟨(R u36 Z1773 36),(R Z5243 u56 56),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2801,(R (R Z6409 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u8 8),Z3818,Z7179,(R Z323 u8 8)⟩,⟨Z1242,Z4610,Z7782,Z1242⟩,⟨(R u101 Z1996 101),Z5416,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2975 121),Z6739,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z579,Z4124,(R Z7314 u82 82),Z579⟩,⟨(R u91 Z1423 91),Z4728,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),(R Z5618 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,Z6843,Z3201,Z3201⟩⟩,⟨⟨Z724,Z4266,(R Z7522 u82 82),Z724⟩,⟨Z1546,(R Z5095 u112 112),Z1546,Z1546⟩,⟨(R u52 Z2554 52),Z5993,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3333,(R Z6957 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7099 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z1115,Z4462,Z7652,Z1115⟩,⟨(R u37 Z1878 37),Z5304,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2841,(R (R Z6447 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z395 72),Z3864,(R Z7214 u82 82),(R u72 Z395 72)⟩,⟨Z1307,Z4642,Z7811,Z1307⟩,⟨(R u121 Z2102 121),Z5452,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6761,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4160,Z7338,(R u80 Z608 80)⟩,⟨Z1477,(R Z4962 u56 56),Z1477,Z1477⟩,⟨(R Z2350 u38 38),(R (R Z5689 u56 56) u112 112),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3237,Z6871,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z760 80),Z4306,(R Z7545 u82 82),(R u80 Z760 80)⟩,⟨(R u27 Z1572 27),Z5133,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2636,Z6072,Z2636,Z2636⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,Z7127,(R u65 Z116 65)⟩,⟨(R Z1170 u21 21),Z4502,Z7694,(R Z1170 u21 21)⟩,⟨(R u101 Z1899 101),Z5339,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2908 u116 116),Z6570,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z460,Z3951,Z7235,Z460⟩,⟨(R Z1358 u82 82),(R Z4667 u112 112),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2156 108),(R Z5495 u56 56),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3137 121),(R Z6795 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z677,Z4190,Z7367,Z677⟩,⟨Z1509,(R Z5039 u112 112),Z1509,Z1509⟩,⟨Z2392,(R Z5813 u56 56),Z2392,Z2392⟩,⟨Z3265,Z6899,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z872 65),Z4348,(R (R Z7575 u21 21) u85 85),(R u65 Z872 65)⟩,⟨(R Z1627 u16 16),(R Z5177 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6171,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3447,Z7001,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7037,(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z4388,(R (R Z7600 u21 21) u85 85),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5206,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6362 u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3762,Z7160,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1230 72),Z4546,Z7756,(R u72 Z1230 72)⟩,⟨(R u37 Z1962 37),(R Z5401 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2945 121),Z6721,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4098,Z7271,(R u27 Z520 27)⟩,⟨(R u27 Z1395 27),Z4706,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),(R Z5582 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3186,Z6821,Z3186,Z3186⟩⟩,⟨⟨Z707,(R Z4238 u56 56),(R Z7503 u82 82),Z707⟩,⟨Z1534,Z5079,Z1534,Z1534⟩,⟨(R (R Z2461 u16 16) u44 44),Z5874,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3303,Z6929,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R (R Z7082 u21 21) u82 82) u85 85),(R u65 Z30 65)⟩,⟨(R Z1040 u116 116),Z4428,(R (R Z7630 u21 21) u85 85),(R Z1040 u116 116)⟩,⟨(R Z1814 u100 100),(R Z5251 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2805,(R (R Z6417 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z352,Z3825,Z7186,Z352⟩,⟨(R u72 Z1246 72),Z4618,Z7788,(R u72 Z1246 72)⟩,⟨(R u101 Z2000 101),(R Z5427 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),Z6745,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4132,(R (R Z7321 u21 21) u85 85),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),Z4909,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),(R Z5636 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,Z6848,Z3205,Z3205⟩⟩,⟨⟨Z742,Z4280,(R Z7529 u82 82),Z742⟩,⟨Z1550,Z5100,Z1550,Z1550⟩,⟨Z2573,Z6022,Z2573,Z2573⟩,⟨Z3351,(R (R Z6961 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R (R Z7105 u21 21) u85 85),(R u65 Z63 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4470,Z7658,(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1885 37),Z5314,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z6494,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3874,(R (R Z7219 u21 21) u85 85),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1324,(R Z4650 u112 112),Z7834,Z1324⟩,⟨Z2117,Z5461,Z2117,Z2117⟩,⟨(R u108 Z3094 108),(R (R Z6766 u21 21) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z621,Z4168,Z7348,Z621⟩,⟨Z1496,Z4986,Z1496,Z1496⟩,⟨Z2374,Z5705,Z2374,Z2374⟩,⟨Z3245,Z6876,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z806 80),Z4314,(R Z7556 u82 82),(R u80 Z806 80)⟩,⟨(R u91 Z1586 91),(R Z5144 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2644 u116 116),(R Z6113 u82 82),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3415,Z6982,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,Z7132,(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),Z4510,Z7702,(R Z1196 u85 85)⟩,⟨(R u101 Z1904 101),(R Z5356 u112 112),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2915 57),Z6605,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z475,Z4056,Z7242,Z475⟩,⟨(R u27 Z1377 27),Z4674,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2161,(R Z5504 u56 56),Z2161,Z2161⟩,⟨(R u121 Z3144 121),(R Z6800 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,Z4200,Z7372,Z681⟩,⟨Z1513,Z5049,Z1513,Z1513⟩,⟨Z2406,(R (R Z5843 u56 56) u112 112),Z2406,Z2406⟩,⟨Z3271,Z6905,Z3271,Z3271⟩⟩,⟨⟨Z894,(R Z4354 u56 56),(R (R Z7579 u21 21) u85 85),Z894⟩,⟨(R Z1631 u16 16),Z5181,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u37 Z2706 37),Z6204,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3462,Z7007,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7042,(R u1 Z18 1)⟩,⟨Z985,Z4398,(R (R Z7606 u21 21) u85 85),Z985⟩,⟨(R u36 Z1726 36),(R Z5218 u56 56),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2780,(R Z6370 u82 82),Z2780,Z2780⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3799,Z7165,(R (R Z271 u8 8) u38 38)⟩,⟨Z1234,(R Z4594 u112 112),Z7761,Z1234⟩,⟨(R u37 Z1972 37),Z5405,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),Z6726,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4106 u56 56),Z7282,(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R Z4712 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z5592,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3193,Z6827,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z711 80),Z4248,(R Z7509 u82 82),(R u80 Z711 80)⟩,⟨Z1538,(R Z5084 u56 56),Z1538,Z1538⟩,⟨(R u121 Z2519 121),Z5963,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3313 u112 112),(R Z6947 u82 82),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7086 u82 82),(R u65 Z34 65)⟩,⟨Z1107,Z4446,Z7637,Z1107⟩,⟨(R u36 Z1822 36),Z5256,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2829 u56 56),(R (R Z6425 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3837,(R Z7204 u82 82),(R u72 Z386 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4626,Z7795,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5436 u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2998,(R (R Z6751 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z593,Z4140,(R (R Z7326 u21 21) u85 85),Z593⟩,⟨Z1446,Z4934,Z1446,Z1446⟩,⟨Z2325,(R Z5648 u56 56),Z2325,Z2325⟩,⟨Z3209,Z6854,Z3209,Z3209⟩⟩,⟨⟨(R Z749 u16 16),Z4290,(R Z7534 u82 82),(R Z749 u16 16)⟩,⟨(R u27 Z1558 27),Z5115,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z6050 u21 21) u85 85),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3373,(R (R Z6966 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,Z7110,(R u65 Z70 65)⟩,⟨(R Z1147 u82 82),Z4482,Z7665,(R Z1147 u82 82)⟩,⟨(R u101 Z1891 101),Z5324,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2889,Z6534,Z2889,Z2889⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R (R Z7225 u21 21) u85 85),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z4657 u56 56) u112 112),Z7848,Z1330⟩,⟨Z2135,Z5479,Z2135,Z2135⟩,⟨(R u57 Z3106 57),Z6770,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,(R Z4175 u56 56),Z7354,Z647⟩,⟨Z1501,Z4999,Z1501,Z1501⟩,⟨(R Z2379 u112 112),(R Z5736 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3252,(R (R Z6888 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4324,(R Z7565 u82 82),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1596 91),(R Z5165 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u36 Z2650 36) 52),Z6130,(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,⟨Z3434,Z6990,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7137,Z141⟩,⟨(R Z1200 u85 85),Z4522,Z7733,(R Z1200 u85 85)⟩,⟨(R u101 Z1935 101),Z5361,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2931 121),Z6618,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z484,Z4066,Z7254,Z484⟩,⟨(R u91 Z1381 91),Z4682,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2193 u44 44),(R Z5525 u112 112),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,(R (R Z6806 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z691,Z4208,Z7385,Z691⟩,⟨Z1517,Z5057,Z1517,Z1517⟩,⟨(R Z2429 u112 112),(R (R Z5849 u56 56) u112 112),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3280,Z6909,Z3280,Z3280⟩⟩,⟨⟨Z904,Z4360,(R (R Z7585 u21 21) u85 85),Z904⟩,⟨(R u80 Z1642 80),(R Z5188 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2722 u21 21),Z6253,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3488,Z7013,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7047,(R u65 Z22 65)⟩,⟨Z1001,(R Z4408 u56 56),(R (R Z7611 u21 21) u85 85),Z1001⟩,⟨(R Z1761 u100 100),(R Z5231 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2794,(R (R Z6401 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z298,Z3813,(R (R Z7175 u21 21) u85 85),Z298⟩,⟨Z1238,Z4602,Z7771,Z1238⟩,⟨(R u101 Z1986 101),(R Z5412 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2955 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4114,(R Z7309 u82 82),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),(R Z4720 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2281 37),Z5596,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3197,Z6837,Z3197,Z3197⟩⟩,⟨⟨Z715,Z4256,(R Z7516 u82 82),Z715⟩,⟨Z1542,Z5089,Z1542,Z1542⟩,⟨(R u121 Z2532 121),(R (R Z5977 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,(R Z6951 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R (R Z7095 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1111,(R Z4454 u56 56),Z7646,Z1111⟩,⟨(R u36 Z1831 36),(R Z5295 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2834,(R (R Z6442 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z391 72),Z3859,(R Z7209 u82 82),(R u72 Z391 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4634 u56 56),Z7806,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2067 57),Z5443,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6755,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4147,Z7333,(R u80 Z603 80)⟩,⟨(R Z1469 u21 21),(R Z4945 u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z5661,Z2341,Z2341⟩,⟨Z3219,Z6860,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z754 80),(R Z4298 u56 56),(R Z7540 u82 82),(R u80 Z754 80)⟩,⟨(R u27 Z1565 27),(R Z5123 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6065,Z2594,Z2594⟩,⟨Z3380,Z6971,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,Z7116,(R u1 Z99 1)⟩,⟨Z1157,Z4492,Z7679,Z1157⟩,⟨(R u101 Z1895 101),Z5334,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2899,Z6549,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z441 65),Z3888,Z7229,(R u65 Z441 65)⟩,⟨(R Z1354 u82 82),(R Z4662 u112 112),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2147 108),(R Z5488 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3118 57),Z6776,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z669,Z4182,Z7360,Z669⟩,⟨Z1505,(R Z5029 u112 112),Z1505,Z1505⟩,⟨Z2385,(R Z5796 u112 112),Z2385,Z2385⟩,⟨Z3260,Z6893,Z3260,Z3260⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4338,(R (R Z7569 u21 21) u85 85),(R (R u80 Z826 80) u112 112)⟩,⟨Z1606,(R Z5173 u112 112),Z1606,Z1606⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6139,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3441,Z6996,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3746,Z7143,(R u72 Z184 72)⟩,⟨Z1206,Z4532,Z7739,Z1206⟩,⟨(R u101 Z1939 101),Z5372,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2935 121),Z6683,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z506,Z4076,Z7260,Z506⟩,⟨(R u91 Z1385 91),Z4690,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),(R Z5538 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3173,(R (R Z6810 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R Z697 u16 16),Z4220,(R (R (R Z7491 u21 21) u82 82) u85 85),(R Z697 u16 16)⟩,⟨Z1522,Z5065,Z1522,Z1522⟩,⟨(R Z2433 u112 112),(R Z5858 u56 56),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨(R Z3290 u56 56),Z6915,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z909,Z4368,(R (R Z7589 u21 21) u85 85),Z909⟩,⟨(R u80 Z1651 80),Z5192,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2738 101),Z6258,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3495,Z7024,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37434 ok37434)
