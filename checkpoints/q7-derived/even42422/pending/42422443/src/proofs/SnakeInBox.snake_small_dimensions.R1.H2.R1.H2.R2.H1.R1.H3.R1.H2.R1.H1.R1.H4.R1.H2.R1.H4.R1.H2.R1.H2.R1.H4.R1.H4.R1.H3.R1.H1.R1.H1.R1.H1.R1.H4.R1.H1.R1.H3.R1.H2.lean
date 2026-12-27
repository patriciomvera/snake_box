import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 12013928496) (lf 1794187) (lf 1794187)) (node (lf 141303419347121) (lf 1062977066146562080) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9961593097067773902854) (lf 16912572540) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477609) (lf 1080966172666970140) (lf 4362477609) (lf 4362477609)) (node (lf 794649) (lf 6936642381429482881036) (lf 794649) (lf 794649)) (node (lf 2056315) (lf 14899789918) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 1080971125033140276) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 1062977064804384780) (lf 6510338081) (lf 6510338081)) (lf 70927023841401)) (node (node (lf 53328528793629) (lf 1144052853146370172) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114341567) (lf 9298240000213807661152) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803241) (lf 1044923084815204378) (lf 136905372803241) (lf 136905372803241)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 138553766936676) (lf 3959808043) (lf 3959808043)) (node (lf 16040714383) (lf 1900663) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 129753378816036) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1026943867054456860) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 9445426597056309575692) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 15973810286) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 1080969473014235200) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 8265006135112823734324) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 103363622961166) (lf 6913040483) (lf 6913040483)) (lf 70926621089889)) (node (node (lf 1008911880453079192) (lf 16107044892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228420168508112928) (lf 135804451094620) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1126030764565946594) (lf 1044938477978222618) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 7315365937) (lf 8855392002071987912728) (lf 7315365937) (lf 7315365937)) (node (lf 134155184283858) (lf 127552745177100) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 15972810794) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 138551552344092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 6936804533563976614036) (lf 9150341752166807830558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9298167940976811344076) (lf 8707601870102859120652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719037)) (node (node (lf 1302559) (lf 1135023663659057236) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 9298276008120105762874) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081112293) (lf 8117288049742616723476) (lf 134706081112293) (lf 134706081112293)) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 102265856147496) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 990890333708189708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1957999) (lf 8117306070738196004896) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 92369178402950) (lf 13087752250) (lf 92369178402950) (lf 92369178402950)) (node (lf 131404458762415) (lf 1080956277062172700) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272597) (lf 12617580604) (lf 6510272597) (lf 6510272597)) (node (lf 1040503) (lf 8191345257408394657840) (lf 1040503) (lf 1040503))) (node (node (lf 14429642887) (lf 1008898684836642856) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 9371810772940340330536) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 103363488743436) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 87421577519247) (lf 1144037459983581280) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551351550138) (lf 8855401042256591503444) (lf 138551351550138) (lf 138551351550138)) (node (lf 128108608413863) (lf 15570468884) (lf 128108608413863) (lf 128108608413863)) (lf 3178765)) (node (node (lf 15503532199) (lf 139649654702126) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1112511164086730778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762366017710) (lf 8781442900588476366880) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 126458065109076) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 1112519961656279088) (lf 14832738445) (lf 14832738445)) (node (lf 1153054011731837104) (lf 990882084149346340) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 783713206178758790) (lf 83572212072472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783081) (lf 1008911876090232860) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 17181491328) (lf 17114833147) (lf 17114833147))) (node (node (lf 85231410240267290920763402) (lf 1008908580441292858) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8855392014166615818286) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 84671925010446) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808625)) (node (node (lf 35736342732825) (lf 123155503644696) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 9372081019704308629600) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425576) (lf 8707601877799440515098) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 3288686605) (lf 138554572243056) (lf 3288686605) (lf 3288686605)) (node (lf 14295916691) (lf 15973376110) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 108863462703146) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 92368305192988) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 1144037459110920220) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 6936696424625011425292) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 140753461313646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569883) (lf 1135012668542779456) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 9371954894725486215220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 15570419726) (lf 15772475619) (lf 15772475619)) (lf 141304359002361)) (node (node (lf 11208532131) (lf 92369580261406) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 1112477078286237708) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389501029) (lf 122056126218266) (lf 8389501029) (lf 8389501029)) (lf 3473717))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 7315365901) (lf 8855446045267516456984) (lf 7315365901) (lf 7315365901)) (node (lf 1098999269653364884) (lf 792714907404861460) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 140753058660394) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 837756401438113822) (lf 1237015) (lf 1237015)) (node (lf 466983) (lf 9298113863140357341214) (lf 466983) (lf 466983)) (node (lf 1135028616763703500) (lf 9395585036) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 1026938375871692886) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362575901) (lf 9150539929242110165056) (lf 4362575901) (lf 4362575901)) (node (lf 1099008067021611234) (lf 9932455956) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956119745)) (node (node (lf 1026919682362613922) (lf 125355600674856) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602264933327044768) (lf 1062947927746248716) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291503) (lf 846764694902751264) (lf 69826438291503) (lf 69826438291503)) (lf 3440961))) (node (node (node (lf 221195) (lf 14228676692) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 864786790262095900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 14899282014) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 1044957171152568368) (lf 2089207) (lf 2089207))) (node (node (lf 10330428900450345598996) (lf 1135014319756378152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 8855392010868080934952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699514015) (lf 127556637523980) (lf 140202699514015) (lf 140202699514015)) (lf 141304358887647)) (node (node (lf 122608365592731) (lf 1135032463510175844) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 9150621005030519259220) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 8191345242015231868948) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293453)) (node (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 1112511164489383968) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 1044938478380875808) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 123159664394326) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 135805256826940) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 8117360116132747804708) (lf 1007715) (lf 1007715))) (node (node (lf 7600842271574514024582) (lf 878300893584719896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564880040) (lf 1144019866924613660) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869851) (lf 693631311247785996) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 129757136912476) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983952621706) (lf 1135009370007896122) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9150449853405299277976) (lf 9150593962542034059310) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 87970459942926) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743041)) (node (node (lf 10625756967207516225564) (lf 12080021532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 9298276037806919712880) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 1062934181702877210) (lf 7449976939) (lf 7449976939)) (lf 3277089))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 7315218469) (lf 139654889193596) (lf 7315218469) (lf 7315218469)) (node (lf 8043744303020015894674) (lf 1112519964743286878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 1071953475719790634) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 116557561364508) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568007182266614972436) (lf 1117024657037197340) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 1044923083875680268) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768237)) (node (node (lf 33537319477261) (lf 963886881576763476) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 9150539925943575281722) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 6936669407425293664276) (lf 1876069) (lf 1876069)) (lf 141304358969537)) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 806241099718197260) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091597) (lf 140747824168986) (lf 139104396091597) (lf 139104396091597)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 1008893184392282140) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 108862658117668) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 8707709976285125509168) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 9298239963929923944478) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 6936768482219049484300) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131196)) (node (node (lf 88521357615247) (lf 1144031966183538774) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107765) (lf 9371954901322555981888) (lf 8389107765) (lf 8389107765)) (node (lf 1099008066820260004) (lf 8117360107336654782484) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171569856)) (node (node (lf 1026919682362613892) (lf 102266258800686) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1859779) (lf 16577052686) (lf 1859779) (lf 1859779)) (node (lf 110621361574202983892762670) (lf 1062937480237760544) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3195205))) (node (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 864790088797028380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885273) (lf 17180983424) (lf 8120885273) (lf 8120885273)) (node (lf 13872528070710259515448) (lf 122058407919676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520954912905) (lf 1026927929101942830) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639541) (lf 8265105207707556298792) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 129751768203276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824383)) (node (node (lf 8191075032088930599054) (lf 1117024658312331376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 9372026969911710318676) (lf 4228341807) (lf 4228341807)) (node (lf 136904835916005) (lf 1153049057888829460) (lf 136904835916005) (lf 136904835916005)) (lf 3260687)) (node (node (lf 10920724719606218145828) (lf 131953878499386) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679499) (lf 103366105989162) (lf 1679499) (lf 1679499)) (node (lf 13577380161132323242032) (lf 122056528871456) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 136354475212896) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 14899634270) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1071965573972082724) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 963877532842246168) (lf 10403094675) (lf 10403094675)) (node (lf 131954281685160) (lf 1135023662652096540) (lf 131954281685160) (lf 131954281685160)) (node (lf 16846135515) (lf 8117261023746805940236) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 129757271130206) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888236557) (lf 1008911878976176192) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 9298276001523035996206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 96766553096206) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 14362001436) (lf 123708011454623) (lf 123708011454623)) (node (lf 96716463925156082222497824) (lf 135800021909530) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 8191147086930162090010) (lf 15906726115) (lf 15906726115)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 4094042149) (lf 7822203197156533583896) (lf 4094042149) (lf 4094042149)) (node (lf 696341) (lf 1153057310131617900) (lf 696341) (lf 696341)) (node (lf 8121131109) (lf 14764703786) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190661) (lf 131954482479132) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 1144050653250650140) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441811996) (lf 738667307521572876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067180221)) (node (node (lf 51129237020685) (lf 1035944475614822484) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 9298194943326812946490) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418382426148) (lf 9445426601454356086804) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304224751857)) (node (node (lf 6778429477) (lf 136350046027806) (lf 6778429477) (lf 6778429477)) (node (lf 106115288670369) (lf 9395658764) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080994218402152652) (lf 1062977065743908890) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3391803))) (node (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 91277957943850287122169894) (lf 864783491727163420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951382) (lf 129751499767850) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 15570698288) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 783718703467708456) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 7822257249148155150376) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 8191147079233580695564) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872510601273245884)) (node (node (lf 122606352326807) (lf 1117015865977405536) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 9298276011418640646208) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777123) (lf 8707709960891962720276) (lf 131407277777123) (lf 131407277777123)) (lf 3318163)) (node (node (lf 6912598055) (lf 125356003328046) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575865442498) (lf 1112492472388780058) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140203907735759) (lf 8117360113933724549152) (lf 140203907735759) (lf 140203907735759)) (lf 3342661))) (node (node (node (lf 112159649513604) (lf 16107266160) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583703087) (lf 864793387331960860) (lf 7583703087) (lf 7583703087)) (node (lf 991317) (lf 78074720927756) (lf 991317) (lf 991317)) (node (lf 9445854497302812360888) (lf 140750105870396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 1135014320159031342) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 9298167911833444024360) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 1044956069225005068) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 8191210140077751713934) (lf 1135043454868357240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9150593984532266614870) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915945) (lf 6936696432321592819738) (lf 136904835915945) (lf 136904835915945)) (lf 3277077)) (node (node (lf 1333096279248805924) (lf 123158187999296) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1695883) (lf 129754385449002) (lf 1695883) (lf 1695883)) (node (lf 141303419363561) (lf 140748226822176) (lf 141303419363561) (lf 141303419363561)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 117661971955796) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925259) (lf 16577331248) (lf 1925259) (lf 1925259)) (node (lf 141303419314353) (lf 1153049058694135840) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961593105863866925062) (lf 16913031292) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7583703081) (lf 1116994970222805020) (lf 7583703081) (lf 7583703081)) (node (lf 8120967193) (lf 81373255860236) (lf 8120967193) (lf 8120967193)) (node (lf 8523849851) (lf 1900742) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635262088) (lf 1116999922052169780) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 9297996778346138517550) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 81373390077966) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841393)) (node (node (lf 35736342749209) (lf 1144052856904466556) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 9372026976508780085344) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664621465828) (lf 8707583863400931000346) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136354877866086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998018190) (lf 2023656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023635) (lf 130852890460196) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1080987063388209180) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 6051252709085342334988) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 17181769856) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069845) (lf 1080971125838446656) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610971) (lf 8265096207105371308084) (lf 138001528610971) (lf 138001528610971)) (node (lf 13060772241828668530722) (lf 13288718350) (lf 13060772241828668530722) (lf 13060772241828668530722)) (lf 70926621089857)) (node (node (lf 123158188531870) (lf 16643981340) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421873) (lf 16577790088) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941613) (lf 8707709964190497603610) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 7315267597) (lf 9150539907251877609496) (lf 7315267597) (lf 7315267597)) (node (lf 120960574963860) (lf 1062926487001071628) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566517) (lf 17180917802) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 139651063988252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 9297942726354516951070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008927827197329612) (lf 792710503452721164) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304224653533)) (node (node (lf 18144022454287) (lf 1135023667417153620) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362575925) (lf 9372062984415078187066) (lf 4362575925) (lf 4362575925)) (node (lf 130307766132901) (lf 1044923084412551188) (lf 130307766132901) (lf 130307766132901)) (lf 141304224555201)) (node (node (lf 125905424130181) (lf 105564391079976) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545776) (lf 1112510063635562508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574823) (lf 1044925284241145888) (lf 69826572574823) (lf 69826572574823)) (lf 3350935))) (node (node (node (lf 92369178402948) (lf 12886040640) (lf 92369178402948) (lf 92369178402948)) (node (lf 131403519221903) (lf 1116985074618007580) (lf 131403519221903) (lf 131403519221903)) (node (lf 712789) (lf 1622152) (lf 712789) (lf 712789)) (node (lf 974951) (lf 1044956071640924208) (lf 974951) (lf 974951))) (node (node (lf 7895918115861830975622) (lf 1026927928699289640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 7896161319033439420456) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 8117414146134136815628) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985967)) (node (node (lf 122606218076311) (lf 1144037463741677664) (lf 122606218076311) (lf 122606218076311)) (node (lf 138551150198964) (lf 9150548947436481200212) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407143526599) (lf 129752305074196) (lf 131407143526599) (lf 131407143526599)) (lf 3195149)) (node (node (lf 11745419427) (lf 105565196386356) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 135805256548378) (lf 745551) (lf 745551)) (node (lf 8855513644349823500462) (lf 103364830920736) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 136353669906516) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 12617932860) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731804336) (lf 1062939679261016100) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927828394254614662) (lf 711652313336627224) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607919) (lf 1026926274868150300) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376104027) (lf 9445399575458545303564) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 129757942956140) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590831888008332066826) (lf 1008913531397734458) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 9150539919346505515054) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 720654008523685902) (lf 8657838113) (lf 8657838113)) (lf 70927023808609)) (node (node (lf 53330676293661) (lf 10603446300) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 9298240003512342544486) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465768) (lf 792718200034115610) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 7315267627) (lf 139654083887216) (lf 7315267627) (lf 7315267627)) (node (lf 14698602707) (lf 16577839214) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 11811553322) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 102263909990428) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 1135032458745249820) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057749) (lf 87970325725196) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 1153049062720667740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450842) (lf 9372026952319524274228) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 129751902421006) (lf 15504007331) (lf 15504007331)) (lf 141304359002337)) (node (node (lf 15235063971) (lf 95668115193886) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 1112479277309526028) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091627) (lf 15570518042) (lf 139104396091627) (lf 139104396091627)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 1138716) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 9933226004) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712114405) (lf 103365904662576) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 864777999202385950) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 8412724190796216795166) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232471756) (lf 990868890009813004) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139104664527037)) (node (node (lf 86441664369572614550798358) (lf 1080981571400237142) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140541) (lf 8855446067257749012544) (lf 8389140541) (lf 8389140541)) (node (lf 9003074085041039229092) (lf 1062930883167993876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141303419248833)) (node (node (lf 1026913085091496068) (lf 131952670539816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602263833815416992) (lf 1112518859728715788) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332567834702) (lf 10737762336) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522881))) (node (node (node (lf 352267) (lf 14362435670) (lf 352267) (lf 352267)) (node (lf 1071953480082833550) (lf 954858784151683100) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510272537) (lf 1900680) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 8707863098672456384560) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 864786795295408174) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 9150539916047970631720) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 120955675049996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887615)) (node (node (lf 122606218043535) (lf 1144039662764933220) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 9298194957620464107604) (lf 4362592303) (lf 4362592303)) (node (lf 9076843046387410583718) (lf 1044956069761875988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326221)) (node (node (lf 15503515783) (lf 116560715481146) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 1153057305031344160) (lf 1679555) (lf 1679555)) (node (lf 1974385) (lf 8707709967489032486944) (lf 1974385) (lf 1974385)) (lf 3195229)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 139652339056726) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989263) (lf 1622195) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 8707655926492527198244) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 864774700667502616) (lf 1204243) (lf 1204243)) (node (lf 131953275027624) (lf 1008922871206674460) (lf 131953275027624) (lf 131953275027624)) (node (lf 6376087579) (lf 6493947545257412608012) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 130856648556636) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983751221386) (lf 1135014320964337722) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 90169483231246) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 10625756967207516209176) (lf 12482723868) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 9372063014101892137072) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315742763) (lf 6936768489915630878746) (lf 7315742763) (lf 7315742763)) (lf 3326241))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 4093992973) (lf 954846689523630104) (lf 4093992973) (lf 4093992973)) (node (lf 1744981) (lf 1153057309192093790) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 12616957994) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 123154631229468) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 1135039055815114780) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861204) (lf 8707583855704349605900) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768221)) (node (node (lf 51129505521677) (lf 1008922874092453972) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575931) (lf 9298113878533520130106) (lf 4362575931) (lf 4362575931)) (node (lf 6778806309) (lf 891797398547021844) (lf 6778806309) (lf 6778806309)) (lf 141304358904033)) (node (node (lf 3557105701) (lf 123155906297886) (lf 3557105701) (lf 3557105701)) (node (lf 106115557105825) (lf 1112485874379390988) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127590605) (lf 8191345245313766752282) (lf 139104127590605) (lf 139104127590605)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 11275427880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1144001175226662940) (lf 61026184060943) (lf 61026184060943)) (node (lf 118211661586583) (lf 11006967844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 13288996912) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 9372080983420424912926) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 891809492638236684) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345000124)) (node (node (lf 105014166282395) (lf 1080987065200279648) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107741) (lf 9150666030031676768320) (lf 8389107741) (lf 8389107741)) (node (lf 1099008067021611172) (lf 103364025614356) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506746634698944)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 827477) (lf 1112477078823108628) (lf 827477) (lf 827477)) (node (lf 140203907735787) (lf 6936768493214165762080) (lf 140203907735787) (lf 140203907735787)) (lf 3227973))) (node (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 954862082686615580) (lf 1450033) (lf 1450033)) (node (lf 794709) (lf 127558113886300) (lf 794709) (lf 794709)) (node (lf 141303956283625) (lf 15570796604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349909) (lf 1035935128356700206) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 9150548923247225389096) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 130851279847436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 1117024662070427760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 9298276022413756923988) (lf 4228341791) (lf 4228341791)) (node (lf 128108608659625) (lf 6051252716781923729434) (lf 128108608659625) (lf 128108608659625)) (lf 3326223)) (node (node (lf 1333091880732508196) (lf 136351925076026) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695939) (lf 1466410) (lf 1695939) (lf 1695939)) (node (lf 132507192107241) (lf 15570567200) (lf 132507192107241) (lf 132507192107241)) (lf 3162463)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165199) (lf 16577708126) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 120957285662756) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 1008889888743620632) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 1008923970718318620) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 8191048000041778364428) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 130856782774366) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537319477275) (lf 1008913531800387648) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 8117360104038119899150) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889525345)) (node (node (lf 123708011454617) (lf 15033171996) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241712) (lf 135802303610940) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 1044931880908357658) (lf 16846266603) (lf 16846266603)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 3288637453) (lf 7822284261949826400280) (lf 3288637453) (lf 3288637453)) (node (lf 6241820693) (lf 792710509358350348) (lf 6241820693) (lf 6241820693)) (node (lf 8121131093) (lf 14898937898) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136316053) (lf 136348770959388) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1144052852273938460) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218715) (lf 6493992581253686394892) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149)) (node (node (lf 51131384569877) (lf 1080980471888609364) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 9150666026733141884986) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132963) (lf 6493974571253223391252) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 138549069316126) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 12013633548) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135039063399416012) (lf 1153049058291482650) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440955))) (node (node (node (lf 83572078723204) (lf 12080734260) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524477583) (lf 954855485616750620) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108003719927611542) (lf 11812274224) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 864783496760524840) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 9150422822457658785832) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 1044931879968833548) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2089087)) (node (node (lf 105014166282383) (lf 1135030260728823904) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565801365684) (lf 9372062987713613070400) (lf 105565801365684) (lf 105565801365684)) (node (lf 128108608643271) (lf 990900779605524500) (lf 128108608643271) (lf 128108608643271)) (lf 3514795)) (node (node (lf 11342766243) (lf 131953073193006) (lf 11342766243) (lf 11342766243)) (node (lf 963883583311200390) (lf 12013748250) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203907735727) (lf 8191147090228696973344) (lf 140203907735727) (lf 140203907735727)) (lf 3162443))) (node (node (node (lf 112159649513604) (lf 16107724912) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737416622121) (lf 954865381221548060) (lf 35737416622121) (lf 35737416622121)) (node (lf 696345) (lf 5682263784414951669772) (lf 696345) (lf 696345)) (node (lf 1153058410315284664) (lf 1044956072446230588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 954870335466537012) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639513) (lf 9298239969427482083368) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8707854071681992327180) (lf 70925010329693) (lf 70925010329693)) (lf 9445881518900173848766)) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 9372081014206750490710) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803301) (lf 87971265249306) (lf 136905372803301) (lf 136905372803301)) (lf 3326229)) (node (node (lf 97318121824421) (lf 131954281152576) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 135805524607018) (lf 1794243) (lf 1794243)) (node (lf 132507192074417) (lf 1044956070567182368) (lf 132507192074417) (lf 132507192074417)) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 123159530176596) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226382986) (lf 1112510066051481648) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9445818464107210014896) (lf 792723697592254500) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961593105864873598986) (lf 17046790270) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7583834161) (lf 1135009369000722460) (lf 7583834161) (lf 7583834161)) (node (lf 991257) (lf 8117234002149041668108) (lf 991257) (lf 991257)) (node (lf 8389615675) (lf 15839314028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 8855301942174068244526) (lf 12953526441) (lf 12953526441)) (node (lf 8657838173) (lf 5903651735997144842254) (lf 8657838173) (lf 8657838173)) (lf 70927023841377)) (node (node (lf 53328528793625) (lf 10200776728) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 9298276029010826690656) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 6493992588950267789338) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326235))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 3288686629) (lf 138553901154406) (lf 3288686629) (lf 3288686629)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8707854084876131860516) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1117015860944044060) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 720652909012058124) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 130857722298476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 1116998270033264704) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295844221082) (lf 9371900851529957670964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 120955809267726) (lf 15504023779) (lf 15504023779)) (lf 70926620958785)) (node (node (lf 123158188531864) (lf 16912449564) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691421857) (lf 806229005090111500) (lf 106115691421857) (lf 106115691421857)) (node (lf 68727060930661) (lf 13288816666) (lf 68727060930661) (lf 68727060930661)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 4093943821) (lf 8265105198911463276568) (lf 4093943821) (lf 4093943821)) (node (lf 1098999269653364884) (lf 792711608869978126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 127558113525802) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087049461892) (lf 783713205909569566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 8855392005370522796062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232520916) (lf 846753699786473484) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224653501)) (node (node (lf 52229017165851) (lf 1144030866671910996) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 9372080998813587701818) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705812644005) (lf 8707583860102396117012) (lf 134705812644005) (lf 134705812644005)) (lf 141303956250849)) (node (node (lf 125906229436549) (lf 116559507521576) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 1112511163147206668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856897071) (lf 8707601881097975398432) (lf 62129856897071) (lf 62129856897071)) (lf 3375425))) (node (node (node (lf 106507) (lf 13087801408) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 1134999473395925020) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885333) (lf 15570878600) (lf 8120885333) (lf 8120885333)) (node (lf 974935) (lf 8707854091473201627184) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 1080956278874701864) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 8265096200508301541416) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 1044938477038698508) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985951)) (node (node (lf 105014032031887) (lf 1080989267981631588) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551351550132) (lf 9150593983432754987092) (lf 138551351550132) (lf 138551351550132)) (node (lf 131407143297191) (lf 130851816718356) (lf 131407143297191) (lf 131407143297191)) (lf 3244301)) (node (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 1112485875721568288) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 8117414157129253093408) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (node (lf 129757137707148) (lf 16577429564) (lf 129757137707148) (lf 129757137707148)) (node (lf 1153054011597586608) (lf 891809494248849444) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 927837190347636870) (lf 878294296514854936) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132504104607913) (lf 1080969471201902620) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241869907) (lf 5903651734897633214476) (lf 6241869907) (lf 6241869907)) (node (lf 16980599003) (lf 122060555403356) (lf 16980599003) (lf 16980599003))) (node (node (lf 837756402512576650) (lf 1116994971498381370) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622825) (lf 9298113871936450363438) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 6493974567954688507918) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)) (node (node (lf 53330676293657) (lf 11274616860) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 9298276032309361573990) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621449384) (lf 846761396367867930) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 4093992997) (lf 138555109113976) (lf 4093992997) (lf 4093992997)) (node (lf 14430134419) (lf 1112511168515915868) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 990888681219162154) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 107214866432028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1117019159478976540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555767837) (lf 8117288045344570212364) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 1062977070307311710) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537319477269) (lf 1144019867797536832) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 7896161328929044070458) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772442787) (lf 130851414065166) (lf 15772442787) (lf 15772442787)) (lf 141304359002305)) (node (node (lf 15235080355) (lf 102265185058846) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 98415686270988) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104396091621) (lf 129752707727386) (lf 139104396091621) (lf 139104396091621)) (lf 3522869))) (node (node (node (lf 13355835527) (lf 1597468) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 9372026936926361485336) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 10335879194) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 8117414165925346115632) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1008893187278503966) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 9298194927933650157598) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 1062926485121482764) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 86441664369572614550765582) (lf 1117010368419266646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311901) (lf 9150593972437638709312) (lf 68723839311901) (lf 68723839311901)) (node (lf 1062977070778040484) (lf 6936768486617095995412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9482770506747171700960)) (node (node (lf 8412526037914533249156) (lf 136350717116456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 1153057303689166860) (lf 1630403) (lf 1630403)) (node (lf 110620845065368920025317422) (lf 999887084515049504) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3547567))) (node (node (node (lf 1155211) (lf 14362894422) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410574) (lf 1080959575597105180) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 991319) (lf 15838806124) (lf 991319) (lf 991319)) (node (lf 2023639) (lf 13289095228) (lf 2023639) (lf 2023639))) (node (node (lf 84122774184073) (lf 878307492130979886) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 9298113868637915480104) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 122055186694156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358756543)) (node (node (lf 122608365592719) (lf 1117019164512288870) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 9150666041026793046100) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 8707854076080038838292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383)) (node (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 12013830180) (lf 1794253) (lf 1794253)) (node (lf 62129856946225) (lf 13288865824) (lf 62129856946225) (lf 62129856946225)) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 125359358771296) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731087) (lf 2023622) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 103365099356196) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 878307490654584856) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685166) (lf 1080980466318344220) (lf 131954281685166) (lf 131954281685166)) (node (lf 14967087323) (lf 6936669403027247153164) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 140752253354076) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 1144021520219095098) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 9298239972726016966702) (lf 33539064422427) (lf 33539064422427)) (node (lf 140752589668572) (lf 9529802766) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590897)) (node (node (lf 106113677910169) (lf 12885426204) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 9372081028500401651824) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449960491) (lf 96767358402586) (lf 7449960491) (lf 7449960491)) (lf 3375401))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 7315365931) (lf 1080947480969052184) (lf 7315365931) (lf 7315365931)) (node (lf 761941) (lf 135805659840622) (lf 761941) (lf 761941)) (node (lf 2007157) (lf 1062952873400696874) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 123158389325852) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 1144046255204073500) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839366271999406669852) (lf 8781370831999322030092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768189)) (node (node (lf 51131384602653) (lf 1008922877850550356) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311931) (lf 9371900854828492554298) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 84672327663636) (lf 7315693605) (lf 7315693605)) (lf 141304358904001)) (node (node (lf 6778331173) (lf 125354929586206) (lf 6778331173) (lf 6778331173)) (node (lf 141300197728433) (lf 846775145632071692) (lf 141300197728433) (lf 141300197728433)) (node (lf 9298240007368016167116) (lf 1044956070164529178) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 13087604776) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810447) (lf 783718697226534940) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 96766150443050) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 120958090969136) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 1134993976845107230) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 7822203205952626606120) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 96766418878476) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513899808129212)) (node (node (lf 122606352326811) (lf 1080987068958376032) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 9298239982621621616704) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892455) (lf 8117414150532183326740) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392)) (node (node (lf 3154452519) (lf 116559910174766) (lf 3154452519) (lf 3154452519)) (node (lf 178127595274244) (lf 1112485874916261908) (lf 178127595274244) (lf 178127595274244)) (node (lf 140203907735783) (lf 891809493980413984) (lf 140203907735783) (lf 140203907735783)) (lf 3260741))) (node (node (node (lf 1206980094170578948) (lf 15302418532) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3288719401) (lf 1116991671687872540) (lf 3288719401) (lf 3288719401)) (node (lf 8120967253) (lf 5903597691702104670220) (lf 8120967253) (lf 8120967253)) (node (lf 141303956185273) (lf 129754989428796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094446217) (lf 1080959577409585198) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 8855446054063609479208) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 140746884644876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104910) (lf 1135039060579942512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 9372062998708729348180) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803303) (lf 720660605593452570) (lf 136905372803303) (lf 136905372803303)) (lf 3178773)) (node (node (lf 1333096278779019300) (lf 138550948364346) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794255) (lf 2023466) (lf 1794255) (lf 1794255)) (node (lf 141303419363565) (lf 129753110380576) (lf 141303419363565) (lf 141303419363565)) (lf 3211615)))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845519) (lf 1900595) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 122056797306916) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1080981565829988380) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 1044919785340747788) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 140752387571806) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 1026927930309902400) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668512) (lf 8191147080333092323342) (lf 140752589668512) (lf 140752589668512)) (lf 70926889525313)) (node (node (lf 105563922088088) (lf 15301640220) (lf 105563922088088) (lf 105563922088088)) (node (lf 96718788228421268288241696) (lf 1466504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 103364428267546) (lf 16040943843) (lf 16040943843)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 7315267621) (lf 7896161310237346398232) (lf 7315267621) (lf 7315267621)) (node (lf 121510330785941) (lf 9396355084) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 1900586) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 136352529055772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 7822176178857304195102) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103322218709) (lf 90169349013516) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719085)) (node (node (lf 51131384569869) (lf 1117009265149542484) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 9298239979323086733370) (lf 4094124061) (lf 4094124061)) (node (lf 128108474425509) (lf 6936696429023057936404) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 139648580960286) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 9396215820) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135037413930598604) (lf 738678302637850656) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473723))) (node (node (node (lf 92368171745412) (lf 13087703092) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403519221927) (lf 1008898681950502940) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553853078) (lf 990888684172312624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040562678857908) (lf 130853695766576) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 123710025195735) (lf 8707655913298387664908) (lf 123710025195735) (lf 123710025195735)) (lf 70927023726687)) (node (node (lf 122606352326799) (lf 1135030264486920288) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671898730676) (lf 9372081002112122585152) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 131407277777095) (lf 120956211920916) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 11745435815) (lf 136351119769646) (lf 11745435815) (lf 11745435815)) (node (lf 1035941177349128326) (lf 990890334647713818) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 1044931881311010848) (lf 140203773452463) (lf 140203773452463)) (lf 3195211))) (node (node (node (lf 13691363466) (lf 16644137080) (lf 13691363466) (lf 13691363466)) (node (lf 62125695688745) (lf 1008908577555300380) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 5903624713299868942348) (lf 8120868889) (lf 8120868889)) (node (lf 1121531563521933496) (lf 8707854098070271393852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302635278484) (lf 1008905281906409524) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 9298275998224501112872) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 9445723834631716569100) (lf 53332690051105) (lf 53332690051105)) (lf 9408965512754617893054)) (node (node (lf 18144022470681) (lf 1144050654123114616) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 9150612004428334268512) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388457) (lf 8117288053041151606810) (lf 132506789388457) (lf 132506789388457)) (lf 3490073)) (node (node (lf 92919941079177) (lf 136352327729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 135805658841130) (lf 1925315) (lf 1925315)) (node (lf 141303419347177) (lf 8707854082677108604960) (lf 141303419347177) (lf 141303419347177)) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 125358553464916) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 1112518862144634928) (lf 15906611405) (lf 15906611405)) (node (lf 1085498367919587504) (lf 11006197796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113811198697607) (lf 17047249022) (lf 113811198697607) (lf 113811198697607)) (node (lf 62126769446953) (lf 954868679756480540) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786155032) (lf 1044916486805815308) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8523833403) (lf 15973531758) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 864793392365174842) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 8265096203806836424750) (lf 12953526425) (lf 12953526425)) (node (lf 6510321697) (lf 6493947546356924235790) (lf 6510321697) (lf 6510321697)) (lf 70927023841345)) (node (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461608) (lf 90170288537626) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042155) (lf 136355548954736) (lf 4094042155) (lf 4094042155)) (node (lf 14698586323) (lf 16577822828) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 846773490995822634) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 86870746972188) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1135030259721961500) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 6493974566855176880140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 140753327095916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261234) (lf 9150593965840568942644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 122055320911886) (lf 15369789603) (lf 15369789603)) (lf 70926084087873)) (node (node (lf 2885984291) (lf 17046683676) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744829) (lf 1112473779751305228) (lf 141300197744829) (lf 141300197744829)) (node (lf 8389533805) (lf 120956614574106) (lf 8389533805) (lf 8389533805)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 10201686040) (lf 13355786375) (lf 13355786375)) (node (lf 7315169293) (lf 9150548914451132366872) (lf 7315169293) (lf 7315169293)) (node (lf 134154714497172) (lf 9530572814) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564533) (lf 1062970465587003434) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813060) (lf 810734803673841694) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 9150539910550412492830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520908) (lf 108861046734860) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304224522429)) (node (node (lf 52229017165839) (lf 1008923977362178134) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311925) (lf 8265096213702441074752) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 90169885884436) (lf 134706081079461) (lf 134706081079461)) (lf 141303956250817)) (node (node (lf 810740302977712260) (lf 123156577386536) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933595480224) (lf 135805256433676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574767) (lf 792721498568998944) (lf 69826572574767) (lf 69826572574767)) (lf 3408193))) (node (node (node (lf 122891) (lf 14228217940) (lf 122891) (lf 122891)) (node (lf 855780697969049742) (lf 1144006672784883740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167513) (lf 14765064284) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 8781641067768174051376) (lf 2040055) (lf 2040055))) (node (node (lf 2214797333) (lf 1116999921246863400) (lf 2214797333) (lf 2214797333)) (node (lf 2023575) (lf 8486457129393218813992) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 13288701964) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985919)) (node (node (lf 122606218076303) (lf 1117018065000661092) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 140747421515796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260685)) (node (node (lf 11745419399) (lf 131953475846196) (lf 11745419399) (lf 11745419399)) (node (lf 1486246157188972554) (lf 12013797408) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9372026984762097385646) (lf 8191201133424225517600) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 1112510066856788028) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 96768029491236) (lf 1007733) (lf 1007733))) (node (node (lf 927837191354310794) (lf 878297595049787416) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105564995961000) (lf 1135012667535654940) (lf 105564995961000) (lf 105564995961000)) (node (lf 8255152219) (lf 6051225687487578062860) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 15571058780) (lf 16980598971) (lf 16980598971))) (node (node (lf 981871590588432522) (lf 1116999922454822970) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622809) (lf 8855446057362144362542) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 6936696425724523053070) (lf 123710025212065) (lf 123710025212065)) (lf 70927023743073)) (node (node (lf 10625756950164884652056) (lf 11677319196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 9372081023002843512934) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 10335109146) (lf 1925227) (lf 1925227)) (lf 3211553))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 2885984269) (lf 139654620758136) (lf 2885984269) (lf 2885984269)) (node (lf 14698569875) (lf 135805257089116) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1062946276330831914) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371656237074) (lf 105562444922908) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 1135033558256893980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 8191075021639542636556) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 1153051262549229676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129505521685) (lf 1144021520621748288) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 8855392020763685584954) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 5903651739295679725588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969569)) (node (node (lf 1017911383462019235) (lf 116558836432926) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557171377) (lf 135799081615372) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507057823949) (lf 130852219371546) (lf 132507057823949) (lf 132507057823949)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 10604339230) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 963857187447488540) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976631495) (lf 10738532384) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8191201142220318539824) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 1080950781316562974) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 9150666011339979096094) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 1152998479011069964) (lf 69825498701911) (lf 69825498701911)) (lf 139104127525053)) (node (node (lf 88521357615255) (lf 1135024766928781398) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094074909) (lf 9298167925027583557696) (lf 4094074909) (lf 4094074909)) (node (lf 1099005867797004452) (lf 96766955749396) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171700928)) (node (node (lf 1026919682161262724) (lf 138549740404776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 12013649934) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567638062) (lf 127554086584352) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178821))) (node (node (node (lf 1171595) (lf 15033524320) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 837768490630152220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 712729) (lf 15973023854) (lf 712729) (lf 712729)) (node (lf 2039929) (lf 120958896275516) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 954870335063883822) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 9371900844932887904296) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 15570403340) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578824415)) (node (node (lf 7010483411371519295630) (lf 1135033563021803622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 9298239993616737894484) (lf 8523358271) (lf 8523358271)) (node (lf 132506789404901) (lf 9445723839029763080212) (lf 132506789404901) (lf 132506789404901)) (lf 3211535)) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 16577232932) (lf 1925325) (lf 1925325)) (node (lf 70926084202545) (lf 120957017227296) (lf 70926084202545) (lf 70926084202545)) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 131956428636256) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 16577790150) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 13288898596) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 1117009263874179100) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832853203) (lf 84671790792716) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 15571075166) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888236565) (lf 954870336271843392) (lf 18143888236565) (lf 18143888236565)) (node (lf 94902964506261946789871642) (lf 9372026949020989390894) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709958095008) (lf 6936768483318561112078) (lf 123709958095008) (lf 123709958095008)) (lf 70926889590881)) (node (node (lf 123705863954585) (lf 14227767324) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 9372081032898448162936) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040960235) (lf 8117360110635189665818) (lf 16040960235) (lf 16040960235)) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 7315218445) (lf 7822176175558769311768) (lf 7315218445) (lf 7315218445)) (node (lf 6241820693) (lf 140754066145408) (lf 6241820693) (lf 6241820693)) (node (lf 8389599349) (lf 1622058) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136283283) (lf 131950724382748) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1135043453861691420) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861148) (lf 9445453618654073847820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180253)) (node (node (lf 33537050976269) (lf 1026937276360065108) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124085) (lf 9150620990736868098106) (lf 4094124085) (lf 4094124085)) (node (lf 7852564517) (lf 8117261028144852451348) (lf 7852564517) (lf 7852564517)) (lf 141304358772929)) (node (node (lf 55528894308389) (lf 131951999451166) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728417) (lf 1112492471449255948) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135039063399416036) (lf 9445723842328297963546) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035))) (node (node (node (lf 92919001325701) (lf 11678081070) (lf 92919001325701) (lf 92919001325701)) (node (lf 91276186993368266130636814) (lf 837761893560287260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1108007568553951430) (lf 1114154) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 122057602613296) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 1144001176099864606) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 9297942731852075089960) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 8117360102938608271372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9335178535360133824700)) (node (node (lf 88521357582479) (lf 1117015862219309152) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 9372026958916594040896) (lf 139101174472891) (lf 139101174472891)) (node (lf 13208400242012121219110) (lf 1044938477575569428) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482761497348356702400)) (node (node (lf 6912548903) (lf 123156980039726) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 1112485875318915098) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058031) (lf 96767761055776) (lf 132507192058031) (lf 132507192058031)) (lf 3293509))) (node (node (node (lf 9463480452) (lf 15436636262) (lf 9463480452) (lf 9463480452)) (node (lf 4362477615) (lf 1135006070465789980) (lf 4362477615) (lf 4362477615)) (node (lf 6510256153) (lf 6493893502061884063756) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315284712) (lf 130854501072956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715631349897) (lf 1116999921649516590) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 9150593959243499175976) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 8191345237617185357836) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404841) (lf 6493974574551758274586) (lf 132506789404841) (lf 132506789404841)) (lf 3227925)) (node (node (lf 1333096279248805926) (lf 139650460008506) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1925327) (lf 135804584968234) (lf 1925327) (lf 1925327)) (node (lf 132507192107185) (lf 130852622024736) (lf 132507192107185) (lf 132507192107185)) (lf 3277151)))) (node (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 1900723) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 15570599972) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1026927927625547800) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 1144031961552699420) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8707556834106585333772) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558109) (lf 15839592556) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15944730714125) (lf 1035935129564659776) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528627387) (lf 9297996781644673400884) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589652128) (lf 1044931880103051278) (lf 140752589652128) (lf 140752589652128)) (lf 70926889394241)) (node (node (lf 123156108132504) (lf 15435874332) (lf 123156108132504) (lf 123156108132504)) (node (lf 96718788228421268288176160) (lf 2023560) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846282987) (lf 8117414153830718210074) (lf 16846282987) (lf 16846282987)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 4094042125) (lf 8265096191712208519192) (lf 4094042125) (lf 4094042125)) (node (lf 134705007206549) (lf 990868892963012620) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 15838576682) (lf 8389566565) (lf 8389566565))) (node (node (lf 954846693886673028) (lf 138547794247708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 8264898036627138740254) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218701) (lf 8117306059743079727116) (lf 139103322218701) (lf 139103322218701)) (lf 141304224719069)) (node (node (lf 85837127663781805736280084) (lf 1117009268907638868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 9372026955618059157562) (lf 8389107771) (lf 8389107771)) (node (lf 130307497681061) (lf 87970862596116) (lf 130307497681061) (lf 130307497681061)) (lf 141304224686305)) (node (node (lf 125906229436579) (lf 95668786282536) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 16577036300) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135039063399366860) (lf 90170691190816) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3506491))) (node (node (node (lf 756688309476966532) (lf 12483387450) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 1035920280117379100) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798001593970114710) (lf 1071953477465129008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 140749300564016) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 954870334661230632) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 9150449844055423057960) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 8781442889593360089100) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966)) (node (node (lf 122608365609119) (lf 1144037459110920203) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671898730676) (lf 8265105231896812109908) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 131407277777063) (lf 122055723565076) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 11342766215) (lf 138550143057966) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575395639430) (lf 1112510064575086618) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9372026984762366017742) (lf 8707655924293503942688) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244363))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 1026922976333217820) (lf 62126769446959) (lf 62126769446959)) (node (lf 991329) (lf 6493920523659648335884) (lf 991329) (lf 991329)) (node (lf 1153058410315186360) (lf 14765572188) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828746454143238280) (lf 1026927929504596020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 9372062974519473537064) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 8707863078881247084556) (lf 8657838175) (lf 8657838175)) (lf 2105473)) (node (node (lf 35736342749213) (lf 1144050657881211000) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 9150666047623862812768) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899561) (lf 8191075029336124031002) (lf 136904835899561) (lf 136904835899561)) (lf 3162395)) (node (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 1112492473865175088) (lf 1925339) (lf 1925339)) (node (lf 132507057856689) (lf 9445732852826087604256) (lf 132507057856689) (lf 132507057856689)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p27693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132421f867b1f0b21f438088849eff0de472f8309060e3dd468e887d108e1c0444284df10d711c44354f759eea213a1bcc3dd06f2218a683c07100da3dfc64981331b2d0de63a4874b0e6e1bfc7ba884f110a21e443e8d070cc20de434186370dc220f4420883f106a20c43dc8f851e46212c42f834106370a74083831a9f0b0cbc2d386a69f070a7418d4f7587ba05ec038806f02e213847ba886b10c60dfc3a4816f10fa034c23888469eeb05ec1ee887310c52326038806f05a60b3c0b7487380e201bc7ba43dd82f60f7472f870710e63d1c44248279c1a1bfc3d6872f1192234419a865f05ee18dc1cd87c91052209c3384e0d86d20dbc46487ad11ad0f7637f8e0d07ba05ec4278f471f06211c0c4884a9f072214341866100e205ec0378171099a01b4069816f06ce0e1442f86e1053a0cd44258841106a1ee418d8f7f8232047466b4f69907e20f2706c14110e70e3c65743dd803e0074005801307f23dfc7c1850d1cbe3da438e87070e3221e4442887d0cd20c3c578867b0b0215ec2ba864f10a6073443983dd10b606dc7064f839efe3e064278d1d80e201bc6838d9902863472683c07100de05140a38d069eff05ec038806f1e8e05c42868e5f0e0e22127bec17512493dee333830d0cf13de6249814902153dde16f83c88fa320bc3e84f7586fe0f24169816e9d671f147594f739d8e1d827b8c42508b53dbe3b587c30fb13db61c4826705c605ba799c06f1e653dae3e587cd107529160bd8071003e0074005801307f201bc7b5817109ce0e340b78a4510de06344234f6b909e061c4374f69909e060c42347b7907e1eda7b3c187111523360c1818d11993d461c48266995f212c7a8884e98eb01c4037806d195e32340a48c748aef15dc7b04f6584ee215a7b1c86310fa1c344424f6183c215aa7afc7c707313d6e1be8f5a9ebb14ec3194f1d8cce0c3478e4f5b83ba0a241334f598cce15fc33c4f578cce3c7278cc667061a19242c0867892e30e2c2f149219e32254c4b8872512413c6678c8f570e4224627abc7230e4a254a796c6511e593cd61828381051a0f0a2e9cf350ba53cfe05d84c29e6b3cd479f4f55827a355a7a2c13b19311eb61c38f448ebb1d743d642af85360aba7a9c6690d121bd27a8c17f10c53d3e05388c69e9b0a7c1ac82fd0caa0b127a5c8810e32218a7a4cf3103ed1e6640d87989e8f01c403784e302e13d160388f4385421a541964f41994a332c08e8c909e7f24b439289609e7b1f2479dc829104d3ce632886d29e6f06144654f358e161c3448c4f338bb609aa791c07105423c8a798c799103620aa797c29f05fa0b12796c5ad0da13cae3d2882482eb05d44ad8719123105d638b8725125105c60b882df02e93ca60918c8c9b9b063c3c7c763105e1e3a698cd31024e35526bfcd7f062a3732793c6550da53c966da8cf9023237ea791c37b06493c7e333864b1e3e0b4433c4f218cce193c18186789e3f14942b547a5906a1e923d7c6950df11d7e3af87af0595201e41f88069e3b192433c481990362062697c1331a5d18ae31582e89e3719641634f19924a1c9c4ab4c5f81c60ba23bec127023235023adc75b0ef9315615086690d2a18ca161c29f05850b1e14f82c6988b01bc6228c5504aa317a709c06d1c263c5e78a8e2f048e330a78ac22f046233724bec97912fa1c1c4924f138492389a788c37104421a1418cc29d0631384e0368cbb9c2632ec702c2371c093c3e38f897884db1a2437b426b84d60b741364f0d9e1202b2785c1a903d93c263ea877990261de2783c425088d3c1624d810e8db3054c0a7811305420c9c30f82e885830a7c16046d58db2185c36a4ae585421a3c1954ae18cda035c2128458948f199c3258a4695bf0a8419245538cce3c122a6c66715c90f2e33581e50a5615a2081c54d0c32154a07dc10305a603ea1e3c3cb059e0f1a56ecae115ba1c2c56f4f05861a193433e4f0396a22e0c3918b8696a72d4c5c8870717253c0639b83810df13bfe185821e9df301b477c43bb87760eac174407b80da102c01e807a8fa720843e94efd85ba0f0a77dc4091df300ec03c4ef7861219fa77ac3cd07b92bde333830d0cfd174e4be89570e262492225c66d0ba6101421584e50d26116416f86f88887110c30d844a95e7185c31484408f43206c3d04a47861a19f2522c0d301a213b42008026948729145218a4708c2292a578c30f0cfd2b96187867c95c72b8c5798af708c22baa571cae315e211945724ae388d211d45714a45947a29142328a3e947b11a423a8a3c9de701bc0464ef18c9619da777c0df09ce0e3422c86290df13bb6037808b011a017402d80df07120c2c7604eeb85fa0f12774c7670f3b204c3f747598eb21e72773c59708093b9607880bc9dc712743194ee18d9218ca3cdc82f0f353b7e12980829d8b3b143cd4edd8942101276dc6490cf5020e03380829db3005c0078ed7842e017276ac30b04393b4e18383c89da30df41384ecf84120172766c21100b93b2e3b0876d905a1db2764c0ef05d13b1e416877e9d8b20bc3b74ec386d20a74110833306313b0633581e105d10ca61c386950651070e0de81c3004d3afe33485dd1d7b07a42b64ebb83c215a275cc5210a713ade175829b03720d0c1564eb581ae1162101c21504060ba2759c2eb06620e6a758c5210aad) (q (ReplayFast.packedGroup 6 0xba477a83df03b60fe420b8027085a11623a2c2190df303d402f467b80ca00ac09580748cdf017402d830b01f913ce0ab815b05d113be27983f509dd0e861fb83ff09d90e7e06d8458864b19a41c387ae85cf19a437c417d8d06198438185c70dbd03ce0c0817d08020fc4036800b00360c94484888b05ce0ad41af80bd0f5a03cc18789331192215c2638e5f121a213a173c325065e06040be806f05ce19ec37f83a10f4e232c46a8e0d11a20e7c3e2883f107a19bc3a28827119e235c33086830dbe17042e388728cdf0604173817d121210041f8806d0cdd1e9e33d82e7121206040be840107e201b4486866f898e068c49943a18cf60b9c48481810cde1f2c1d088cb020e24343d389068f9719ec173890903022354083890d12221e9e3d68750874319ec37f8325065e05f417b83a10f961f3441d87c910521e9c33782e71116029448481810c6e0abc44d87ad0ea2243446388d705721a0c35385a31c2524360be806d00de24346868933029214346ed490d80de1444289890d024e346c0a48e60921b01b40378c770292336244dc32503020d8233dc2e71212060472f867b195e041c42b87ad120e244438c890c90af25f442b89290e0224b233dc88b064a002c00d86670cf60af432680c485cf0c940c082e7070a0d8242bc70d0e322602173c85700da05f448482e71266222c192818117620ae420183f1113616ec709489b83020c94445806d02fa2424173893310ae2ec415e889b1cbe062c668489b83020c94445806d02fa2424173893310ae2ec4038806f02f203ac17182670572384c2fe85f5043a002c009805f11353116716822f1c212ec6038800b003601bc1af80bd070a03ac0bc485780da05f448482e71266222c192818100e2057c42b861d0c2e0af4196835e90af01b40be890905ce24cc445818110ae199c33d8511034a03c4440886f095e317242bc06d02fa2424173893303022ec442b8cd11cbd215e0368cc300de31dc0c085110eae1d4479986e910ae337a5d8c06d02fa2424499818100de049c68d8e2d1762397c28887570ea23ccc3748e6710af095442b41759efa05d47878956976306046684933994e049c6ec42e7911606040be840107e2131c264843f05ce143c28684e317ca2ec2173c3f108021324445843f098e0604038806f02e2144c72f82e702f20b841c6893285cf397c0c082e70cf63342445c909030205f420083f100da01bc6228ca7176631dc63f812319ae131c264850f0a26336472f814919a201c4037864d0cf60b4c167830302f20c3c4454cd19e9621f2657c8cb11aa1c644684c459212047c6a74bff8a1e131a5d8ce5f126719ec7b147e58fca0f9a484c0711b290c960388d9502fa01b41928ca7024a374a192c3f1080201b449984c9098e24240c0800b003601bc28785131cbe0c9468b8bff1c9e35340a4843f1e96213c43e81970cf60c0c05e4325830201c4036806f024a2ec463b8cc319b20c540a48c45069a23541928910988b01c44658907064b0e141924933926604a40938cd09267335c0928e4c86f30e041e1418b8cce19ea0c0c18100e20de472f8881126606640c5884b109e0ec41d28c4510be0a843d6832d110a187c30b87010cf621f2622c071020e3652522c0bd088924ce44083791cbe10041f8886f0e0a1c6c44288790f5a3ccc42f8857098e212c2578925844238b2484c11f02423342445cf4f1115226e622885690e709ac462467f8cce19fa1eec353067e22aa1bcc181076e3c8c440885f031621bc440840107e2131c42584af068239320c5cf2310be01c40cc884b109e0d040838d928303100c1fc806f03160f741bc874b030209ac1be884784ce07a42ef418182fa01bc6868dc708060fe42f2818086f305f40388d771cbe21cc42383c906f60de4427484783160f741848f8511010f763d68f4707ba213a0c5c17d00de34340388d77031605246ed886b0f5a0f760be80711aee0de642f81071095062e0be806f1a1a371c038884f02e221cc7b6886b0dd2060642b82551bc105f60be818b02f60f740c08379031605ec396886b1ee90f761ee837986f222040be818b02f61d0c0c0c873109d05f60c5837902f6002c00d8d1d109606040be8d07110221bc423850d097a0c1c1e383c906b20b7c06280fc90d710041fc84f11e6e13aa0c5c379110229140bd8caf119221ac7c3807100de10040b883f909d6037c0b7838506ce13347c4889b031611fc492418b831611fc45d489b923224244ab89610d0e197c24284790dc2226c499883d01fa02ec41f8eb311f93e26522817b195e23244358f871cbe0fe47b684030e72179443c888510ae171c72e4f878dfe3b6c2e9486b86f222047c38caf00e205ec037817109c223245228f891cbe1cec43e886b108d3e2637f8f631db7199c76d4f87948a32bc0bd807100de034c0b7837911020b840b88f871cbe1434683884a9f0f1bfc7b38f629edb01c40378f6c948b05ec5228f47195d3d9e1878eda9e6f01c4037837f119b037c0b7489391262464466889a91273cdc7b388929e6f063479b4f818b023dea522ca4510c53dfe1c0873507913dd60bd807100de05c47c0437986f21a741eec40107e2212c2638d0686f30de41ee886286f33dd41bc884b02fa211a1bcc40106f205ec7bf83c907020b8416f8e5f0d3a0fc407e884b1a0e) (ReplayFast.packedGroup 6 0xa6412e8ec9195d3f6624584b49d9303dc7644fd788aa038a7ddc48b1f751f663ec8fd58ed601d2719c2291c653f4e32986d29fa308bc7194dd39ba63f227e7c03d00ed3f3637484ea9f9700ec03b4fc9812a048c0854fc781b203740134fc58d821dc40404fc382a6044c19387fd0c52185c7e0c4470991374e6e98f9c9f7f15741ec4fbd806a01e27ddc4f909693b7620e8edc9f73011c0134fb787d201e27dacf7500b13ece135898e9f631d146708faf98c23eb601a80769f571f347394559835615627d4c21701e201827d3c62908b53e9610b82969f471ee43e34fa180823e3a7cfc1a9004d21163e088449f3b10ec1ea4f9b8dd21d4a7c2c43709693d660788f589ef320542e64f67808e01727b0c4910f653d6610480609e6b00e410480589e3f02640874f1987523e1278ac0f11a193bb61318ef29d6315742f14cdf89261eca657cf8500b128f620c83da8ab314f42ac852e925f098c210808e9213106c026809083db157c0f6483f8d2a0e1c193481b8292206c0028080906b008405e48339c66164e2c987b2905f01343e6482d8402084c174482988360134045482784aa38ca410c24d1c651b6603886d88bb30104776444b8bb2112a40fc241125d207620e8cde903701a47bc4803844a3c523bec11f0ef920062418a3c8dc3198c75845578cc6155a111c06b04450c5e14e83168ce3197c33846618cc21b8236fc6610dbd04260348108821701a4085408580ce0212156c29b05590ac614d82b08103019c040407580ca01d23fec2a1195d1f3620c88268f87107448447c18f9a1f023c4c7cd0f11184e41486128f6320a43d847858f861e123bdc7c30ef51dce3e187728fbb20bc3ee47878ffa1e1a3ffc81b10051fe641a881c8fe720d441947e7906a20023dcc8350f711e7e41f879e8f1720fc3c545238ff2148a3f1c8210fcd1ece41687b28fc320b43f94613903e184a291c7ff0a450f9e3f083e68fbf1f7c1f347dd8fba0f9a3edc7e307cd1ece3ed83e685971ecc16547b18f620b2a782c07100de05c2780c07907da043a77bc6671ecd05f61bb817c9de319ac7b045778cd615da1cfc42d073d09b6334826c861b0c347ac45718ae23c7a39ac7351e693bbe3348f009d7b01c47824ebb8cd23bba578c66715e13ade3338ef09d6b199c77b411180e20442086c0710219044e0388112822b01c408a43e1879a0f821ecc3cd07b102260378088812301bc04846f58cd21bd2196c2a106590cae150832a8dfb19a437e46f78cd21bda087c071021d10c61e7843080ef01b403b467d8cce19f233cc6670cf119de33386768df719a437d40a3854a028a162c29f058915ae335856a948f19ac75e456d8cd615b22b3c66b0acd231e3238eb6902719ac75d45698cd615a21efc3cd07bd0f6e1e683da8a5f0f4429741af854606ba045c06f011501e60368078902319b475a44578cda115a22fc66d08bd1166336845888bb19b422e408d88420232312c625118d1ce639c8f188fef15fc52345cf8b9e136c40888130fed3e662b281ec9f2f011c7cac0391d9d1d163a28e749f2710642024f6389323d8a7c8c0471f1f03c47c6c03700b5235e03788d69f170fa41fa84c29f13096c17448158ff220527c3c6dd0b9d1ebe20f84950a1e1eba7c2c3b91eeb010c7ba4f7d8752098414b4f75808a0ba27b8c06d081201e27b6c01500b131de036840918ed1d1611b8e3280c7085c030c0610012018a132c0370e89074610782e88393074400781c8811b01bc0258265011905860b082e89ec7125c319421984320ba2709cf630262384a7b1ccab024a35ea3dac2cb0f9a1ed23c0c82f0f013d3e2c6858b0a4a15b2339c6730ead3d2e01c821103a13d1e7a38ca9192a04746714f479e8e04640998d9e9e8f37940938d78925f090c4974763905e1d8a6d9c3cf0809331612182291c6924be1158cc4919f01c4467432985420ca248dc91b125e1c2c49347ef8fde204c3ea4c9b9b6633dc0948c9a9b67049409e8db291af054446b4f378d260b9a57ccafd15f21c2c5804efb80da3bea646cc8d0262046c09a8c98991b3cdc09e812919193cde65681251af93cce50089f90e1627f2466c38911991dfe3bf80ad105a1dd2405c82910153c3e21286329d670c1c02c46f9841a1be240ec81d0c25393e00b81ca9c9b005c0e3478d8ffa1e32709c11b192d383628384b49bc3034c3374ddb85be0f026ecc0e701591dde41087769ba71dfc41687ce9b8f0774134432785420c9a6c9c40900fb01b403e4d77892a131a6a6c30f05d13476020803500b91e4e3e187929a3719b47b8408f80de023a68bc39103212ffe24a8bfe9a1b00dc02f4d078046101266fc6f309e1330e37485e4995f1a3c1934c7f87a218ca63bc03500f12ec618383c092fb13ec25b493381ea0ba23b5c7c30ed524b607880be92530104779479190261e423f5c82f0fd5116e336845a921b12542784909892a1ba428684f091a301b4468490780e2235e04c8f0491ab01bc468c0410115233e04c84a1021d232e336866909e92326336866909d5231e16c862f0ad11e0e106805e8d83204c3c146b58d6a1b04319489b808e3bd2445c2670bd10ef61d683bd05d121ce1f583f1107b0a941518026904f157477a47cb8dd21d323d7c15d09d91eb63d68e9509f23a723d6c4ff0a0a3a323d3c3cd1d82))) (q (q (ReplayFast.packedGroup 6 0x40b63338584a01716fc2dc868b20153f6e10582989f5f107c0ae808a9cdf3eec245902c9cdb05740d14de38d86144c26383ff0b6936761df82989aa71b0c2604c61883e13b2606c4910fb924be0ae892e981705747ed410b879a149c292802707be3bd420b839e810331847368047079a020401a810b00da3ebc6f18c0b181a41841f483ed08120f6c77a8e6f025e04746a98d9d1e3e026406f8027022614ac0f28385035e1be417450678a1a131a818c56105d13de620b8ef49ceb0c0407e4e71894205da70ac5970bc9233e0b388ce8cdf3de43ed410b82160204337803b181639b482d8c609067400426c47eb8f66419a0b5c16b0115042e0408faf1bc620cc2048e6f02161dbc3f58e151ce2122c7064e1582161dbc3e88c61010220cc2058e75081239bc1f683eb0cde00ec0368c0b181a40c46ce80991e3e044c1c2816320d203d47ba82e9086a009c83181a91c2941a6040803b00da302c60680bf017a10cc8318e15056e3dd47cf82e8a0c700cc29a83d4a063042c3b787eb010220cc2048e6f1f5e378c690c4911c19042e0408833081239bc337810b1b3a0fb404c8113086a3c7c1c28409132e2bcc193410b906631843378d2120c60fa40858e6d008e40c477a410b810220cc2048e6f092219bc69090631f5e378c002810b1d8e419e3f48e0ca0cb1e7470650639f5e378c0a18d9d1f5e378c0a081471e3e1284738483381023be4337c0811816318401a866f20b639b2337cd53010241842048e6f0876102c73a8d2100ce31847d78de30cde39c42098fd9091620cc3f4466f81020fa401a8faf1cda011c337506198c23ef4040466f87b61154337505f84d629aa82ec2530109408e0899023021d416e20d80471dea17641ed4edf882a3b7a82cc2f10ce1415e1718268a0ab025441050538d2a0e1e1c386f6a0a30e14089504f8fe61a9a826c141031d40b63ce83e69fa33f6481687738ee61fc26f0cde100b5392e3b880849c1b10d47064ce183ca14ac0d7408199c23f440404e3381ca017a10cc205043102060408d2118c238547678e4b1c663382825c02f00e94126815900ca08f10443d95045872e39e281cc02b207219ea7c4c08b1f123bca821c301058941063bd87f0923b0f4c48e50398eca1ddc81c503f887a403281dc16b02da0ba27c4c3891f113f6627e8fd8a05302640895005880a044c34b83269feb026c7e2c44f086139ce0df802690430514249810a82cb1084045416182ca0582040cce1005e31846708faf1bc6020473781331816303403a87670f3a141c7368047086a3eec25a8e710912124420b8e731b3a0f6c77a882108aa15847e282e902d23c7a7e2c03701ea016a410cce1010239bc7d78de3026601d43b3879d0f221d943bb85071aa610dc07384b5031e12240a088209f5712440a18fc5021539de07a8f74904333847d78de31cde04cc4108d529bb3005c0e648278ebe1e540fb4821821e024c3a2c4371bb102067368c61008e33847d78de3010204ac6a981191b3a126c04c8ebd02260e1473683cd00e2318401b8c0b181a009c81d9004881f114c21840818e8a101c73683cd1f5e378c670802f00ea1d843b287670eda3b1c3e98791207e354c4138081000a103c4109028881f0f54239847b031d020620383cd1fea020420a840f1cee004c7d5503f805e3ebc6f180750eca1f4c3bb87610eda101c1e6843920720f5400280951fea36740388821081e020a810c3cd204120862988820a07b40b40c787718f221dc23a2c74519c140ee81b81a901ea40d281cc4391bb140de01c805aa06b03b4174503380a20ba2818c0811ce610542ae8e76a05b104c816502f812a02b2816c147010140ae20386c9087e1322814c08507c61054209810b1cee39c46ce8edd8b2e01c476e48279f5e378c0a08143120e3672207c40f082a10142cb8e76904320844138e4b1fc639da813c4c90226408e1c287fc9f630c040804faf9f5e3ec2810c5971f254076205807c9f63318480e80f11aa610e46708fb11cde110c09c89969edf3dbc7ce4fb198c239cc7d882170422392c8108e149f6339b4630901d01e2354c7d88e7308720394670802f181630348118d9d012a047c0568075204b1de43b35023808e101c24d90231d7a065c0a9815509863b24570856107bd408e006805ca03b33846308e7300c6392c80e821104763852810c23b19c1407e3618edaa03b01846304ffd8c9e3ff280dc4130292021280cc071013202f480bc1bb004d405605e865b017d404e0ae841f11a94046210808d09e62352807c513098d3bb62108eeca01b166c805c5990c65402605e80bf0cb60b0a803c1c70396151c16250059fa23852770c407080a131c2cd8ee0a0073d8c319859b080940063ee87f49d63165c20c85f31d613fd624a849b1ce236742098ff49fff06ac2ad852e9ffb0c0c0c540c78042072a060c0c7001a03027fdc15101213fe62518632901320243f385389b671b2435b8f631b6618ca7fbc3830ff93f8e2cb8fe29feb05240404ff3887602b27f8c82d00b13fbe35e86329fdb1b0c2da4feb9d92018237ec3870d2a1bf27aec5411eb93fa61f483f70b713f9e045804905d13f9621284589fc717dc2dc4fe18bfe153a360c6c107cd3f7e29885b89fbb165c2f985b89d9f00e40208ece9fb7107c2784caf807217dc10482931efa) (ReplayFast.packedGroup 6 0xe7a186c64b061946661fb85ba946328bc50087191461449e2039126a32f0ecc14c4ecd80723b328cac2170bfe00e42a181cb0b6e1b0c00b918f00bd464e1c280d302ed464624d84c6a31f3bdc2c6518d8d9e2ffa8c5c37d04dd4626367917ea30f050408a45a18d2e16828c2c1330903120485551838ec21f8426d510d81ae114c886497192e2177a8a6c0392299460628784c2a20b00fc8824f6f805e3dbc84c517f893613228bec31d02a604328bdc15522f3128408751778872418a494c30f0315234688482e881bb010401a807912520fa406e88d0a2eb105c2025173821e0fd4045466f882219ba8b8c0b3004d12ee25d8404a2df036c1f044b7891612da63fc3cf18fd409e04c849b204e3c7a82ac11720a940be08b902ea2db193433b516b89c60b9a830c4a120c1455e0208eeca07b051c81e45e786ea1a1c18c88450dbd17862f383f70bc13cae8ab8f2b20b145a604c810c9f3f0f340288f9e9e8f035c07e4de78df60c941c083609aff01c46bf4d799af205246f346a98d0a1aa2646cc8d1e8d410e32d80bb2085459e0ec85c50dc145961a591638b521a9a435c40107f221ac0ca84f0a2c318e48afc2f90ce145761c48270908f100c1fc806f108e09aa31ec2f30c7a1c8c836515b8c6e19c27b5c1d503e10abe32182ae873b0bdc31b83350d0a0e747b586a6a2b3160457b51578c7a0ab28aac6550585342e39e83091db53416038806f1a16343c18a8d049ba308bc6e85153846232ca6dec2371b794546123914f846e381a8a6c2090395452e3428f82a2930e2c37d51478d0619828a2c3830bc9450e00e800b1ffa2bdc0e64ff182b2057c7f848c5829223128a0c6a9227f1fcc412513d899214c421983d4a2771b1c263513985c609c289bc6870cc144d62fb907ca2670bfc32c81c1058d44be327912e912705ec7828892a2630c0c162512f860619f2896c3030c9e0b0a895c40307e216ea894c6010d8a16ea893c6cf0b751f7e3e987dea24b0f341e790ce90df21c443780269e031ca476d437986121cc41bc4de182a23c0403c801507d2022a06ec38900b6017406e8de101ea077417451238c9a1532890c1e904dd447e376815f09e1447618582e8a23700e4159820d038d1b363668632a23312742755117809a009a88ac3fd0bd10b0618082c0a183013420d90c08df300e437c511380723d9a888c3fd004d443e1c282e8a21b405422080be9c9f0024727510b802e0f2c77a5109813a053c087510785fe0b02882c2b9038d440e1db8364a20307f40d481c68187025c07680c2a1ff082414c45cb8b2a172a87ec5470a7e18ca2e7c08b1de6050412585cea1f70edc1d9860aa0e30fb483850f9860202ec07f4d0780e212941908d06a1ef165c20390791e6e101287ac54308163f72879c1cb039206ac15d86328b57101c1ff85ab0991436e1cb90daa1e3150c2db50ef826643b625b8fd59faa1fc2875c4a1089e028421850e982ba20a27b9cf7300e9439e36285b6a1cb0ebc871c2070531354e24a850d1aa540ce0279032a1c3206c3b050df82ce04522e5c6dd0b952d2606984ec968f2d1c23c847316992d1e5a3847f16914376010800f0185436e2858192a1b341cc15850d7864e044a7c9c3cd1f25435608c904aa1a7013420d83da9f7f10647df4a8b950e0f4c54550d1860e0f12867c0d708b5433620b851ca1971f9c4124d079a0e044a864c9a3132e11944cc4dd9801237627bcc99707a6267250aca0507a628523d8c4e3071a1bea32fc45b1ef2116217dc65f05f6032c3d850c788b2200258ec1a907f6100401c8045004d0d261a4834f067a2c72862c55d0bc6099c026845907c138be119823f1e2638ba339c6bf0ce53c4e11b8f12a16f02ec85b50c381aa034401350c18bae3bd285fc6c70989206e763876d0826206a85ec5f520f942ee29d8f62a173036c01350b78cb60b1a85ac683210a1aa4859c7f31081416631e9058a1631d7441d48179e76205a5bcc7b710612d9633586690bbd2d8e0278ef496bf00fc05e4a4382420202400ca4310022d7c235846716c92d7e5b1847716f1200623e880108e22d7a832c437216112068328766815b120405650b182724264857cee90969132e02383da898b13141f684caa15b0e2413440dd81ba034c02d50ab805e41aa76ac05b00ba077476a50a9806a425a853c3b305294296250815509d9428e7ba805c9f9312447e450a1886e3eea84fc7850fe14026078803707520ecc1dc90091eea025c7f8509d88163be27e1cfc3021d426e07a82b501794266015813900e93ede093904a925300d47db8928a12f102c03c45bf838e072c2bd8f208b6f16dc1f785be9ddf1a2426f8eeea12b1284088509389be3bbc314881083c7009c41e81e305d11a2e345868d080942461bb86dea11f002400b81cea11b011c3e6508b8d0e3e0a844c64109621aa2843c04d08363bca842c6830dbd420e30b861b09be116416f82e6a103175437d507f8c2a188c223507d8b2e16ea83dc68905cd25f6245897ca0f3125420e8404a0ef10c48065075807a01e21d0c3f7074213ac1c686f6a0e71e643d45051a0a23c7a3cbc1f10f2e14e2630c49518c141c61ff85b88f2f1f9c3cb506f87fe130a836c6711e7a0e6a7e6c50d1f9941ae0998074a0d3126c0894fcd883a3f32259c3e70f3a12ca830c1551e3d)) (q (ReplayFast.packedGroup 6 0x162a936c3b5053149ae14f82a3038d49a613082e8a4cf13841ed526380920dfc9315265822602843195263a05a0734702c29f1c09498630192608abf012c2af5261876a0a42799c6db1e661c343898a18a4bf04f40928da6a4bb082c3018298a4b708dc71e4f5f8f4a3d7a3bcc7d50ef202c292cc237048e38f47038c571c6e495e1059112a4ab011c1ef4f35a06611541f04f199e323cd2929c1371cf53d567aa8d6aa4a3011c02c400f8042003c062524f826e04f46b7524d8072082402e924b808e3a0a924c039041201740238d22a47b199c3348754a477180c20c855d247a2d8c91d8202a48f08dc62b523d8c0648f2922cff90229490e84d845505d1490607881a4a47f10d471c523d883215743e6858b16c6014433a82e92477098437585e0a47316342c585250aa148de0f381e2a3e704640a291f2a3ef0ae48fb40dda46e396c91b91d101b919be121866ea46f03741218e0b01b948d608c818e9bdb37cc8468dec896f13f425b523380823b32808c041243e40426f5c125023237aa8e8c2371c5545ce1bd83570ff93dce24d91d0904304647b98820a15b0f440d58026904304644104e0b845238fa702c2fd05d123561238e048cdf08ec1148e0a81bb037446a8de122e642b46368c6318de013420d90e91dea421c2c88555049631a4626866f0bda316a8b9d0ad18c601343e68c6aa15b3eb446a4dd38922374a337c069092619ba82dc04d08363bd484381e92159337e11e8e1691ab0374678917319e6337c64b8151187a339c20d88d499bf16445dd8c3d19ce01048098f8f0836416c6768c8322ee337c3e75173987a339c67780410f9937868b98de099bf104466f523181361102917c5db0bba161284fd22b213e3f228b9c009001a05448b9522d9c4a0894723522b892210ec09184b4a453116c27a4feb8cda19a4277480f84323faa3eec7dd101d164e0358592a44f1ffc29c426d8e5a09b2912c1511d79488e82182c50caa1312910c39f07c1487e01c80f70f0548761be83c2a4370df41345219872637e290bc02116bd40be21c902ea42b089471f469787021bea195c6970655484e2b283e0a08f01ac8235067892a419a404c6ef0d35155e29088090aad480e07a9202a4231e74690505785be415a907c09d004d3cc67988670a41b0a7c15181cca41700dc0768097017d482610681fd05d1481e21f8632a40b034c1745203856e2d7a900c26520623bd28ffc38304d147e601c820d23f147f601081c681bb03748fe8b9ea3b3106c8ec51fd81ba19ac336804107be305241ec49123f9037606e8bbb173a01bc02080350bb320f41e68c1281bb176406e8c62a3fb047425a51fb81a6027475e40dd8bb203728f9c3970a06064206ec0dd19cd07460ff81d08abf157c78545d9a3e617628fcc2b7038d13660a2849309b11b0603484930d8241527ecc12f1fb147de04c8b5e9fb310ec7ec51f589360442419c48b09fa20ca8f9c41b009a3bd42b0882f2159337e0348cdea35f12848d751f1857203f2856c829215a421a2ecc5d908363a0a2ecce83009a0f6c77a8cef0bb231aa82dc04d1dea0f6c82d85d9007232f28f7c49b205135f61ca81909a5f01bc020803910791df63be8d2f025604e46be4d2f8efa34bc69b4e73838a39ca8f6c1c91e9a0a62063c00d018d47ae14f82a3039d47a610382b70391479e6e08113014240328f2c131027a37ba8f1c233048a381a0b5c04902d5478615c91df87660d928eec3ed07fe16ea7c4c04b1f11476e026882902ae3e228ecc66b0cda01341f051d182a204426f2c5ff0a86082c81681c9053e47422d5c4070b6e16ac2de4d3d9bca04f409c8d3c9bcb379409b8d40a3af109422051d584be056c04451d3a10e097c12d90e9083601341098ef507b6018433588110c623b228e8cfe923a2096c12f84f3042b0ee410a8298a3a33bcc04782930092056c1014dfb8d9e16da6a1cdfb0272350a312c66b07c1084e843825f1052106c8ab8041042e084c77a83db0c4a037c76051cf879a0104037883d20b5400e2039002a39b04cc7ec519987d246626e1cdc3045e373a8e5ce1f045e38f2823c48b0b2a411a8e4c5ff21e1471e10391b0a38b12442458da89daf010401b8ed6a3870a7c15083629b830a94150811281b303640698b5e9ae737040938d72a383026401f82b901893fe62528ff8a37f08fc04051bd87da46ee1ff85bca373101c36784c8a36f107c0ae808ea36b004401281c6a367107c04851b1856607228d7c099022946b61f483f70b7946ae32c82c29fcf46941f044f389e63f9a8d4c04d08363bd28d3c51d098d469633680df05d1468e30b86270a9d4686362907aa05b19ac816518d880e46327c3c4111f0d467e1d78298a33b1b74515516581a603f28adc5310d3a16da8a1c2b90391443606d910c821718840854fab823a3eaa2ecc0350bb1374e0188dd2a03300fc80c4f6180d23d826f3cf531bcd3cae31f91648c7b0a1c31e439d8e320e722e5c4110b95378e2038de285e30bc4795511f9d6e450a84dc511223d3f6e38a915a9c5f0cbc7174f1384863c4a7ebc03721353e762ff8fda809f013c7eb45a180623e72296c52d0b41030e01b80c2a20300e4880513786ea44da8cdc513217d422e1ba908a8813102483a50b78e763bda68dc301216d167606b8d1a8ab316742ac439f8cda) (ReplayFast.packedGroup 6 0x39460239200800310547b0876120d600040018faa9c6b3c4c71a82291ca14c660238ecca62f01ec96950038a76400a973c1ab0ac64b9a98ac97104cd4c4e2ef89711e6d417620a905c9fcb0f645b18fe489c313847f2531181e20672987cffd01794c362ed838b0ded4bd6006801500b94afe93e92f524112d5621c92be96a728c49878b53261a2d52987c7090e221c0c5ac530d8e461c349864b558e121c045aa530d8e322e52985c70516994736380870b169d116616d863108b11f6601787d907a91fee84c81390ff53f468e681331fa21fc4000876b20d549c62529270a01f1b0c8075309a3ba131a3a2c12f000a1d128bac4a100e20f348ba4ec59d8a088a983c76d1dbd4b7e017806509221ecc3b092dea60b059c2784f9b8a223e6a85ec6c52179354e2038d52a36701048d9530383ca14ac2b553018e8e15ec33c52ff8612192c3a4818aa5fb066c1838f46a5f70ab483981f4a5f315ec75b52f7a332179286bc4430132480c038927d25ea2bcc01c8f7521ae02ec07682e9241206a40e680270cae31fa86bc44301322bcc80a91f70882109c86b527d8c2a49f297ac6310c3a11025ecc12717b14bce55a8ab10e162a8a1a4c34925a14bc697892f3169a1c445c34e27848a08bc71352f38e1e1c9c5ad52f18e461c843848b50a5df00fc15c81ce81ab034c06a808a992b338c640812319294bb63d68a111432119450252eb8e0227fa974cf3314394b9e2cc852ea5430b8c95052e59de60e240454d43a5ca350c65852e5a5ca33e40958d6aa5cb04bc0998c8686331a1c18c52e38072072c17f92091eea483a970c4070d8642f28edc41b23b54b7e093807481b710b406d80a2a5bb19340c549c39396270c13f89bea5b70fbc1f692d987020dec34d4ee5806e3b9296bc20b0a86072288bc06f05460a941e69116a0f3165c2039078a5a7022406e428f85420a7c969427184e20a3a5d6c22b17592fe65e4822917f12fc602b8055004d2ed65da8229047e2fc25dac2d905ae0b3416d8bad044e2ed27a5c4070d9e125426449e98a863d2a4f1c9e313d20cec4ff52d580da00d45474e7185ae0b6c15082a5021a39c46e052d38d8a0d72941c2092505470e36791c2a423101c8104fb9a4221d9a547c2a3054a0f347dc4a79951e0cec53c49e593da279419889f8a5a3264c4c8833113294b3e24d8dc0a017101c80586c90b6d4b3636791c8a007150480152cb8416150c8e481c90b1a1b2489843bb8c061154227855b0ac20eea964c08918c54b1e3b090aaa4e3026419081129f93121c38c81928ce71d5c3a986750dda0ba21ddc3bb0a1a19cc31986e524e11dfe3bf8fc8a58b3f9426445298a5215a2961c6590c653a7674a84fd1d3942ee2a090baa5830fd42644835906a4412942c20b2509407e2ff91c90a8616348f4901ea4470c0491152af82ce02428abc407255d3d3e0a290550926455a76bc4a102ce043a003c007044507c617c81f0896f411c3f484b69d9f403493f47858f0a41523fdced70ecd1e1626c87850ff534767b087e88427035c22e40898112084c7678d1d042e387a109cecf1e9e32f2044c089006a010402e821704263a0a76bc79d214105ae20f816a811302247a78baf99e22e9e1188cc8811342a47a78089042e33ba5d2cba7174a0ba2044d0a91e9e02246774bad975e2eb417440899dae17fc960825b0112018a960c5ff00823b5c8ea90a91e9e018c9378bbb1d914a0e01c926a9daf3b5c8548f4f19dd455e3c087f509b53b5e76b90a91e9e33bc20d9157042e17fc93d82930a76291c2ff82172506162a95fc4351909018616080609cfb339408d8cb09ae7047c6cf4d59826635ca69bcd59027239f2044c0410112065414b4d319a62049409e8d36a57b1b7450e52bba35645542db52b99c7608bc70e52b38c0249b2958c38506594abe3679190a5070a6468591989daf085c02080611dae4acc04551d389c211627a7cecf2396474c02091571dae085c03092b1250617fc93792af0532096c1d783b501fa034c04588291e9d1b36196835e8d771aec36652839d9e454494152b78a123a3295ac1331ab918ae30f862aa567034c2ff80fd060e0a62957c041255d4ac676791e2a55f022414b80d3255b0c1c07e51d3a4b201048ab92ad255e085c03191d30bfe49bc14c8293077e065412d808b1e9f3d3c77b9198a55f3b3c8e552ada3a63a12955c43d013602fa954c407098537ae32b84410c5a153a6d1c147072a142c0c84d839bd6368c0988d82a54f07ec06352a59ce2044a951c439086a35b2950c2d101fd07ee10381fb05d137ee1d986cf06ca37ec8999196a53f0b8c16880fca3c7478c040529d83c6079c17451ed8a8647b48e4529b85224a6616892989cfb04dc73e4d599ab204f46b65299859e09c236cc6d9021d4a5e01b920b018a0a94174529585ca09c2949c2170bfe465a8c0c49523014a461d981a492fb1a8c4be528f87fe132278cc0f11e324022946c09901794a2e24e84f4a51337f40938d82a50f391c1178e249ba303b47da4dc59ba23712942c54322854a0e710822f1c7d4a063588632a4ff1b3c20385bca4fb188c220527b8bfe3fa293cc5ff1bf516ae36785aa9cef00dc02e8e7700c149de935829305320df41dd90d0a4eb3ff40c5864b039949ce1c085e4a4e31acc3a9526984ba49a2937c66b0cce)))) (q (q (q (ReplayFast.packedGroup 6 0x280e23c846d140526b619e89ac9a6f0cf44f64bc7867a27ca5d1c7471e4129fe092813d1b69242e23c8a048d4b0eac5299043053e185432a8659174634dc05c80770d4a2f1c9a38a7e8d4b02041d586150caa193c32c8ba31a6e02e403b90430166185c30d828d14a60c0414f86a5268e38146ab8c8d18d6066c0ca83bf0bf616242b086f7200a433c2778c9b1e2e0cf44854d57a2d2044c0ca8f89117d34de14683010582393c7ca80fe985f355c67281391cf52e8e32c83ab051a0c045d182c12446393c0cd8f9501f12e8e32c90430c9e195430c83ab051a294c18080b923de3bec262819b0e96434416e8a7f1cfa17ec2c4856d1ece040253fc6a501010fbe1f7928e8d4b29fc1e98c368757294c82183011746195432786590d4a0b041d591ef1df630bc99b4c4193260cfc4d24c3794f60cfc54c4c2f898a066c73e858d042e040260bc353067a27d25f1ce1301010eae5d186590d4a0b043278615053e0eac1d4900918d6080c2c643ab8d4a0b0405c8ba30cb21854529904306020a7c5f183ab18232f1c0804be3a1a201dc9a38f78978f20b473b46a5974619643279043057e2f1c9a98fcf0d4a066c5f146a5853e410c5d186150caa193c32c82bf178e4d4c60883a91c0a07ec1df8fcf0c2e305c7ca8c2f0b6e30dc97986a4986f310492c8d36985f1bdc12e8292982f0a7c5d186150cb20afc3279043178e4d4c60883a903f6393a608cfcf17c7350c7bc46a59ae239e475786a51d552f1e8218a5306024d4c9118fcf033603e4044820925ea22fc75e8e7d1ef12e8e18082c3182e0b141df8ffd26a6066c0788195075202cc05c8a5320860a7c6088bc7098a4aa435b849720e22e8c87e4bc785864d4c16291691f9e4d549a68e050c5630dc6178be3178e1b4c09392f298234d5c60b83bf06020b0c1628ffd26a6294c0ca916903360ea405980b918224d549a64c118daa4d4c9aa8e05186e30bc5f18c1102524bca9abc3010586305c16283bf1ffa4d4c0cd83a9016602e482184c50da218ac9aacf9f1d054d4e10593529423287450884d513650f2e92a83db08320f2a9a9c58b26960a4a9a4c18b1a161d242624e7da69239f464e5349a69236840988d80a693049408c8de8a0ef199c334874c982f305c83b52778a86163283bd0d106020b14161907705ba0b8405c9276a5e74bcc9a4871b0e062aa29a4cab70e422a9a9a2cdcf196208cc6f4507786024d141614c1786020b0c60b82090201305e18090770cda19ac937810124aa305a83bc301053e0eac1628e771f613e261fa8f888ad33e7c2b449118b76477483b48bf86fe4d221eec3dd12220cf445f535187d20fd49a7c4c90a3d10c6218869b0c654d3633483811c094d2e1be866b03d238129a4caab02dd4d1e1bf83a922d232329a2c2091f613d1664f811b196504869a2812118f604a4642412182423d129a2c1371a614cf6162861b01454a963808e7895574a940864a7f95560cfc53f500583ca4012529c30106f6294c99e82c2a6870c0414f83cd206645c299fc4b1095e24d2802c1eb22e12a7e25884af1409294e1bd832714a6185c30f8301058a0a7c1e081fb1cee0402529c195267e0dec5298f1f15bd294e1fa83fb200929461bd8326949f293c5288a9b09aa2aa2528c4d309a22a7a527ca51149e133c5295341816602e4821917110de21a4892846110d94cfe180837b058a4cf630b8326a67739ac4cd84ab132d39ae4d28a0d095a286a352c6a5027610ec54c4cff99fe08fc1248e6a99ff33641208cfea35739cc8d552a186020a7c174882d2542077c0ed9171817245c27d1c1df1f450c66343823d044a1a9c5bc8318a09f1a141ba90850bce2104115904e9d870dac76153398b3e1012802c3ed20094cd633b8eb70c9216d288ec14720b903562108041011a016c02e92e501aa44724ccc9a3133218e44ce49999346266499a5337934611e44cb4fa383b6009a761c2771d863e8c1cd53338a4e009a4ccc659134619c431b863b134a265c999846d08fe26644cd8425097a111299ad059132118e631c8670a66702ec24289848d231a4437a45418bfa1502773c06f08423b9a837c3ef20dd4a0682788248a834a0480686bd0a8216da940c5b90b76150429d9280a663149c0d7532f8c2e189c2a84ac395a22b0c2e38ad2a65b18b430c8440a657034c994c4e302e535e634386de9a1f35e46874a478af23bc222ec5c1148d0f5e1cf802707ae038422e4e4983ae07da6ddce791b760c54724500595be0c9c04c84a520094c9e16e82cf0435206e08c881b0ec243526e6c1450232373486a532586fe0f0a991c429084e044a58fc6850d4e1abe5bc8f828d571aac30786ae869f2c7c19b8351069e2a1258fd32314de0d4c58f5323867e0cf453b5321816e3c6a79ec39b1e7a416278bc4cd0f5932ee78b8cba91cb4c8446c827911c94c86141827511e938d6199834b06862c7a6aac13302563552717ce2f1c69473638691cca01f101c8074e278476389a2afc1ff0abd4c7e12188d4a3b747648ed439d86d20e72973c53f25cd4c061849300a0a30264828431986ea0c6298ec40b21790a3e1da828e9feb12747fa531b8c02439a900c64d23ad3f6e17c8fda89c3037c27050c5883243122e7c4110b9d401603890048f4f40cc3d350f3a41a43ca7d5c09920a2435a7b0c78f2095) (ReplayFast.packedGroup 6 0x1a3436a458b85ba0f040ca916903520f0c3a0873d0e5a066c17286d10f1221ac81981eb1352162c27789af08b6460431486d724ee3a0a2c5c58b1d2d26a6266821309a121ae437802700da21ac4428b99109e134c352478990f6216413e88548da30b7417281e7108e21bc0f188690d5f11d443f40f394860c04161805305ba0f040ca819b0786294c82184c50d5e193c89683790e8e0b148b486d101e626a45088788935306a416e82e503ce211c54f47898f120d046cf8107135626a413e89b68f1327044f8827d13a103ce18082c300a60b741e081a90336410c26282e514a602040798341153e2fdc0f585e1142227dc4f889d10b8e399a368c3010586014c16e83c114a606540cd9043098a290c4fa86d11cd61e22368c3010586014c16e86af0c9e0b1489681a907861d1c36889ce8f131b5408389ba8da302cc05c805305ca220c4408a29004e09f45fb89de8d5f1abc3688a5313e60c04161805305ba0f040cd8a5308ea27b2368c6af06020b0c02982dd0782066c52183c30dfe06544de84b10c820d043428abd106e20c441d8f3b0f6e1e2436882c50cb20c6c4f58475157e458456549eb85860c0402982dd078206544dc431b86e60c6a368c17b014a04fc08386d1136526f618082c300a60b741e0819b143626f435746d59b2e45a408681110daa00341f680788d5f410c50683010586014c16e83c10336410c2628a0514860c04161805305ba0f0c37f83c1032a294c82184af0d5e2b1c5988373020e0d043428f831b3e1f048b4883b058a18d455e46af948612bc18082c300a60b741e186ff0782065452990430c6e1abc37f84af0c6e457c41287f313d62af61a086a88d5f2af456c8373020e0d0434286af0d51290e5d982c300a60c0416e83c10336410c521899a97670c04161805305ba0f0c1e082e514a6410c327912d06f21d1c39e82c5035203c45d98cdd2686318a66ec2dd0026211c7854bb383520b940f58bb2986f0fcc88a4473952618ec5524053860211cc32a80530e7a062a5dbc5c72121014e1618473186e2edc02990431937266c23a8996986f066c3a183c6976f014c4d14a439486265a5d9c84b153d2e8673c8a7b934a269c38089a2942709d44c644738102014c53d8a53208630dc239819b075a284c7fe8475174111ce529904300a630dc16183c717661d242398a129767410c5298053186e11e45d0ca83067e2ada5cdc63b0c822ada521c4751345284e53e833f154d27260408cdd044e33324e2c9c907a6271208dc99b1316134c4d3405394f60dfc529830100a6066c08d916901f926c620585b48237410c161805303360f1c3a5874302363f3c50982c0823732341f7811b080e16ea23fc3e92581014e53d837f0586294c8218053078e26c48b48a43191a1314361811b88fe020411a8b9b023604946524b9b992204c46ba4b9987e21004261447f88fe020254fc2bf016602e414f9171215a0fec1fe91250861290e4d88a13817201da4d8ce7500a729ec1bf934d14a6410c1808053058a3d34911861b142226c40868111212a00341f68079102213440408cf7026e35a24d8d2231361284654f8e6a936335745218da6935b020409d81291a691b560408d51026e335a346c12519ad021e040813d0252324a029ca5305864d340438a7b05c20dfc1d6868d1ffa03c48b490430daa46dc43584ef224a26bc02989ad1362284479386290d16105c22d4a11941a26f623a8a2c936326c41a089eb08ea27ca4d8c4af1cf2367c38b810713e5014e2778ffd13da286450e805309e2127c7938a1b06824a92029d1250166410c180841700a646ac50a49af87d20fb427846d5a2d226bc04086a5213a1b543d689ed0682286a4d7c4d11022186c31486d3135e27b450289b31436041c25883411b3d26be4d684d3145e11d450749ad935e1b4623a89b889a3284426889bd099e26c2352cc9b01011a368218301053e3bec2628f8b0caa4554486868d03563d8c95486d10c5220443528d3701011a9604086a513591a368218f8b121a131404786551df603c4040868d25521b444d686291a6e2044352ccff09a313442698a128d1b0c0482184c522aa1954352906f053e100434684971ec645c436890fd0a5e014c2ad8c6a94f70c0416183c11c0a185416280f114a606548b4819b07864d348218a7b173203c45cd4b998c2a0b145cc812502522e8477d84c50d862f2c1208bb294f73fac333866d14f5021e9a682c314a6410c180837d269648741e08e050336065433686150cce3fac16291691aae099c13480871ae229ec5db909d01b935c6262906f0e82177a6abc30105860df41e0819502cb099c0b282689a6306541bf817297ef0df40f38e0494f729ec527808117ee2f82672c30101664cf2607d0cf09d92fde18a8bf6917f065445f48bb981e22ea64ac0510832484a53dca7b150611d453e4c0f916211d44594bdf86023814950923705252f6664e8ce5025233e25e1c1a903952ede5db8bc317b2303a5e1c13d024a2f7a5dbc2e505c22f0c5d28129176d1a961f583fb098511fe6c18f448243048423f8d31027235ca23fc12119290eae05980fc85870b0c4258a5310be0cf404042c394a6410c18083ab0d4a0b0c0408d571f62066c1df8ffd266e2f1c23f8d369aaf0a347ca8e4f008e4c0499b8c17178e1d047968629219e)) (q (ReplayFast.packedGroup 6 0x4d2c70281e502e60c6434d8c7f200a23940c04319880644420b9c40107f6009a07cc05306020a7c0b9819b135203e429582bd26920c643a583a70f1316347608582863305cc0cd8319092a147236aca0d07a62882295c1730757066c73a431982e6066c029835506020c6481480fc8633014c1ac8173033626a426483eb023626cc23f83010a56143407e80b901660ae426e831900aa3e8c5f8934d137206bc670862d0cbd0c661808173033626cc295850d09ba014c07e82b91ffa0d644d48c7700ae0d54197878904e60f241c0837d0cde1b541d589e113be1c0418c44dd86fe13740b7478980a60c040b9819b0a5603f42868ffd06b226a426483eb01f226cc63b811b08fe015c465858900a60ae48028e05074632ea3a4d15319451b5651689cd143e21ac2d481b51b1114ae029835902e6066c4d480f9023626cc23f83ef060203f428e87370e960e9c3a484310cd6160a218c053057a02cc05c835506b20c0414f86271ca2084c218431993c2277c4ec89d113ba18dc18c85a919810eae65d8275138903e60b9819b06020eac07c44dd81120f2207cc05302e603e497e82b91366015c26e8c771c3e32ec4de823d1a011376180805306b205cc0cd89a9023603e433692fd01720d5415e909313660fbc14f83b50746147431384dd0d3618cc7fa8e8281f3308c0b9819b01f20e044d983010e6e0f2414f882d06021b5207cc05302e6066c18080f9057a03f207cc05306b205cc0cd89a9023626cc23f83ef09ee015c1aa830101ca0a7c3c480f9058e02e48f78efb0c4e0dfc1d383a3137212542958047137526f63378cba937733a498f8e8a8a570f44013852b07c233a498f8db91d5a373470049b989ea1472313c3d1053e38147ba81ad004d046e1f889b881f3189c1e8862d007243cc08d80f91373100426449b382e6262e0cd8fb08f133d8c218417380a60d6426290f900a60d642628d1b007205cc330c1fd178505ce029835906aa0a7c9a68173032a0e9476483b723ea03ce7f580f282e7014c1ac89a90989046e1f583f101f300e402a901680af014c1aa8359053e015c9a680f90f12046c4d485aa823703e485489b902360a7c180805306b20d5402b934d01f21e248de91ad0b6e044c088801506fe4694275817701120f2477985f504d1046e4dc829f0602014c1ac835500ae4d3407c8789237a46b419781731366262c08d89a5132626744d3899b0d0a0dcc31f870522c642cc33049b380a60d6402b934d13720a7c18091ad237a0d5407c878902e626ca0d7c2b9035e45c20b9c37f234a13ac0b949b3853e014c1ac835500ae4d3407c8789065e26e44de85b71746168c16189b3137638141d387ac937719b42688bc5185a049c5f049b3937626cc1b989ec937b16dc2d183010bfe17f41e4836706fe0b0c7fe87ad137726cc50d8a1913da287408386370e022c7a4dcc29f00a60d641aa8057269a03e43c485b70e96147a0efcf2503be32740998d8093530c0405d80fc83bf077c79248678072393c02e4789a37a066c0ca83a51d920edc08882c301e503e602b934d00a60d648de83551f62066c0ca83a5076e04441618e0501e7199c33684d117c230cc4d4886a80af014c18080f30766015c15c81a9229a03e202bcd1b00a616ac1ac85b701e640742ff83b3076a015c8de83551c3e1e246a190290a3e26dc79246d1a56a34fa0efc11d024e32c2079c05306b20c0407986d110ce16ac0ef458b8096162a0efc5b705ba077c63989b794224cea433d0f90da3015c3688d1b035200e40e546d180a60d642db80f31746407418082dd03be0d542d586d10bea165c1e485bd032a03c41f6811110cd26ae4d581270246322a433c86710d626a464d8a11135733f408f8d6e935326a44d5810713361c5c4d249ab93ea1c5c4f649a993661c5c4dd486b934627cc08389b890cf36c46da8a111cd6266c38b89a28f1326340da899c8daf335c65f822519951b46029835906020b7402b80f30da20b9436ac29f1cee03f22c5c2dd05ca162a368d0fb0b6d1a361f583fd0b79162e03781e31de503ce18082dd00ae0b9414f80f32146014c1ac91ad0b1601442b08ef48b17014c1ac85b7235a0c0416e85fd0792065402b80f31786346c2d585f303be162c0598ffd0b1207940f5886f0f5a0b0c37b86930c52303a2c5c30101fd0b0e8d689af237613c2079c301017203cc01c80fe83b704e484c9025016103ce029835906020b742db85fd0792065405c85f303be015c68d82c70b56186c30b864f0dee16242b090cf09de4bb202bc30101e6015c05c80fe81e70c040798d1b0176076a079c05306b216dc14690970b5603cc16182051cc633e41148e448587014c1ac85b701e616ac84b828d18ba30fc0ffc2291c7103ce029830106b216dc16e828d03be03cc99d41df83361d2c1e440f380a60d642db828d05ba0c0407983c90e962842079c05306b2066c508408787e20fac7d1405385860c0402982dd0782066c04380f30582076e0fe80fe81e7410c0ed81df017202cc07981ff004e21bc43e847510cd07fe00f934081e744b40ff912e810f0c04161805305ba0f040ca819b0786294c821829f148603cc32a91551e9a1cb40d480b9016645a42c58081010e1a3426889a9224a0144435468d9b3204a40928e611df63362043c08122d226bc77c9181010e) (ReplayFast.packedGroup 6 0xc5e12b81f10e6e1d2c02983a70dfe066c4d4835506b20cbc180829f062e0ddc21884b115d20774702866d08da2d82218c74b08f22dba1bbc43109622bec58a8b95167a3b041108377171510c65748b0916e22cbc760822116ce0dde2e485e6862f014c1ac819b13521d2c218863b0c6e2dba12bc18b033626a499b41f18e961bfc0c5805306aa0d6419789df03e2095c5408a851506295c2d3850d1fb5095e0f889df0e961bfc0cd89a90316014c1ac832f04ae2ac454a8ab314c218ec4f0425793be1cdc3a58053074e0ed40cd8301062e07c44ef87370dfe066c4d4818b00a60d64197825714c6297c52d8a6714ca18ec4dd425783e21cdc37f819b1352062c0298359065e095c5cd8a9713d62a6212bc25722be208c4128f690fe61aa45578abb0b860dd46bc4257955a2adc4dd8ab883e3014c1da86ff065e27644f781f10c82095c34286a9106e20c479d87b71ed20c6c1bb87370e961bfc0c58053065e10c456789d1172510c637f915e86ef0a0c2d383ab01720ae42188e65212e1b5a12bc9ef03e227644ef87370e96014c1d383b50dfe066c0c58355065e0c0412b83178cd605ce70281eb02e603f212bc64104ae2d0c59f915f0b4e143212bc6410d06422441b88391e7620648af8b371676170c14185a70be107c64f789d90e6e1d2c02986ff03160d541ac8257167a2d045a2828305f227d4411882b0f3e1e6440c81f116064d2c7248b3883e30a0c2e381d506ee09642f8823103e1095e4f789d90e6e1d2c02983a70dfe066c0c58359065e24943db8f690f3e281c5cb8b9513ea0a0c4158799141a2c6c11081d506e2095c18b807f020a041c0b78ad2941b062c02983590e6e2e5c3a58b950506260c1d383b513be14ac02b830126962e3c0eb81f103623c6c05c80b3086230140f14a0780a60d6419783750d0e0c6c84591370dbe04142668d3115862b449a585c3159924964f789d90e96014c37f819b03160d64180882313ea2e4414180fd0316014c1ac897b0e961cdc1d383b513be14ac18080b9016610c460281e3124a2c624fac63b22bd27be4ec87370e96014c1d383b50dfe066c4d4818b06aa0d64197830113de2dbc5998b7716e60a0c17c89c10f2a03f42188c0503ee074c70249c18d0e1edc7b4831b211644dc4e08ac893df276439b874b0dfe066c4d4818b00a60d5419789ef16622cbc59a86371fb61a0c8a049ef93b21cdc3a586ff033626a40c58053065e1a144f58b6d16ea169c35588310f6e3da418d908b226e270456349eb80a61bfc197863713c31aa441b8f3b22bd27664ef87370e961bfc0cd89a90316014c1aa8359065e27645758aef15d22b6457683750c6e42d42e185c715ce4d2c56a49df80a60ed402b8301038244cc05c80b30862277c10d808700f21b5a4efcfad0dad2766029832f06b20d540c589df13b211e456d49df88f22bf24ecc7370dfe190434286a910621edc7b4831b08f22bfc56089d1a11644dc4e0c105099a34c2286d13f0d5510c602982b90e6e1d2c1d3819b1352015c32c835906020fbc2868101224e10c431085508863014c1ac811b08fe0fbc15c80b30172015c32c8301053e189c7b184310a951df6892877c8daf1b5c622823b045238224dccc931b1608bc6c249b5a13a15424d9cd590266049c1178d74922326cc4dc8cbe91cb0e0417341e386fa2fdc0f1477d87a20fac48885508ef30e0439883c88eeb00c42d0843b0ef1188e2cb92f6888b1df44da8c99190a045c65640f98d263b8a02bc05721f2014c02b8d1b0176196c07c8301053e198407e83a51d92188c22246618072198236ac76d0ee9162e1f683e906fe0e0427a405791ca02e402980770b160ae436a805706b227044e889d9033626da4ecccb30a6a328a4e8c30100a60d5402b86d511ca0ae405c858b00ee27044e8829f016605847bc811d193e14d464749d1979614d45d549c18b1610d4503458b91ca02e436a80f900ee33aa0b0d169205222fc0b083f507f6162a472c30111ca03f24dac9b51e5231f24dac12f023a31ea472c05306b2066c4db88e490d732ec11e886a91cb014c1d989b50daa03e44e08fcf11c9270666b822b199526d636a80f900ae014c73a819b07660d644e08fcf136e26d24e7ce5b138b485471049c1936e33ea4dad22d1cc923964728e2d04623842472c23d045638220edc02b03b51e266e282471b791b5618088e50336040436a88e50336015c4da87891ef204cc09c8d3b048635123c4c0530daa23940cd818b01f2015c1aa8301053e02e405982b90f1222fc8b49337026635641239288936b066c07c8053076a147a3c4c06f0112010402e851f074e1d2c3c48ed5043a3bcc1f98fa28dab062c36a8a1f08f2281a36ac05306b226d42d486d4936b062c99b88e503362702472c05306b226dc47248678412219a472c18b01f2015c0298359142a3de436a89b5032a27042d488e5143d270607c805700a637f40958d6d05724a1a4dac355065e26d42d48e90936b287c4f789b50e2e18dc342831b16f22af20c5c64f0cce014c180829f225e062c1db83a701fa040470282051ced26ee1ba85c3216926e667d8231199512be2578b13095a2c32257c4b1095e2c1a4d9c9b3048e4a1a4d9ce25046e3822472c475140d21ae1158cb88a57060442388e482e7014c15e80b301720d541ac829f0cd6))) (q (q (ReplayFast.packedGroup 6 0x124486f8bda81732f3c1268bf280af139479b4045808a0c04029810080ab286450d87011439014e02b830100a63f3c03b80b91e35014e02983b301e6011402a8359060243e407f82b9020505ce62e8c3b02723122079c04500aa014c1ac90f90989021e5498a9b08ca2a92022c05300ae015404383b701e20c0478d81c522660e940ca835506b20a7c02e92f5008a3dd4086934d01e5021e029830123e2021a08dc3d107fa153c2a885fd0515021e68d805500a6021c85f8fad076a0d64081408780a60c048f880868167284c4c74087853e0c04029835500ae3c6c05980b906b201540438d1b0235058634d8c7e8237131403b8103936e1b5a043c3a3011205cc45f8aab0cd203ca02ac0570cb2014c1ac8301053e066c4d480870206070489980b90166046c0b0818b131601540f1934f07e207941f580270792149c76c854a83cb0b843be9331004d078e16e82010791062e0b08057020644cc05980b903821964029840107f63e8c2a886210a4e38145f883a3264d05860298359033626a41808057010e040c0e0811b03e2147a08dc28d0afa0f2416e821c8207014c1aa8301053e0eac05c80b303160584180805306b2066c4d48087020604141d5811b213a0ae402b82570cb207947bf81e30a9e15bc0fb41e383360f2416e85af0c5a149429d81df08fe132424a881107b2387c0f18ce90232370a0f1c1e3047626e20f2c19b03160c04029829f074605ca0c5c30100a6066c043810307560ae402b865905c218840f283c88237066c18080fd0236066c043825700a60d5405c82b900ee14640f584a12051046e180819b010e046c4d480570cb2014c1aa8359053e0eac05c82b923de040423f819b09ba062c24a84c91196154473b862d1ece116c2c5418b9ece084c501410383360c0407e805306b2015c32c818b033626a415c8103010e147a081c3ef224e48e408141eb922226cc7a08749023a323c1188c9e83cb3f842a841e3991e32445d282250746324a0d7c60b0a86182208dc11b0316273208dc0570cb2014c12c8525023615bc1d582b90a9d046e12c81e304ae066c4d48301035e381407e81eb03ca015c292818b0cb2014c1ac80b901660ae418c89b5051640141f8811b12f224f42dd84b112210a2e1f585bb0aa106be12c81af0336062c145805307460e0416e80570a4a0d6418080fd020202e415c805d1f5a011c65d86230ad909660d78257010e066c4d4818b00ae014c1aa8359065e0eac15c828b141627745118a2d13e619040ea84b10d0a0dc41108f110f7a1f043d0883b04b21ab42e085c90b4628bc1c0932f0ded0a2e13a89dc83ef4d4428f851d07de12542f484c90b5e18220f8c3ef224d078e180808703360b841e486690c4219ac0d7818b00ae196402983550526078c4ee8a2313e628bc2e4822117f9078e2fb85fb0a9106be0c5805306b228b40fb808703364d2c12b818b00a60d540f881e30b4e0cbc3348beb187240745e68119145e288c0d789f283ef0c04043819b020a062c51341f183161c0c0f18669145d078e180808703360df41e481051352062c02b865900a60d6414f8e75017202cc15c877d10fa2f7a0b9cc1101f904161be828b0791021e0cd89a90316014c37f83b50e961cdc0f88257020a021c0b9831709620d541ac832f0b4e078c5f28c0703ee04bc8ee8bd720522f5218bc17303e2095c04384b1020a1cdc02983a7076a1bfc0cd89a903160d541978e0503a6169c0f181f7062e2b645988fdb05f23d2218bc3170c6e2dd40d7908b16d21ee49a5884102fa2c2a18bc6850d4e2c7c41b83751e762dd47ed8aee83ef04740938123194e377c84e8d3a83c70a0c13c8aeb15de2b6456a86372696413c2e18ae682e7066c18081010602014c1d3829f1d8207c412b80870962066c4d48a0900a63eb402b9133016602e418083a7053e07c412b8087020a12a439b86ff033626a40c58355065e05cc10c816103bd05ce7d684b10cda05cc50781af165a11b459841af86ea170c8458845210905ce08e81271751021e02983a7076a066c4d4805706b20c040438941128605cc57681c1226602e40598fa31c0a086c3108055035d05ce029832f06b2066c4d486ff04ae021c1aa8b330e6e2ddc4e0879503162dcc08283a705060be40fb81d303ae38143358b6a810f014c1ac8355010e062c23c8b40810f041439b874b00a60e9c1da819b03160d640438b9702e63814336846516f505ce18080fd05ca014c1ac898113060c0405c80b3200a3e8c0f18b8f1602178458d85c5050608847184087820a095c0f887370e96014c1d386ff0336015c19783750d0e0c5c41183770dbe21043dc908b023a049c09181730a1a3814218913303ba02e405985e1010e01e465a450d8cb218845e98ba9057226d2218c05306b21d2c39b83a7076a14ac0cd830105ca03f40808053057202cc05c87370e960e9c0cd89a900ae19641ac8301053e189c3be89b503c6178465a41738e6e1d2c02983a7076a066c180829f0cd63b040b943778316014c1ac85c70b860ddc4fa8b1926962e321bbc05306b20c04512829f26963b0456b43178f6e3da4503410584ae07c439b874b0dfe066c4d4818b00a60d541ac832f06ee0c5c41187b71ed204142588b95140e2cf2082cb71165e1a1c8459137063604142668d3115890dde5c884b116d9) (ReplayFast.packedGroup 6 0x237c49c82eb036e0652055c719120602ac221893e815302a447d80a7112d240649d80ab12012a4e1fd83eb079e1324326844692c7258c4ba872712b9258e38e871f12a9246e4b1891a857b0f441e78329057a3152164c3fb0046044c164810e94bf297c38c870d1305283650684c8950b19a4344803d18fd2a0e3298a81879e110253cc9450156241248fc0250022247c0e749738e4e1c944b9496394f2258c386895894f31c94389897e88c7118c4a44a5b94b6282a521c3cf079a290a460c3d10a9215442bf91b4917b282c1fd83eb00220f3c01188c109921c6445e81f98a1a3ff432681f89297119c4a54a6786b23baa532c3fd07e6298e1be92728593138c19241f9817a111a0f2c01907e607920f9c1f9059207ca52bca5712f61c944ae4a6192760a8e32982a294bf25fc383897a8f63282c52b87190e0e1ec44bf4a5b8e3221fa52bc7190e3e256244ac8a30e322252529c2d11df9290e26f845685bb0ff41e883f3079a0b72512c6690d1231fa28cc2eb0a3125b61fe83f30fe60c1408285e891ef1c0443f48ed91ee23b246ec8dd11d116fe1e88025002216fc325854e923f0c340e348e7923e25ba46ec8dd0e32239a48fc96d0e32247a511c3fd07f60c2496c83c4924f249c4ba89730e32248a50fca1f10f525de4bb87110e3a260a4bbc9770e0e25d2510c711110d249e510892b0e2a249a510c7230e3a25ea50fc87f0e2a220a50ac227199d284e1e783cd10fe120c2348849219e21b2508c1e10ad9283e43b85c3110d222e33582e105ca19a4445478787d6004403c477d87fa0fac3be42f985f21e1a506c65b088d282e1e68e8894130f347414a078452390a501c935127e27d61e783cd090611a444b90cf12611abe357886e93e7107c037849f267127be1698f7693d7325c641812319d50cc653c8331068e2a124f0c071093648423b8c7711a2d277e0609231017920d601f82b91069277618685be854b0a9405090fc936726cc6a449d985a20b1488049cd891627324d9c2291a9d25064d98941026204d40968c8493a333bc7478f6f1ac1273627d90ec9383127487e49bd893e43f24ddc4391ab926e601c854318d526de73c823f1cbd0b7616e856b12e126d61ed842b204124361e8933290570c2c48647f3860a0a347bf4611836a16a431f9161105620943ff87f30a72184479549b39a7a250463e813b195923e66e582371be923de47c871911ed26a68fc8021240525064d48d551282338a4d4cd3d19511e1e79881f8808701c4021920e8a4b128420f9304855b0c1c1be852505d2035c27a41b38c8606cc15690730f0d086e144821a8e8f1d1c7c046ab8d5642c4156499981be474a4c5d00109b503fe18590c317e203fa0dcc1b905e11efe18685b68f0f09d47b5413fa29604fc3c387be930340cc1f048918036002c05e414b820e052a054c0ab01522242075c647036e4bea022c0eb008925e62ef81e90bc925060978135190124f6981856b07a2009a492c5970be6177a435c5010256039c81c80052079200e43589bd199a200c660486b937a21aa488c6c50572440a486c1dd0a4907c636791270bc207c2465c4990991206621583da823f047c40c8c4c917f2dfc5c0871916952116289913a8f83403c2fe87c09033047c40c883b8f7a365240cc137010204ac08f8d7b24b236b49498daa8ea317543a847e5876e3e6a3e0d0bb1bc50f66336866b07b11ef61148d8e8f7308548ed47a1970e2e2438c8b508f3f18a430b86991f811e5636285fd0b6d1e3636781f08f130bf418281cc8efb16ec3a4c6b90d9631fa394c65505891b5e16e82cf043d1aa60ec85c90dc1052e1b98f8302961e343df417786fe05da259c48b082212ca34dc43b096a1fa43f687b30fa6163c7ef85a08cbf14c48a644e58856139425346418d0a0c6a10dc30503ba086a317c7890e923292313c42d07c114a67cf85288c43026c3104623889e0f82310c03f057210f4062461d8452372a2fdc70d0e4a2aa22f3c7a5104a26622f0c3ff205640fa01ac06d006a0f5a2e3c0510aca3bd22c5d0c301f9157e2cb85f7224d152e35c8632852f165c28b851f04c710742fa8cc2802f098c2af84210bf6082c776808f052e002400b9262897f26344d08287132912ee25f84ba8a571ca483d4527861219e2292c38924091466321834705591436326892889bb127c27544c58e5a0d641e1447f8c9e44c2070c0e1217110c61ac873d07850eae3268f0683eb191c0db90d903e90e9e212865e86ef1a447a985ba86e300d418cc2171ecd0c5e3679308854712f422042a185b20b5c16682db174a04745e0428b826604645ee42598b2210543f24257973a07ae600928303d62eec5f6822f17e503ce079848b183107960cc808a807b0794600803d044a2fca01ecbed007a01ec10ecbbb042708a45f9403d807a01cc10e403d84ae084c16c82d7059a0a8c16d829f04b215f401e81ce84b30b6416b82cd05460b6c14f81c7007b00f45d68bc88427079416c82cd043e084a12bc03924d6084460f421d84862fe2109c62f0c3a0a7c2a481c883cb0794612821317da08c45f94213a5062e72100c41f0a1e057448641f7977607ae96a8c1283cb17fc60f41e395ba2be438387190e3e2e1a0cac1d725f5062e14f82a51dc9040e150829f076e0d7a080c70d10fd03ce15082a50912)) (q (ReplayFast.packedGroup 6 0x1de4333827304ae1df406480bb0c963ff446040e99416009400880190046065c05480cb019e03a408287f301d62152082c0cf007a199c05480cb019a0ff41fd8107120a19340a6816081d707bc0658a0b07f60fac01280110032008c34681cb00f221bc43a81b50b5218bc26385091c4903a605483090196041406780cd01d210cc1e9810711e20e043f983c5027e238a074c0a90612032c08280cf019a03a4286810711de0e043f983c5027e237a074c0a90612032c082803d0cce03ac3a38c7f01d2288c447888d027f0cbc17681b281d7033c184864d031224da074c2ef01520c240658105019e00f433385270e8e31fc2ba8a23065e215407481b311e103a617780eb03aa075c47940cb8152032c06680e905ae0e041bd813f074a2454327890506760202074c0e901960c241e1814b019603a4067868d036e3ff41b141b78f0e065448f8802829703a4065878707fa0fac2dd814b1005065e43d871b10dd052e7fe891e81d30ecc06680e9107e230c1a9808081d302041a9833f115902a60548864819702a44328a0b10fe1c5c066802500220064011886f109a05ec1fd80230332066c0878851110e212406580e910c1032e065838114161c5443d829d0d0a0d041b9831b02961eec26682fb0d2e42042ed887703b221620cac37b05fa0d541e140e987023d0a066c0e9019a23dc505414d85fa0dec1aa83c4827f0ff41fd82e106f60582066c13f128603a4066897a827f03a423c897a81d3282c0a680e9032a03240cb81b725fe04fa0dbca0b01d206540648703029a4bfc356419792861c0c49d4195832a1c0c3828954832b25d4387895c81d3033c0748969029a0c241e992dd128503a60678195019224dc074912508c503a606780c901d106565058705029a0c241e9819525ba24d20cac14d06121b6c0128011079a03247fe88fb032a066c578810522b249d42ba8c3711de237c49c85c9036e38620cac0c9061223ec0c4c025002200641e6915924ea237c02f81b718a105360548a0b12561c0c0648923122e033c48e40a9941602a436d870714be25dc06480cf128604fe1e98968819b0f34242813f114902a606680a912f6121423688a5224a253a09fc59d08da253a066c0a91306282c1e883cf079a04fc186864b0ae2033c4748c5512de258c4ba82f3050e075c4898663148624a414e8369129e22940668826827f02a44b480c907a6250a064c011079e008c0fc40a994161c7c05488b5019202a452d814d027e06240838a43261a185c4948195112e11bc498419587a6227c2338948831304fc505871d0d5904fe505871d0c9624a4067897712762284521894a820f25ac1e98944819302a452d80c922b202a452d814d0192033c1a581070aea04fc47888e305e606cc7fe88fe827f18fc2d483d3027d05361e7864d117a110209fc8ef11be24e413b82f303aa06d42908796820f296c0088019079a2bc402f8c6481d324dc23d889e819f0c342bd85be8193282c38e88b8817721a41e9887481570f3463140a994161c641c7801100460d3405480a501d2249c52b8a5f059202ec05e88a3202a02fc15e8189121e0da406488d3071a138c84080aa81930f3c083813f0952110205dca0b01d2295c52f82c9071e249c052834d0e320f3406488d302fe065c1b680bb0b3a240c0ca894d05360bac157890f0cca033c3d187a50d2a0c943af878b0f8e4c34266814d07320944476419782fe02941a680110046031449f82bd0962243c1b48107027d03a6008802301d214347fe80c481d30044011930e8157239c05586631416295c52f82c9071e249c052834d0e320f441e784a9087e3154487829d06d2065405d88a305ea062409f810711a61ec427085db129a23b406681d905961d6c0744195814a0d340088023120602f417582af0f461edc32088d301930e340cb932a8157198c5058a5f14ae0e3c4938719079e1104579865b21064c34481894d11da0a6c17582af06d607643d1875f019e234c1c6916a8153282c38c83fb07d60f3405483870892282c38c84430156065448140ab9416295c52f82c9071e249c1a6871907a20f3c1e6829b05d60abc3d1869f112a16744a684470cca185c32b930d12ce23b41b580ab11ba15dc18588e7019207643af469f869a0bac15787ab0eb6282c38c8a5714be0f3c0c484472106253406680e888931324370893e870f02a41c384491ffa2a4c221834d14161c743da85750b0215ec40686a10d3e12c447d893911be24dc17582af0a4206dc91387a8901b0fac008807919091ed61e6893b0dc312c46ad46ad92ca0f4c49d4449870e02a45498a0b002235ac64386a1212e3a7a1c3c0a91526110c1e68387267e12c40938945059234ca1c3ca93079a356a054c0a91ffa282c38c8195070e10e449f4387879e196c224419587f60fac1e78a0c81530d345058719071e0fec1f583d1079e0f3405484a9098e1324549892714be240c164829b05d6190c05388950b3a253422386650c2e195c986896711da0dac05588dd0aee0c2c47381d901921d7c3da87a31062203428c85350d5a1b8434285c1070e243a064c0c9019e03f40cb88d281570dac33282eb053606dc0ea827b0a321e8c3d2875f0f8e0324067839911a605ec1c6932881530d34505871d0156110c48080a912522bc431a864b22b215d421c893711f6) (ReplayFast.packedGroup 6 0x17400880250032008c0bf411b80460fec02e8357022602ac1f5801100f20b3416b83c90d8e07bc5f340c987a20f3c1e38197023618cc16680c882370b5417083c081570fac0088079019a01741fe83fb07a200941e7801907e6008c139811b0e821cb43a183bf076a095c434886f110e213443d86530116065c319866b16ca2324055419787f6008c34786b30226323208dc27300ba095c08d8653144a221c0f0805d14161c2c0cb41e183c221c20f2c05d079e0a8a0f0c05d079e0a8c08d4165879e298208dc0cd10d1007e1e883cd003e159a066c0cd00ba0f440128011079e0064011811b14160594334868903ca21bc136887b03c21c8431982898c9221fa136c05d0d1219a41e883cf007a18cc3248a1283cb01740b2811b08663bbc436826d10f6033c0f2426d80ba0594777886d0d1219a406683d1079e0784319864903cb119443f41e18506095a0b2c11b14160174443816510f61c240cbcd0b10fd0596219811b019e078208dc05d004a004400c80230e861cf435740ab941e30c2045c0ab01150336219805d004a004400c802310aa03340cb8887023621ec0b2817f8e861cf4157416580ba282c384887f1e3a15fc05d411b80ba0a343a081650175033642a805d07a20f34066803d0aee1d0439c896d141621fc0bf811b144905fe4438c370e163d6c0f28870819b215421983fd07e605fc2ef80cd03c311e443f417f94ca0784182805d07fa0f4400c83f3079a1cb483d83c91f5e3d6c0bf41e187fa0f441f983cd051a0a240bfc5e31de215cc05d41658afa16b4302411b80ba19543288615051a00f401280110e6a1e1c3a481cf1005032616b83c08157133426782a110d902a60cd8ed28117134c428401f87fa004400f801907e6008c1e68979127a177a02ec05d0152220c04585a710f5022e145808b01520ff41f585bb0f0e200a045c88301921bfc05481b1011609b40e0887f10ba0d44178408b9106032408d80a907fa0fac1e883cd0b6a309404580ab02ca033475f874e82cb06c406486ff07a20f3c424886510ea21dc17a863f1d7220143f387ff0eba209441c85190c72217443f864f0cce18cc3408f2a81570ff405483eb0b6a046c0ee828b015603748c540ab8236220c0ee80a907a20f340bf80ab0ad5022e1fe80a907d616d4612811b0516022c1be816482ff03241fe8025002200641f980230bbe1cc439b82ae82cb07741fe801907e605946e38b651055022e04580ab842202aa045c3f300320ff405483eb0b6a309408d817f0cce20ac04581dd0516099c16e826a82ff0ff405483eb0b6a309444180c90236077414580190e9e19a41c5882b02c905f626a86a4823702a41f983fd02fe17940f08883110e216443d887701921c0c0be884310163cec8b3887504da21fc82c885d0382196408d426d8afe0a720bfc883019205fc39b873104d90a6e14d8253049e345214dc2c91a3107861e883cd142105fe44180a905160ff41f9886510b221ec13f82cb02fe0b8c42c887b04fe0dac06486ff07fa0f441f983cd10fe18dc17b82ef0bc607842b585730ce2205c14d42ef85ee18dc06486ff0dfa218419a906c82ff0a2c43280a910f609fc60080c90cd20f441e786e90dca18cc17784e310a205fc42642cb8516216443280a910f609fc6008883019219a41e883cf079a0b2c37486e50c660bbc2888dd485df2194054887b04fe032414583fb07d60094008801900461d5c43780cd0c9a21dc26088690b8a12ac73342cb90b22194054887b04fe03241f9828b07fa0b2c3ab82e3819a178c43b85c51cb90b2e06483cf079a1cbc22b887f08da21b2164c2551c550af616982e3043d07e650181f908fa11dc4ac41f9913a07e4451418d857a06344a3848312990af644e88a308d2226206fc3fb079e0fcc1e6845708b6037c27842a1879e0f3406f845e831b11c42358958815302a450440cb804a004400c802310ca21bc0c688488153160405480cb0e9609b601280110032008c15740a9815217e4145801907e609b477992e51b8d09b643282a1015217e42fe86ff0afa16041e883cd0aee0a2c01280110032008c441887710fe21d413682f70ce2208c403826b10b21aa44438733055f284c43742a1836215f42c083d1079a15dc05486ff110621dc43f887510ca18dc17b85a90a4219c48658538853b0ff41f583d10c9616ec2a4428b80ba0a2c10b80aa853721ec06486ff07a20f3443a85830b4a15b42e085f08517220c064828b10f60ff41f585bb0b4e3a7a145c603141109b61e886350c7e18dc2a8896681a7034c0bb414ba59a052a128c3ff0741062e0c58f18827f0b6c09f41f988ea27d20f7c28b054107661c084c483af0c0c21840f98cd203e20dbc047079504160738104836b14f47ff40d181a233920d9c4190b8d065e1c0826c81931a740644189853e4b8a0b0d23d0ce5053624b91a6829717fc965413f85a63cd2083c12b20710416018902e81d70ffc8f340e9a50632ba066c3d1079a291a065c883019303240658a1f1415032e06480a9019603341fd83cf07e60f3402e8305051a1fcc4f783c912fe0dfc914845f08da254202ec01100320f3402e8c628193032407480cf819e02ea074c0c901520c2433380cb019a03a451183c505ae0e0463f864b020d03a607480c90152033407592ff020d03ae06580a90612))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13be673823b1ca507b6741827304ae17dc0f6436f8242212a152c2a506dd138613083a9052913561268cc889a711e466a44cf8d8a477a266c2f305d10dbe203836e898b0edc28a44c38bea1b143f244bb806e37420f6c2171db2018c7be926f01de03dc764926903d912c67fe9276895b456c25c44ab8a0635f2241c02d0056351a23dc129192d11de11f847688f308cc7154477a24e020223ad0611b290d360af881c86370d3418d4471872e14240c8446d89f633d2234c1271a69119e11d82291c0d11961408b5926162d6a231c0710132009a230c72b20f5117e98a85e288bb020419a92191bad10be21780a288af089c11c8e0686130b8c18489c088970894664444999e20f2c67a40f981f213ba218c6bb0c660ba418f8362880b04cc0958d6c87fb3d5409c925287f74bbc15c80f1242d0fce203918887d718848e09271240d0f5e37f851c87a71b3c15c83d186c60d941bd832c879f17dc2cb80e90412185430f8b651b3a465c3699198867f101c2fa833e879b10f449643698b360da21b5c5130bfa0daa1e5c5f521cd0e862cb92e1224e39e21cdcec918bd0e667eb8f74870f03b402f43738d621d3a131c59704c50dbe24d8fc286db20fc088436b8d8641dc3e0434d883a0d321b4c49f04d90d5e20f92ae86a7147c1e3833513f10d3624f859f04d90d1683a91c107da3eaa1a0c5fd1ff90cfe2cb8fec866b0cd472f839501010cee24a841f04d90ce60068f6c866b0e44822431b883a2d94771826c861701a460640438bee1ae483e40118022010a184c01113e503fe00880fe85f7004425d42f380223f1a070c01101c10bbe008858a806b004401a42e380223b9a16ec01107ad0b560088edc831300440c442cb802241e2164c01120050abe0088e728547004469742a1802243da14ec0110d150a360088ee08517004480c42898022112a0e1c011038509b60088404804f004401341f9824e35ea0f7c6e90a2d07b67ba81ec83cb125c24c90fd2379078604f90fc83af150c8e480c720e2408a0dcc209011217fc2a18f9d052619847684061a20e01820cbc42f21f9000e3f687770005063624a8fcc82ff08ac6fa417d8d623fba0b2c595049e046e3ee8f86820310ac21690210ad1037e32b8f0e819f10d421c8d5081631c1c3868a2c815f12f41b240038162000c05740cd880e462481340cba2d23c7c2528a5081930cec19c89a4817727c44d0833913cd02ae008838b253902a63a88756811707a48ff4023868e008a03cc3b70ead01761698dda804b0b5417083c28047190c28c90b10d4d007e31b82f7250219c200cc2771ebe231a008c019003e004406780230023079400840238176046c00c8a0b0202007c02e86510049007e00c8a0b01520174432887b003e1c8c43f8649144a0b34780401f8032282c0548865144221ea00cc011015201741fe83d1079e0fcc37f873f0e56046c00c85550bbe007c17b8023053e195403c887b110e283c1b7808b07360cbc05586330d1e0ccc43040ab85aa302461a925d22a9022e3e28f690f923cec08d836f003e0bdc00c805d00221cfc37f86710c1e18ec36f85c302c9008e008805d0e56221c08d801100ba1cfc011885d02360dbc00f82f70dfe0d0c79e401f8022017439d887e8033004402e873b10fe006402e80110e7e21ea00cc01910ee007c045811b00220174395888710ba21541b783430c79022e00f811b0dfe15cc42e8875068606e203cc11b0022017439f8022803f004402e872b023619ac32a83d1079e0a7c319868f01561a0437f83cd003e208c7b48887176e1b7c22e8858803f0174335865507a20f3c14f86330d66046c17b86ff0ce218ec57988688033004402e872b0e7e007c43b401181522194008805d07f60fac42684c30ca6022c50586c7003221741a280808033017400886b30d7e1b1c1e883cf053e18cc33682d50cce1ca40c683fb07d63cfa008c01107d601e400c40ab86de0da448a408b815621c2011c28510f5006602e80190046194c32481f88047008c0548019019606945f3805d07f60fcc5128871109a221c064808b11922fa2064c3d1079e1ad40cb8632804721c450580a900320694065805d0022008c08d872502fa02fc1448713015203245f3805d019a28940bf88c3128a29e406f417f87fa0fac1e883cf07e60a7c23f8a250c66341c22288c282fb282c02e86530155046e054886481bf12b46a040cd815201744b98a85123503263338669123502ae054886500ba1c9c389887b004b2a14443401980ba00940088019004621bc8928a8310da118443440a98156033402e88690152046c82182fd03b2212406481d7078621fc3a1847101be21b2064c0ab00ba046c17e81d9110e3d3405480cd10d2410c064884d07d6004403c83fb079e0fcc1e682df06fe4144914819f10a2117c25e817d10d9046e054805d019a21a4329884d0022009400c802310ba2a0425e886f02fe046c1bd88610672020208dc0a900ba033443486530156282c1e182cd0612289443f870b110d02a6064805d019a21a432980ab07d6004403c80250032008c1ac83b7074a02a44378a810d9e200c48f8a128153194c00883cf004602a425e8a448193017406688690ca6213405583eb002201e41e883cf0192046c0bf81e107920b8431986bb15e507861ac82d5060a1d248da880282ff) (ReplayFast.packedGroup 6 0x134c54583931d450cc602b800f0b2e31ac023803f03a63d9a176ce6319b6148468f41d38376009c1f885b8812f003c14f8057007e10642cb8b65056e31ac04b81d301e23ed216ec45f0101025e15b829f20660afc01f81bb241203b490585b907e2025c17985c483e7211c2f241d380ae003c15b829f0832165c5b281b10b4617040f98097013202dc1748c8d132e074c2b2899d133e19142ab41f3856e0a7c819803f016a00742bf40b588c6009c646884a801f015c01f82dd18d607cc16e841900ae31ac0238081001e0bb451e8331013202d47098f78866300fc06285a50b6d0bb60408057007e165c060828b13be2bcc70986530af603264c880c913250b7602b84190b2e2d9463581cd839a07f41069297257e011c01f85c8839b00fc90681cd004206a405e9203206907ce0788b5f004207ca0fac3ad243a0e0470a41f381e20304448928d008e05ec20c859712e2168c51e920115e6169416e857b0b6a1bcc1f685e521360df45a98e7902520cc20ead2d11cf1003e2cb839d00ae00fc05281b1039a003c579857b22d232344c68991133a0bb432382b103ea1ea40ea8799131e07cc1be84be873b0e341c485e482530e740948cfc873b04f40928db686630cc453a8a7114ee0e7453745c9812e443407680d901c511ee67a8e951ede359a236c46d19d604ec641446d827a04dc6ae445fa4be11ec67541ad80ae06b41e78c6a852b33ac2368cec835b0a540d680570bee172422f85b68b931ca47a690e28b8f035c0db45819ff2043a220c4ab00ad0d460238307206d0a560d6894106a202020d6c41903be015c01f80810832165c2fb8b6504e6095c973858b0b020a540d682b71c262b7c81982af225622ac19988af14ce1cb44bc8572852b015c01f827304ae10642cb85f716ca162c06285810a8e020457984410af64c8c70982948b8b475c07145c3803a071a2dfc45507b5169e22983da8b4b194c8eb459fa5e23c0c5bf870d169504a60948ca08b03015c20c85808b3b29f41998a888307222445388af03064d122c5c03f002a008404b81fb038e0adc17492691f3116062cb85f716ca09cc12b8fe323d20fc42bf8097254d15fe01f8f9f0ae70ba4819910d07b5158e9278c8b027633f2297c03924a1139671a89e28957011c81b445f8a8e0704797829886a3106414ac1df13220d4419b89a50ffa264a130c5f704c20a52061d0dd018624ca150c099007e3eac06242959c2a0e0414841df8bee098470a8381052906b604c8071057e0adc7fc9051204640cc15785b680af15cc0ef840b00da165c20c902100ae0b2c24b81ad095617cc2ae892512e215fc15041ad84e6095c2b1405783be01b420590210832165c25585f30aba24944b881ad263a015c7df41ad83be01b42059021083212ac2ae89250d2617cc2cb8b65035a09cc12b923b0a5d06b6036840b204206b4272804d08bd06b62f984190b2e15744b8806d0816408425084a3035a15fe16d82d92189158e036840b2042106416585970bee44d45b292e11b66158c989457d825e09722bbc701209d06b62bb81ad08bd15de036840b204201342bb84e4894b1b2c319445f80da102c81084190b2e3ac42f9845e835b01b420590210946129420c85970be615745b293131eba06b44d8457b907e451419341ad8d7a06b47fc457780da102c81084a3094a47642f98f5d20e115d63808dba88bf157427281e708bd15ae860908689cb10642ae892507c21a4c272452f8b723ce48ee41ad8832158c29781ad08bd077e2b581df18a515ae2b5857383be318a2b5c56b03be30f22b5c56b051e12ac2b985f30832165c2ae89711d6206cc133457384e6095c2f984190b2e15744b88b650f9a2d8c8198203233d15c67fc90208ad720bc255c1df18d50cfe0a3813109550a862cb85f316ca101c13682a121760cfa2b4ca170e2a286229bc4e707c114ce28d89c683bf42a40ef44efa11a39620efc1df011213bc707850d88ce32f2277c4ef211a077c286823b19dd143684680891cb113be70b81df011213ba0f6c4571c1d077e85485690a1a077c0f689e1211a138408c8daa83db077c0f6884b059507b6286908d1a5214340ef89e10ad242346778dab10363a5a0efd0a90a1a423474785330ad2143484681ed1c3e33bc6d581df00663ee483545338a1a423474785690a1a423420c80470b46387c60e8c2119de00cc099906b0eca1d9c3e987e30f221e7421a85071c1a0f5425c848f091a14dc2998613113628f441b844d0ad615246b0456b8a0e04cc2b580e71f921a9a2b5c2a9086e039c0ed45698a1a07b48468df28acf00dc2314549806e15222a8d2b30fee1d3a2a4cce108c5143670b90a91c6e08bc67344cf887612b47b741eda15207b212ec5a10fde3e120f6c1ed04ba15242af84e1099e14262338e0e899f157c26744e1a11a33ba147c245010109760f6908d0aa207b42a4828f0832165c13985f7214e465c12b8b6509c209744168ec90a1a1422147d08d0832165c2fa8b65051e15466778e1f099f423411d8e58851f0a3c2fa9197099e13844164549810207b4846853999de091470f45219b3639a409390e11f6d146664a82e888fb11f4502450d8832165c5b2813f02b211542b185dd009e13d400d83ed23ba1b2c18d45098a2a4a42267c5f7232e0f2c2678deb241644ca0f6c1ed1c2e)) (q (ReplayFast.packedGroup 6 0x2f401c8a8f004e065c8104343855e10bc81040cf888601c409088af116222dc14280ce866f2ed40f543238832011c05e803900be28f40de80e1241102d663580b5008e015c0d683230bea3e3c1e343238832011c2cb8a631f22058e01c83c117621e0a068c03913bd02d6635804700ae00e40078163038206fc23180591e2a034405a42e58baa04320b1c41918d6011c05e8057001e151c0d692e705ca00f42fa85af0b5a058c4d4867906463234425828902190c8e02b803906450b9602b800f18d6106401c82e5066e16cc79c829d15e6006c062433780ae165c8ee82a1033d0c8e07889de85cb015c6358039001e151c97384190b2e277c2a680f103de16cc16a819f833e09ea0f7c75703de1d3a16ac419008e02f40388a8f02c50afe60b8c40857b114c07142b790c60a1443c4221801a47f20b1c0710ae104a640881b680a3083401c801124120adc1ce8110801f31ac02b8221001e06b419b8051008e0d4c162861b0e5211fc17280390832058c0dd80270252028c06d82df07c202cc1e185d5016104a60dd804706a61ca48de847f05ca106405e818902520c8c0ca837f022104a6094836c82c7011c1a98729237a198423f803900b2031c15e812102c60afa15ec6d922ca043a028c00f066e31ac02b8221035a072457b8050821b02c4059405180ae00e40e7802103920834172841900a216c414e82891fa60b541e1917306fe043415e42d586860eb416a834a875b14543d692e880a3015c01c81cf004219840e485970b7a46f402b820d075a0f1c39a83c325b6294436c812114f601421d6c419071b0c8c1c4c5d511350c8e05883228513011c20c85d505120f8219bcc6b008e015c007833706a61ca42db4353807208341808058866f106463580570072003c0e780210b6e41c42cb90230242067c4c88993066e02021a5c121132a268c38689a6868739e42b1899506862642199c3ad06661c8c3888a2e869311b40404333944e1c3451543239cf2158c4ca834b13490bae5148a270e3227ea0b1c47f05fa06541e183810242058a172c07106dd0afe4ca898d133a26944d187190c210ade2bd8695064625e431542958e46397a110cc6b052a003c15b86bd0a9a17d402b803908864b9c11082bd82424cda15bc5f50b6d017602e92ac8563033c4cb429580ae12ac635413b827630ba145c7530eae1bac6a6427fa0ca353a09dc3fd190e04ec67c427d805e43b2110c41900e22a3c110427b86920202110c59716ca1af43588ff90af6499210fc0db004d077602b852f18d5075601c805e839b073413f827d14b1073652a828714d1067e41f914515bd05be45f816f170a1c8c5a7416f8e3a1c6c38a8b4c816328c405892eb13f905a60cf93250349058e4c989a3134a15d44d34129808e10642ea8ebb07c1032620c844f093a0f842ea84f4801f31ac0238f8f001d02ce72f8e79136e2852011c8fd0046256a052c49f1011023620c85d50a6d014673c81290191003e0468057001e00f40288419008e02f42fa80a5057e06b497381630832011c05e8f21057e0f1c1c68385071202cc646851f1336268c4c98995134e263c39282f70d0e0ccc76141138f4247345c287071699023620c8051008e02f400785f5014a015c15f803d035a4b9c0468162817b19b4312408d8b2e015c01e808d191a0adc023803f0bb605bc42584bb03760bca046c2b7007e01c404c8f9f011a0ba486b920a814b06b400785f5007a015c01f92e70362165c0468113059e05a433f851f078e029405e8c8d133a26444ca899b13460bac32382b10e4a179a05ec51f078e02648b4856522f202f4062883f0ca61eb457085b506a613446ff416982260e141c68597035a015c01f808d001e17d41e3803d25ce05a4646855715ee147c4d189950bf607520b4c385071a0f1c04c80b302d20314326851b0f5a27942e441138b2e06b402b808d039a0142046c41923b2222a028c057035a0a2c15b808d00a2087c727408d801e17d41458057057e06b401e92e7011a0b840898163878e15946468995066a37746f483931c05044e0d6808d0dae0b8400785f50516015c15f803d25ce0e141c483c7016632344ca898d131e0cd413d8ddc816702647fc8112811b015c14582b7035a003c2fa83c7007a00fc97380b3057a06ec10f846305ca02340ee816f191a263c2b589951326088419a83331b9102ce00785f50516015c0d6803d25ce10642cb857f0bea3c840d68057056e176c2fa83c7007a4b9c20c8597111602040598adf191a2654199899281670adc15f83c7007e01c404c8ff91f3e408c089826705d220fc0b1851b0b6a397c059853323ca0a52299c51b0a660a044fc45db807a1064843808d0bae3f9a145c1ad00ae155c145801500a23bfc5af45c9a5d239e2145c1ad0aae1b5c02b800f0bea00f497384190b2e0a2c2bfc829111615fa2dacf33146115fe1e3856b22d2323422e89948ad70c9c56f86170acb02642c0428b835a155c15e86d700ae00fc007856b02de01c404c8f9f1dfe0a2a2abc1c900ad0dce1b98fef0e9d148688b9010875b27ec4fe870914010df61ce8b65248a0c8c2bd433192f2099c2f240978eae1b8c7f7400f8832165c5b281ad00ae4b9c007829f057e025c1988099013602dc31986f10bca0df48978373075a117e5ec8a7f1b42049c73d43ad8102) (ReplayFast.packedGroup 6 0x11c05e92e70a8e0b547d680d1037a0f3c85e85970b761ae40cb892107f9034685e859724d611047c9801d220a110c06985ad02ea0342069c92101a30ac445d402380ae003c04390bd0a8e31ac06186790046145402b8419079e00e402380bd0a420e9406990bd01de06f43d680d10512006c43740d180ae42f43d681bd0382106402380bd074a0f3c01c852101a600f402985ad1f5a0cbc2e0805525ce151c01c82d5217a0a5c068895b12ae25844598701056103be1d28057007249ac02f40d38b2e0bd42dd4023801e021c85e851500ae31ac01c8419008e02f429083cf001e021c85e8597004616ec06986b905ae0b9c198402380ae003c04390bd18d61eb42a380c30cf206c42d185ad01de07040de835d064a044c14b891912b625843418022852f408434c819681df16b402b800f010e42f463587ad0a8e030c33c83cf25ce00e416a8047036603bc16f836503df0ae41a140ef8072011c973854705aa048415c8443055e0d0c1cf80ef100106ce48c88e102ea0c6a090c1c706ba007419686992041017e20c8047017a06cc764805e81a7015c0078087217a31ac3d685470832030c33c83cf008e02f42cb85bb0d7243f406981bd032e254c48c8921050a397a069c00f010e015c85e8c6b0a8e10640618679008e14c406989211369034e7d681d481873adc0ee408780ae151c20c8c6b008e02f401c800f0b2e0fc41f685af0b6621cc04380c302420a5c28f86e912f2034c33e81ef14c60ab419141218832011c05e80390b2e0484531831180a6016a0eec20d05660ec407b8310818731ac04385b30b5e015c2a3800f0832165c06180d30cfa0774531836f0f960f221b7cc6b1f2e015a1b6c5bf05d1077602b85b302430a2c88940f588aa2d22069c057001e31ac01c80470b6608341598eb306c9030e01c804710e60fb41f88419017a130c1e7834d06da3adc37790fd089e32542768ec906de056490482e907620c42043c00f01ea021c2628516810f015c2a381dd18d619f42cb84190b5e03d45318039008e21cc2d983f1017a0df404383c90e9a048437181a921fa0ba422981b6810f0df40ee8597083216bc07a8a6300ae31ac01c804710e6151c05e800f0112082404382b90b16441488082e9018603b42e291f702e1021e02b800f18d6077407a83b50f5a02241be85470cfa00e420583ed07e2110c20780d305de03f401080d7021e1114043440f80ae31ac104852e86fb015c6358597083216bc07a8a630072011c43983f1017a014c191435186fa397a169c83513a1014e077805322023b220eec0f500ae0d4463540f580ae31ac01c804710e616cc2d783ed07e2151c20c80bd001e03d433e81dd0a2a145c3a7891102421b8c3758443004206a487e840f05d1077602b800f0b660774145c1c106c9077614580570a8e03d40078c6b0cfa16bc2d987570072011c43983f1083202f42cb81dd05a60ae4076910106ba0ba4192914485a700e407e85c705dd0a2e02b854701ea31ac33e85af0b661d5c3d6816f08160fc42988047083207540e1839f07b507560ea80f108f503d6635804700ae03d490f851681eb015c63585b3041a0b441698039008e21cc2d78419017a0a2c07a446396960a0457a40f580ae31ac00785b3056608342d7840b0a621eb475b816f062203d423d428b8516017a178cb4d05e22c82224c59716ca16dc365854a873b18cc22783da86370a0472f429586360adc43c8863052a21f2175c39d0de613d2046c2eb011a1c743918a2c811b27f438a89fe80271064227849d09da3e4c275801301190c268ec8308888312744de442f9f2605d4431842d84ce3d9472f43fd856e397a1d6c30523610e367908af703910df613c89d686df0acc0df81c509990db62d783ed0832165c4bc89af0bca302c7a8435382020f6a02aca1d143227b450d80550c6e413c72f434f9d3a37e219bc50309f637ba17ad1a1066105d6005801d13ba05d200cca4b16222df45a68b2705ea0062179cf211ef60722172c59f1cbe0ac452e828315450b168be88d0856326ac650811f1a71078e5508a5d15122a943088aa6835b044c0f1816308ca0a048e6871716b9067e503844882c7395427d8e5682431b8c37590fd2066009c04f842d0a3103fe4e182750506276a05ad12f0e9d014602889cb04ea276a008c0b50021033e5138a2b0e0228a205ac0a314561c1451440a38e421c3c5174051850609e44df40118ad2286a007c05700f6015c97381ad001e151c6358039008e02d405180110bea16bc2d682d50242014490f82c5019e0f0c1bd8381069e2e82067c5ad0bea1064172889a80a316b42fa8419078e0e32008c419001e015c2a38c6b0072028c05a8047017a06b42cb805114c6058c00880ef22260cdc904401180ae011c01c8419017a01640de833724120044090836f088603848644051801e31ac05a81ad00a20ac2051c54d008e1fdc02c405185e603bc02b8039008e067c0de8337019e28f407f842d00a2028a0cfc2f300ae151c023921f058a106405e92e70b2e440419b82211d920df40cf42f380ae011c01c8419017a165c02c81bd066e00e40ce80cf073a0bcc90442b1816a015c6358039001e06b44a08441056208340de80cf05dd0ac622184bf056101460de8419008e02f42a392e70b2e3fe4028434b888622ea0cbc419008e))) (q (q (ReplayFast.packedGroup 6 0x174c1d0802324d2401c07682bc804700e400e81c70602224c0c18d7b024a32da005c4070832165c2fb855f1fc62d9453192e10a8e0f14103800a8043213c431885f066a34146bd8d0f029235fa00cc9e1080e48441718f0510c6213c19a8d7b18ea343c092884a8027298c198400ba5ce0b3417e8f632422002c2e1400f80ae4b9c20c8597001e31ac01c8047017a004c1e591eb0032008428f8023075a015410483c907020dfc53180430586032425240558b2e07248a180c71e9a0d5422191bd014a3f14879402380ae0f2c28f803923d6106402380bd25ce008c379804300aa18cc227911880ab0aec365835d070a0b0a011c0570796147c02a820d0045015602b803923d6106402392e7236207248a182bb00b203f48b2845501f203d2010c057001e004c1e5801901a2146c63580470042286401c8a3d00b62b84485402180ae003c00983cb0719006602b8c6b0072003c00991eb0796106402380bd25ce0fec00c8443071a0774010802308321bcc0af80430c66113c94540438b2e1ae418f80a4804700e48f586610832011c05e836c8033006402b8c6b0026003c1fd83a507963ad40238419017a015c330803923d63b2422187ad0a2a286423e89888033003c00983cb0a2a0062010c2bb0d96197200cc05725ce003c6358419008e02f4009802300420fec1e587ad0031008601c91eb00e2008415d81bb1ff20624013c31d02a60442010c03923d6073c1b2835b00421b2c18e8581029e482200cc057001e004c1e58c6b1f5a00641e78e5f0b46067a00cc0430046015c0098c6b003206ec02380390832165c44d8a3d01b6009c0e985d50ba50066021805718d600e420c804700264b9c0e7801d0032226c51e812900be04042d889f914321c8c50b401998d6015c00780130cc20f3c01c8419008e02f42908023008601540e7801d041a05ec8f5832f25ce226c51e805f0d961ae43198453084a04043d385b106ce00645a384850e46292202fc5b70baa044a02ac41904ce0e2c2cf85d71135010e011800f00260f2c57b402380ae31ac01c800f002647ac01183a500bd008e02b8c6b0026003c01c81cb003a072415d8419008e02f48f592e70b2e008c2de90210d722064319402380ae004c00780c7236231ac01c91eb0cc2106402380bd07da0b1402b8c6b0026003c8a1803907961eb428a81c91e42106402380bd0a420f3c7d68023008616c4172838b05da118c0e689eb009f08a471e404380ae31ac009800f22860f2c0e48419079e16dc1c487ad0a2a3c847d681ad0562078a011cc6b00ae00e400991eb00bd004e20c8c6b008e02f402b8039001e4b9c2a38087217a0b5401180431d6e147c0278209038208340fe801307920b5c1c0837f088213c2009c057217a151c20c8047017a4b9c2cb80c30612110414a85ad00260d74077842e809f165c93584411f2600740369105088a0d2a021c02300ae31ac2a38087001e42f419784190b2e170428d804f0a4e03440218209041a01541e4404380ae003c04390bd004603442a3804f0a4e146c19784190b2e170402183a300ab0dec1c08a630b5a0152068c34f066e4adc6f8404380ae003c635803924d6021c85e8547009e149c011851b0832011c05e804313de0f2488d8307003a408406890fd0856109c40040d18c522bcc863404380ae003c04390bd18d600e493587ad0a8e013c29380230a364b9c16a8419008e02f40d8859704e617dc85483af008623944bc85730886111452e8aa308e62aa4552870905f1013e02b800f010e42f4011851b18d6011c01c804f038206f418680d101a6065c00d8f0510de213c431887d030e1c946fc40d38d720c7c1ae40d180ae08240de90bd0a3610642cb87ad01a21ae42d691a103e6065a068c057217a0c340de81fd038208241ae8325052e215c037842d1231030e01c803d03d60adc547404f80ae003c04390bd0046146c9738c6b0072106402380bd065e165c9358eb70f5a013c13080c30d7216b487e897101a224841a940d18832011c05e803924d643f475b8e5f08c60344142891881a300e497381b12042065c0808427037e2b8c14382f08187106402b800f18d6021c01190bd25ce151c01c82d51d6e013c13082df0f5a146c023907d0366030c0f7835c8187106402b800f010e42f48108c6b20fa0a2475b803924d6008c28d8047017a4b9c2cb8383063e17a487e8101084e4bb2027c05725ce151c01c82d5009e49ac20c8047017a165c06186b90b5a468487e89790b4e0ba2061c05725ce151c01c82d5009e42f43d6851b008e44d483e812103660ae40df834301c2110c1778800809f011c01c8419059e446c159801d0242408435c8819094d008e02b8c6b0a8e021c00790bd018619e401180d1074a034c60f8419008e02f42cb8053088248247c981590036013a069c3a50832011c05e803924d6014c02c40d180ae0f3c7d692e70a8e00e416a8419008e02f406880d302ea07ac10981f682eb07f401c8419008e02f4290859708823e4c00d828b0d7216b487e844f05d60e6c271833081df0c7c87e40d3a17a165c93584411f26006c00e910508863f1487e86b90dde215c72f82b111520a0445740d180ae3eb4973854700720b5420c8047017a165c06881c103fa034c01e85ad002611041ae90fd069a315426e84550c55034e02b80390832) (ReplayFast.packedGroup 6 0x150c04f917300a600948068633036a06ac21180190f12020443c80bb05f601140b4409f813e0cca046c01d00be00fc00886cf002639642a1808d00a60094805408d8022004c72c854300163d4c046405f8026017c043409f81fe083c76d405f98d6150c008801d0d9e002c7a9808d1e9a45cc02c808100be2f1c05d8709067a27da00ecc6b0026002c135801d0021023602c8332803b150c0058f530a2a1eb402c8a17003a0d42043ce5f00db390c1148cf480a74aac04d843d008a0312009c0110026150c105805924ed004e03689b90016004c63583a90412014c94a829280db219c635405387520ee4029405f9346268438489a680a33d4c028405b9e3a4a6c7ab40578f5a14542cf4011a1e2004200cc5ef1d0d00460088019080e16dc2dd8057057e020202bc59b064e0e1419582e1120e0a9202ace4d243d014e104805280a3145400e401980f6002c00880191d6a1a5c751801d14f6066422f80cb0275006600985b70a8e004400c8f7b011a02ca00cc5b70a8e006433b808c8033004c0058e5f04d60142008ce8300f646641ec85b70a8e47740058011080e449c1f78377080640342cd84c7085245b400c826b00aa0ec41d28199021e40cc19682af06c501561b28b53038203fc72f4019a24e100c1f785b72332002c8ef81c50a523f92008c5b70a8e14fc8cc800b00aa100c806801904d6016c1d883a52066015c008803900a7014c7da405b8016015434885b70a8e4034201853f0a62466433b8b5318d6011c0ea80579026189c0e140558b6e14fc2989199001616ec1f8805507620e948198c6b00a60b4c40981c322de4822008c00b0d2e16dc2a3852700a2397c008819b14f620d40b940558b760fc42db85470a7e14c48cc800b0cee1eb428a816f18d6011c0ea88132442070a00cc3b3002743fc635400b8032004c0058c130be6165c2108b6500ae016c01c80d4803b00740518a270e1628aa00eca1d14321c2450b4013803217cc2cb801d083a017c53180570016015460980130dd201b41bc83c3060a49da036c6e90be6165c20e8b6514c615642a180c921e20eb422483ed014a0f240e4908f03a2114404f815909da066c071401d80be01b400c805721ea002c02a85430be6021c00e40dfa59e0faa00fc719003d036e8e181f081a73adc1c640c98a863f72061c66d01bd02e624e8fc4814b0bf40ec409780ce0962043c59707961ae47f488e5002501b602b80190be643c202ac01900ae017c8e492d706b2015202fc01900ae150c87a800b00be01b41e5801c80db015c00c85430be6016c108858d0032015c2a1805b04223ff46ec8ecc80bf015c00c800b1826150c2f9805b042240b48e4805f0d8a393c01c829125ae163433a847f070e49a202fc05b00ae00642a182110be6472402c858c80b7002c63140599ffa3b6c10781c880ab002c00c805721ea339c04082331c6d010e09e90ec804700e47908f571bb20c3c02c40219bb2487a00ec081001e334c1198e288033002c741400f844e08fc663400b80ae165c20c800b1d6217cc2ae8971001e006414f82d925ae20bc13340198832157449286890be6165c4b88b650a864b9c00c813f0dd207442c28ffd0c9237643118632803317cc20c85970aba25c44928b650a863ac4973907b08c214ac396922f012e083c0e884531301003e00585f321e2015a005c00f18d60064367800b03ee2fcc00dc2330101002e20c800b18d6011c05e800f00321adc364805725ce0e7200ccc1f001e002c165806f13c2006400d87c3031a2334131401b801e002c165840700ae44d400c88810b2e008c88f886310fa1c6431b82f71cbe117425481b10b460cbc93f86ab10b60a040e088528033003c2038bff0017015c6358039001e2784005801905b60b5c16c81eb05462a3c60c8bdb179e02e40bc826711890066005841918d6011c05e80570072003c20392e70b2e006401086c90d861adc3678db30c660f1c00d801d243e0f0c0fa85ad039e3cbc022805e80430064005800f00424b84011c41918d6011c05e8057001e4b9c2cb85c1078e0cbc93f91270a8e4be47b19211003a060488d888110fa0f247bf863706f622142bb885e8043015c6358419008e02f40078019004248440118f2307ba0202011c039074a0c42010c41918d6011c05e8057001e101c2cb80428033002c00789e10046015403780190d862b9402d8f050041016e20c8c6b008e02f400780190d92015c97386b70c66015400e801b004600e402d85ad039e072c17f83cd0e51017e21e80be80b7003c00c802300aa101c2cb85b9001e015c63589e115ca0074023805b038209ea00cc00f25c201542008023001e101c2cb801900be16f200cc00b0032003a02fc0550046015c2a38677003a002c6358047001e278402d81c100be13946688e7880bf01b4194810c80b7487c01c8f15200d015602b8c6b0832011c05e800f080e165c9738db31f26010e24c849721fa16f2011c00b083231ac02380bd00ae003c20392e70b2e49fc36790bd224e151c7b1921108324be4023836106ca132419282b903823c1c42b83e11cbe175c011828104ee2362011c8db04ea23aa005c41918d6011c05e80570072003c4f0840725ce165c2fb90a90abe0224104928301d23f8c89a800b03be4b8414881710a8e1adc6d9907b0a3a4cd4319801b003a)) (q (ReplayFast.packedGroup 6 0x43404f8cf2821b140c0998aa281ab1bfc0298b83071e3d4c8a4816f0f7e0a42035d01d00261bfc28d80430016043408d806b011230f428186ff01aa04860448c5681ab002c0898e8f1cfe03541178e1b250a35740958aa88227411c963406b8a0601ac71c8d151992122c099811280d710440358595024233ac63c848b028e262a090c02f024204a409dc22f1a2504a6208814704aa08bc0428e1b0ede1d8c855412182423494694813321e21a7425b41218822051c12a80850ede1d8c33d906b1aba4a14747411b801604342818e9319e6122c0998113018b031469641138826051c8c1904a821b140c36e87031d2633cc24580f9805e43ba077cdcb045232aa021c0130085038e8548c4e80871bfc021800b1bee1b7428e84ff0dfe101c064c00b06ee2872021c00b1bee37bc24580431bae038c6e54043a03a37bc24586ff01a232ac01780431bde122c06440cb8112313a064ccab1be637bc37f80d120ca34fc9428dbf014f08bc6e540a5880e00bc2db91dd2279028e28e8407062d01a61e3833516950116097804480470cfc0988f6080431d8c825401380260084011800b20b63a02011c02100260224634402180d2008c06580210bde09cc36e80130dfe002c6f0922511ae3dcc0509053156a028c0408393014a2d5c0ca837b07862cac18380c9149a029c64140c9810204dc6a440a3a59e0fcc83f84470cae402a034c0cb004203bc80e8c97199201a424980a2814b09cc12780a522922d5c52980c881df008400986ff001608a407786fb2292056c4848e3681df032c01085ef2339008e011802101964074675848b1992038e03580a28047032c010802300250326139824f24362c5a011c5ef0dba1bfc00580c902a208a471c84fb00461bf437a86930221032606480650242028c71b40c98bde1b7437f800b009a106c0648ffb229208a471c84fb0045032603285ef0dba04840518e390dfe002c20d804d1b1e049c55a91491de5028e2f7841102c9008607180210146008400980cb0192038c72980ff08360134203800b0d9e03bc6ca849b1ee63fec88491ff258a07a41f040ef9c56165420d80650822124c3ed88150b961e342aa8fe48043004c07c80130112315c00580e30042006a071c0ef1ca603bc06480cb0026038c0868e831c6e37940898de119cd044e0408113023604868e284931b4d046e2ca806b08220f9c3ce897d045a386a089d01d05b90436208901d214e3324675824b00d61654245811a81c7004c07780e31d0503be06480cb0dba004c026841b01de058c72a848b0b9e04062ca8e2a8087010c04040ef809a1b7437f800b23aa1bec51540c98026032407780a301f3022480e8c3c81df004c07780c88147028c66a40ef81f203bc04040ff88f2020207cc00b203a00843678cd5003a43c407ace2b01c308bc70740c98196004c07080c901ea39fc0408ce71bc242744d6897d0fd2411c71b40f581ea0326070901d19ce004c07082570192394c071cde5011200fa064cc230191038607180cb04ae1044009800b01ea03846778e8f0816378484e84fb1b5626b46b08069008903d6040801301df03a423c8de523c503a61198e3c81c7095c009901d01c633543dc8cee81c7004c8ec825700160324070c7b920b50326005801d1c7a03241178e1e81ab452484340cb8196004c005827320b63a1a065c0130016031472e40c9a14e097c12d83b3053201bc87281fb09e601247f4919903861ae40f040c5811231ba05dce57016708a471d40a5962e1a5c5824013a03a004a051cc7718b5027e005808d88163ef463740138026023411d844a811b1bfc286821d0021004e00986ff04ae0044707806399aa08bc715406184d6276a029cb830d2e2d2a009d01d00250116245869a8027002c0468bbf008a004c04f8cee802701140468ced001633cc36e86ff04e6095c0088cbd002600840408c83055233bc029843909fe1bfc031806101ee028c5948b2525ba066c5a940a389fe10e459484bd1649027e10b80f103163c547d2819d03ce4572046c00b0026008437f827304ae00448f1405f8102016e1198c5680b303c49258f8c80431bfc36791270766477c3488ffd16a5004e37f827304ae00440228013197a008402bd29300a30144040402199de004e02286ff04e6095c00880131c3a008402ad293051d008674b8013808a1bfc13982570022004c04080211c3614e43d685151f5201846ae8443055210e45914021805e0082021c6a30085014e34b91491f49004e022827304ae1bfc949801280a308b46644045987a1bfc1398257002200fe6298025845e315a011c5151705008609e86a31399004e00980210766002c7a9805680430ecc009800b00b5004e80e8012803b007472c4013802200fc00583b30b6e468c37a8eb716a5004603d80130022021a00cc64900b20bca008c0190072004c00580111ea6008402280f100461adc36792ab004a43f48054025804a0cca022c0110032008401c800b0046101c36786c900a2014c10885851ece0112029c013007d01460098543007d008e00880190042002c028402180a6008c1088edb1ffa0082011cf1d0045014e01c8543061a3d5c7908054808b27642dc85990ad900fe71e8cef0452396200ec5ef1d4100660098087003a017c01f80110d921b3c35b8013001609ac7a9808d18d6) (ReplayFast.packedGroup 6 0x357209ecda5024e39fa09bce1b024e361a092c023006a04940368131892a403a092ca07024a00d48df80230146110c0ff86c50a220edc3a986ed0eae41dc0059013086a052420b8c291d42132c33a889b08aa40c2092c035237e008c3628511076e1d4c005901301e206840a084e709d2132c82587610eda3a1c82e8d22810f1154227855b0ac20ef40be816080f315e41b94023806a008c72f8cd50a22021c0a68e55092a049404083b70d8e466c03c81210ea6193484d86e50262353c78390a5023d04c672d813111a9049609281370279053609c8127027b11d46a74087806a008c72f851119aa396c043813d092a3c4c1db86c7233601e409087530c9a426c37282471c1e04c478384cb1ca504f68098d191cba105472d85911caa04f472a8d4f086e404c72e8443029309ac14d8a6a827b418496f8d94810f13bc7294023806a404c09e8cf118f233d42888023028a33cc2f6825319ce105c0438495213605241db86c7233601e43a986e5047a32f409883ab0995021e67985910a22404c67580eb076e05345aa8086829b404c63c8cf3082a03c483081a1192e0504042830b0edd03ae16e90610691008e288901318f233c46738047082e051467985ed04a605341db8023092a1b1c8cd807921361d4c53680eb22420eac1f04023876e404c67985910a2233ac0118b5518f233cc12985ed010d008e8098c79082a03c48308c9703420c2c0a08022829b33c40a4c241010105162708ce6827f049409b8db120c2359a09ec2431c1504c61db906105721b32096c039019104360aa81a281d703c40d08a351546139c07540f5a0c208a46a4406184863a1201ac03521520182051c2291c6d01860308cd5014601846739319018b112c65e40a380c233ba043c44300d1018601a800b00c2028c72f8c011806395c0628e550f82021a062c48b09f23e8413f40a3814601849198041018a476420d88292352434c97281570ac2116440740c58476385a051c061006a002c043d05b1d05018601a808700c230046018e57014639543e08e588147396472987fb1a9e00dc07880c901e9018603080a308ee0ffc80740a584523452051c467045238ec01c82291c721fec6a48e3701e20322030c00b00c23a8469480b304a6144c20386c3232236ac80d876f0fa20292030c0b303fe119c0518911237d014e1028219077a01847ae80c50c6500d602980351cb5014e0298035021a316c63b8e550916037468c8413086a3f3c7078e2b20c6164c3e741299ca64c6472c412187d20fd4422411b8cd60f7a086c03501f3474466a40df813242b406f40eb88d62a7206ace0b19e103461158d148193084492840c58ab6160a01ac035138a31b474293191d3d00d601a822b18ad01a61358b08806b03140348fcf1f7a0fa4265889b19c200d2062c0691f9e337a05dc75707021d3203cc5130d8e01e2051c7fb1ac1000e00184b880fb039c6254069848608ac66440618dce1d52029ce9701ba3a6463480531a4e3a6c72b82530bda0182029d08d1d01008e3b7905c80431bfc00580130042008c0218e9b1be2395c2f7839700a601a404083c7151a3bec0968d5e80a737c4068851b1d1a42746af812f1545010e0118021017633b2011c0210086008467680530042004c6f88ced1836008c37f807d01b636a46af809f812a041a03ec27304ae028a011c0210046010e8548c688047004c37f80d10042008c7468ced0086014e04082331c75010e0228d5f00863a5a022c13321563ba42674043a50a4ae2011c0131be200860108023080e01f2011c0230042010c00986ff013e1b74022805301020f1c19a84070dfe002c1bb8b570bde134a029c3d722ad011600980430042008c04f86dd080e1bfc0058377008a0f1c19a8be31521011620886dd0a06449c2c7805308221b742818065008a20ea04fc00b19e6002c72e809f1b5e30ac61486ff237e028e20386cf07e6449c2db814d0cae403204fd1f30f1e4352011c021080e01f401080130086002c03480810046101c37f86dd0a061474064402399e6008c06240698dfe028a029cbbf192e036c7a78c82808b124c0a2898a8043010c28180130dfe002c28d802101020e540228069078e246404f81350d46014c4be8b4f08161fc47a9879316a24bc436e86490da60a746d18d2d08363a1a04fce930bde3952029c3950a061bfc24586a3169e3d4c5a886dd01f233ca022c0430042004c37f851b008a1bfc005840b06ee020428192bd0816002c83a8e41045a388a022c04300420204022805300d70224633405399d604c4692904b0f1e0cfa022c04508221b74281848b026a1a8c4be84b70fd21fc43f0876b09b6051c0908135209631e2022c50300163a4c679848b026a1a8c13e402180261bfc28d80430a06002c035809f0dba1044010840b213a0ddc5c1895f0bde39540228d4e8043010c00986ff0a3601ac005809f0dba140c0108053072e395466a81131c55008637f851b013e104436e85030bde395466a848b0266002c01087f509ae136c22681411bce293a04fc50300163a4c72e848b072e027c679813301f24194855869d1aca1d9c3c891f308e236bc0a091dd1e3d027e245800b1856102c84e8d65025e3f6412e87e90a623b1c2db85b920aa1b2c6d780eb22e62a22035c0130dfe146c0218503001601ac06a86dd1d26)))) (q (q (q (ReplayFast.packedGroup 6 0x55e1168c5681930324626411d9a8e05a46c340c9a2ee3c24082403d99d600f461e8087197a112c66a403d987a05846778c79082a2eec5df8217023a465401c8cf10b2200f467380c9008e1be40768cc902de095400382b9228644042a2853d02ad00f6677919519e200e410b8c79082a05ec2e08c8319ce03240238cc904aa08d40408169192e47ec07e815325323bd401e9261219905a60a181050daa021208ec16119de31e45df8cbd023a05a42ff8cc9045a036c040411d997a10545dd8bbf190605a420385ff199208b404086cf224e49e48cc91dd08060b2467384cb089a1094227917f098233b464b84f70f09001e040817b192e2f8c0a18315000e021205ac6cf080e0ed4833811d016905be2b3890723de06a4887416182c2015c0b78def1cfe05c40078c6682e30dc4633416f99d6015e02b8cab18ee313a02bcd9300ad058e62d816318a5015e0b08c3d001e339c98c8cbd00ae339c98c8169975e32f20b2c76d0536020a0b1c22518ad05867478cef18ee31aa0afc00f1bad056e2b68587068216220acc6011b39007e00f848682af0ae4310843082ab105c77a83bb07b5037e03880de821b10ec0864153841202241d791c70ade4a6a0a8c2df227100561d9931101e2057c00a8ff0829f050c91a4015802a0e620a6c14d07f2105c57081b722360bba0a6c04707b6442c88d8f46829704c428a4149884e09b209fc22918b1033e86a8143019d04f636785ff23320f6a09bc167105104c608e86c50c02154498d4109801609c2003c76f0f021e6c0038108802317fc8e486c30021049e0a58c6a824b496463640ab8cd202aa05cc0b90a8104862ff85130f820efc91e411b8cda046a08ec6fd1bce1b141b040b58d8a180405a8364814345e484a80a10442031c19092c281770ae48e0810321ae4cb47fc831d0d960d8a04ec111021e0c7404e80ba821b02540188491023a09742d08dd3030a3c32081c2b90541036615c89a91e3e414488080d905d103e67d5844281d7105c44d80470a91004e09a84fd002503a611f824119e103061bd837f235d004e0a387712239003e00990a9001e396c7e780bd9c1e08c47154013801e004c66a8e531c564c6407040a98922049c8578fb680c308440634053a3a2396a009ce59001f004c63b800f00c2014c0754061801e004c63b8cee807b011c44d9255074e3e2a011c23f1989003e03080eb0026028c98c8047001e00f401186070d86101c07480810242211405e81e480c3004c005800f00c2423401185130182466c1db86c70151030663b80c080c3002c03040eb802631dc23380c4815310640238a3d113602a489185531a1a0eaa067cecb20b9030640f8e2f139102b685480dc80d3145450240139f5a004c0348fa10dfe404c28a87ad088603545024069801e004c37f802300d233ac63c80ad0182002c26a854304d610d407c83fb08862752060c069001e004c37f80230c12423467340ad818a01a60ff806908ce003c00986ff004602b4005826b0a860844114823f039248fc04082a71ffa0fec22189b3161612140ed40ad80160a6c696800b05360934720406d845e38da034c00f00261bfc0118609211a0182011c60d0016182a009c023002633d400785fd19e2339c11e93191979004e011800f0452090c0098e3e80c714c43ec4023809e33ba00ec0ad2455004e2fe806c801f01a406080230026003c63b918d09a60202007c0c12152003c060802300d2002c66a80cf003a018c98c8e0e80c701a403140cf8182008c00980691caa05340078435008e2a547c7844280d3003c02380c10046004c20b80bd2026002c37f80690bde033c203918d0a1e1254135829b11ea0da4136859904a2113c0758039151e0a32075c4570101033e06090a9019e03ac00780cf263233ba07cc08101eb089c66440eb8182008c37f82291c7a27a410884b0819f008c06080132026033c689823b18f1033e062800f004603040098417099608a471c8069001e03040118013008e404c12985ef0016141421a826b16122c3c2d29201019d01a603480c10016003c0238ecd1d4101a6060800b1c4642a4005823b19e5003e72980230182004c034918d010231dc0074069818201a403d80a319cd01a606080230026002c80980f51a463a1c2f7825301d6110c73f843500d103ae8308ce701d639fc3b3879d1b4a049c24884350a0a12d207ad0a9018103ae825823b026d033e37f8515019e105c26f83da81833eb406080f91cb5035621a89ba81833eb406a8243047a32f4043ccef00a700e41088f6719cd00d61ed910b043d008e7d680350046014c72f85111806300472984171cb2132c043889a817748240634053804600d407a8cf500a604c407586c50a220edc3a986ed0eae002c679901318f2094c5df8bbb0176030467340bb99d6110c13584ae80a700d407a8cf5004604c401a80f519ea008c675800b19e6404c63c8253086a339c029844320bd014e20b80470a222efc5dd803701e233bc265925104ca226c22a844f0f4e15e402986bd017503d60118035024a03d48c684950102403c09f40f5824a008c01a81031d2a04e409380f51b61040e07586c50a220edc3a986ed0eae040c83b813d021a047c0a480c1882e00dc07881a102b2394489780c10c9a277a086c3b70a22043209ec511076e043409e414988d2) (ReplayFast.packedGroup 6 0xc0128011082a17047478c231c7a3a0c12a8233046e011c0408e9f016a40dc75180e50a1600fc6d583f301be053201fc1431c96053a016c069000600fc00180252396025c022802d010e04cc283906b045e1d9c71f879d0bfe48fc25687d8808b000c01291cb012e386c7038e210a0e16542ff80011b0e044c70b8e1d01d601146a34097a2a2000a043ce1b045e38e203bc12b0da101b6002810680d3000c8e5803f00060094008807f042e01a4036822f00ee38fc0438d49006e494404b8e3b1036363c483919323dd025e10b803724a20394023811b04e6095c07581551b1e390c86a850b0ece1e440a74087825610e412287d9010214c493c4077848e000a036c06900da000a034c27304ae000c012841517de381c12a8e17008e453c71085ff0466020493c9127027a036c29d859b01860fcc08e4053a4fe17842d5402580d2000c039807f004a00446f980531b964a1400d406980a6000c039807f004a00446278df3041217fc8f640538006004447c40338886261a003c443189603ec03e812f086a28ca001c0031f9e00ca001c033002210546558c3d0412014c0018c8319de17fc9428cc90b2a09540eb8006800700cc029807f007a00446558507086a039c0978cef25ae4724153869d0005014e0198c3d041200e403f803d002232ac283843509522efc1398257082a33c42c88051192e01c467780530132339c02390ad199208d40408103228615147fc405399de33c42c88033187a01fc01e8435002232ac20a80670b82320c0978e6f19da339c023812d082e132c6648ef501ae08d407e8153010100ce0198fcb00a5017e1188c5680a700cc0088053095210d4221805f1f5a312c07d807d025e28ca02fc0111f5a313a029c03300a601fc042806906e239fa019c053082a019c03f8025007a32f461e8507086a00cc5d38cf10bfe33242ca8051192e01dc6768147096620cc673869d089a017a03bc0eb19cd00ce10b8cbd00fe00f421a84a9004a141c5dc8bbd00221054641844301ce04bc5d38cf10bfe339c0238077199209540648ced082e3bd42aa8087034e1654097803307aa15f43ba87d70faa123c24682ab102a1d64291879d0ff217342e88223097221041ba8703228d021e298931b0b1a16dc28f8ef7147d01de04082a914660b04539405380a631aa034c07f010a319a029cfad19dd014668e883c8023014c0088042803b3f547dd401180a205ec03f805300e60094008801d00ce025c634843509f2315c2ca82330966042404040518b82105400e80510022014c0bd807f00e60094254844300ce01dc27c843500d2312c62b81390b2a39ba034c435095208240ac806880ef31a40dc8e9680a7014c0078051187a01ec007816280a701440bd807f0b8240740128c3d037233ba008c17b02c2014c0b7805318ce09cc12b805102f601fc0b08073004a014c00e801080a7003c0bd807f02c201cc01285c102964932008c01118d501460288fcf00a60144636817b00e6058421a801d18d2122c0538c5280a73eb4028c05304e6003c0288c3c8053049461e401d810e40740988c6d02f6021c0398161026201dc7e5800d0052312c8bd801d1899021e0bd807f010e04c407b817b00fe0094098825700a605a462d854304164b5c2ff8c631c9e49dc2c3927b20e249bc1ed8ffd060615849214169826231aa029c17b00fe021c098812500a504c60bd807f1f5a021c01281310b82052e007925924ae06e47424131804a493400740979eb2003a00ec591086a105403384910246025404b87b30ef61fa400e4087810e30f2084c69d23c1021e043802481e3358c1218d4e8193428482387e8814f1054033859102d1009e13589d6804b029c0648027004a042202cce5504863a4202bcc5b00a3090c63640258192009c02b805100b2009401b831880a33a0c7d48c62802b0ecc01b801502964902013c121007a032402b8027187a2eec5df841500ce170401b80f100a20ecc00a929119da1454245813119e2164421a81698fbe418a064c057004e32f42848c5317da2fbc2e0803701e205a41d980152522145409880c882d302041198e0680af015c053cdbf014e32aa02fd1990995015e02f8057001e314c084c22f001e315a02bc05f00ae05a41178c5700aa04220b4cc5301924a4c8f1405f80ae009c02f8121801e30f202fc03d187a320c21b8cbd174e33c494983490102110c15485ff042a4aec5394057a39633ba013c02702d236fa013c4a900ae009c021c00f02dd009e0b880270952015c139825702e617fc0908fa918e2010c8c6805e82e73ea409241719be6009c02cc05918d505be62d80f78452315a013c027095200fc02b40278952015c013815f001e1872013c0f7004e12a402b816f00aa029a0b7c0f70952042402b41698952029c02b4109845e496471f40f7804e12a402b80c90bfe12a402b8dbf1bf6478a064d2591c41009e63584a900ae009c0078ddd0452373a013c27304ae03dc0b480c907e641fc6f983f30d9e126c1d99109004e477c416865b02120b4416340f782d203246f986cf080e0ecc8ef83610f3e4ac40ce80f71a363c6c2d540c98952032402b41699c3e12a414780568193496474f408582c200f463b80c91ee2003475e906902820c4c6298c57082a165412a81a71d8a0212064cefb18a6312c064901d18d9)) (q (ReplayFast.packedGroup 6 0x3a4c03b80d52156039c283848103b63a1c3b28767091e132c3f187910f3a11340c9801f09710116022803f000233cc1198e40808b00fc003800100fe011402b8e71093640ac828803701320fdc0388c2b01020fcc9388fd7087a3dd4319890d24fd015e1fb8407008f00046798d6510d63a1c8ba8e9a808b126c0038407007e01c4000807f04da01140668e7118561782022c03f000e000467980811aca455c083886b1d0e024c74d804724ce3af201fc00b000d00962838009886a02a2003c0250012001c63b803d800231ba012c0090007000c012402780be314a004c007004631dc6358f7100121f3463140238006051461e40078006001c7d68003004600960008cf28047000c0a2800798ce30f47e58006802708d462b40038002000c7528e851d3e423463640119a9e027c6ca40059aca027c6d74003a48e004400280010005004611b8e36800b423492d4003846e3902000c001000a004c00180111bae01ec6e582251b7d004e00080030022375c0bf8dca800b0014001801101dd001600180010022375a001c02300e6001412980130006000400885c100fe009c22180251ab9008e002801300fe00f402b822900063522002c01300fe001401e80230002009c8548c5c804f004c03f803d004601ec04240058006000420a807f1a9e19ec0838761000a0592009c07f000210d400184a908861704135829b13a9000e011909d00fe009c001803d0452033c6c7802700fe000c01e8229004600448df8e7124e202640388e3918ae2fd424d83f3006e3f5c8159051087a18cc7ba890d00a5000e01f8013004e141c21a80030952008c61e8bbf1776325c05d80c4807f009c2838435000608a485581330ec21d9c3b6879d20ba38340a084891e3e363a009c0270a0e10d40018013192e141c21a8003045208fc6c64013804e46fc12980010022170403f8c3d177e2eec0408391002633b413589d301820f041828e76804f000403f8027007e00f402280590b8201fc6ca8e2b023209547d9405981323f5c01b8c011806395424d90511c563dd411780df1c1d011603f803f007a000407f403f886a141c013800119aa3f440548e591cae394c6ca802da63203aa013c00118b5008e03f802300e600b4013804504a6000400885c100fe00fc2218059004a35b202cc027007e4a8c221804504a600042e0807f04d629ac0978d62807f009c7488023004e01140008507086a000c01f80591b5a018c1a2808080c7094c2e0807f002604d474c84a104d603e45354059804e00044e7403f804e31b2011c027008a01fc01f84a9007a08a40118d4b00af016433d4023808a01fc01f84a9007a033c114802700ae3644114849b1b82008c62c8bfb01b1015e022807f007e12a4337803c807f009c022807f00ae00fc01e8d6d080a412c02cc1070ec20014983403f804e015c221804504a6000400885c100fe00fc0128c8880af009c022807f00ae00f41148e4680af009c0228507086a000c02b8c9f0452364202bc05900ae004403f809900c6020415c8103238249c48fb8fd70942128c58e8e7124fa4cb431980ed0ca60ba418e916902ee0d7a031c0e900890166000880280af009c022813f188500b625484090109009607384390049009e0138045047a00b2028c0fb00fa261a016cfcf0456381a013c04500fe009c25482430079009e000807f00a2009c03f85c1002200040228253007e00b4641403f808a000401f80f0804f000403f802700a3016401e40278002015c0088591008a094c20a85c100fe141c21a824100a202040138243192d009e01385170942040c401405780ae30f2022c0011cb6000462d8129000202f200fc347003d00b6073802c807f00ac84c87610eca1db43bb87451dbd00b62548437088600964ea8987253e09bc16f82cf01f9000e0a1883d0ee64172000c001004a00b4635820b000631b480f8126800700049238002804b000c0128001005a319c85581330a0e10d43b387d918d61e7425c869d239216a463640198a16141c74a4001805a082401c8003004a00fc0998507008a0004031925100ce150c8e485ff24ee006485b873d0f2a0a440408ff70b39019e00180250266105471f84352156095411987d90ec20204298876d2286020c0368d6280c70114000820900721704742854325ae45345e181ab02b500060018025007e141c09984a9041200e403985c10b46164411b840d0002363c71b923f215649447e887d90ece039471d8531229a1e442509175018e063c2969186808b000c012803f0266170471e8e83022610d474b87d9082e442c32f403f841200e40018045007e38e411982371cfe020474892510a8647242ff931b231d00fe0018025008a082401c8011082a17048ca80671d0a38fc613804724a2095411980e5010201a4753850b007e36b406f91fb1ac603f4095843900c6471a034c209007249440239195184e09cc0f5807f02aa498474c929902a2206c07e80df1b59019e0018025008a09cc0f582090072004420a85c10b2208dc5fa8e37008e494407280691c86142c124808100ce04640958d8f01be3522033c04717ea00e4033904b0ec21d9c3d987910912053c0c78d8f0282051c038809d1c76042c0504069841200e4928804717ea09cc0f5807f02aa38ec40d8d8f0492020493080df23f64a6407e40458072) (ReplayFast.packedGroup 6 0x1254824826c801300040118037003600547d680190112003c05f80e500064b4c6e58e411992363c86a81190ece1e4486d8e431aa638ec20880088047000400c8003019a4b4a00dc0150046006200acfad00320224018805102be335472e92d30b2a015c72b841100360fcc6ca86c11a9e0054070401b803202240288fad0036335202bc019011201447d68cd5003601560188495003246e4969405184523eb46778fad044a32f4018801925a6150c11385ab0101013e01880478032010e00592d2807f4c5c00c4031800200640448006805b00b4655811f1a7d00b60168c97022e320a016c11f023234d200cc001003200b463c80a51a310066000802d18f200c400c403d8dba10442818f4e80630004924402d80023f3c68990a91a5608c468a4027804e3a4a015d04d1d79008e0448e2a802f00040158c6d188e03746338c57005a312c01e80170b421f543ce8023189e04347ec8c4d18d204dc9644023800200c421d8c471bc2313411a922b010213dc01140178002311c01580dd18da14c429a801718d500f60008c47007700cc06e402d800200ac62380dd1f9600ca00bcc53002e000a015c0010016000a013c0271caa000463380891a49009e00082730b82001a012c62d0c3214fc7674023824602541d981a3034a0504072877e803b08fc23c4015880e0f4c36788ca802700ac09c8ff2801314048258dcd0ec21f8423784d8800700240018fad188d0026001801318f2000c0048d248027000c63c80131a5608dc68a40138026000c63c8007179e2f4462380150176006609d8d14802b31e46238081002a082469485ff03ad00561228d128027000c6928c79000e342400a8d03008e344492c8d2b0026311c9498d288027004c63c4015800634240038d25004a344492c8d2b0006001c5e78bd10032005462340198006004e04082331a29001e00380031a32349421a80190886004c00e90a901a234aa00ec0511a21006600180071a324274695823d1f9e344a009c00f188d001e0018013000e348a009c0031a4a31e4004cd03027210dc2218996800f000c6928c79086a00bc623800f1a22141c099801d001234a4693802d1a11000e003806b000e000c9648089007605ec7e580fb00fa141c026841b25ca476413982570026110c06a80270102006463585170c0605ac101926c8027008c044801318d900ee7e580cb1052050402680891bc23ebc6258c4d18d213e484f40238112318c84b803b01aa110c006840b04e6095c04491d9004605ec283807d01f6009c63580190172145a011c0890046313a001c00700064b22013c44301aa28fa001c003011230f2001c003004e04dc0448c4f026631bc0328c69091600f2001c089187a009c0018089189e31342488480807b10440218c568067022461e8089248e31b2013c0890052008e1398257011231ac63185ff0f71007e02d8c3c800f001c00f80ad18cd006600c851f147d007e67581ff1ca9001e00f80dd000e008c6a78027215233546eb812f1806300472e8443008e365471585950192395c250918520960f8c72c8e530ed2205401f4027800e316a011c0071cba375c84e8cd50266019421a80251b2a233c72b8411020239ba003c027007a00cc011804f215233cc8548c83008e325c0978cc900aa059c2508cef1906011c64b8225197a001c0874055990633240648cec809f0354221850701f601f451f8c6b0a3e1b142fe90f114820a141418279147628dc10d8a38808f04bc08290411a41009e01382291c81009e0278023007a461424580270166107c0798489008a01bc0238039000e08442a18bc323621e5481d851f236613c482b80aa808f00cc01e8133230a122c01380b301e6124424483e507c60114221848300ea1da440a87bd014600fe020835720ae092c0b390eb235215542b0855b0b9a174490d826923fe17ac36d82cf022a149407e833900f2147a013c03d026600cc013403d8c3a00f2019c023006600fc84e8047018a0ae44f48cee808f011401b806f0082176423382b9017627a428380091b5501168ec8c14807f00cc84e8c3d0266141c0178435001200746318c4d026e31a2019d09d01dd008e06e8023007e33542058fbd0065010e2ca87ea807f008c01f8043006642a40408391026a320c21b80e7088628cc02e8a86806700fc02180fb00fa03540194043808642a4021802319ce00dc8e740438046427461e403f804600f60718caa804f03ec4c2807d189d008e04091bf08f1007e06e8043203a0482003c54300c10016855861c800704cc0fc4001803e00040038003000a008c711800f215233cc02a8ea08047003c0dc8ea08007001c0008c6f1f5a000a00fc0070079000e00180078016007c0038c6c803f008c7e78fad004d001e7d68022800b00040028df7000e001462740079bda001600f8007213a001200fc045007e007c00380011b5e33cc0a1811920961d9c3c8879d1a423a4c20384951c8208cc04086cf1aee419c26484f71d5210cc0c887d9072e14c472e92791d41011601f801f000e00040228cf31b5e206c74d4005807e001c002804580020232002c03f003e00040028cf2803f00fc01e8007215200fc01e801f07ee0fa401f8045008d007e00f8045808a00fc0008cf31d2604cc0178435003a3a1c750802d1d35007e01f8045000e168c0008cf31aca))) (q (q (ReplayFast.packedGroup 5 0x107c0b58fa70019006600882010001004e009815d0a223fac7d7804d0096012422d8631077a39b2009c51102ba318400940118022004e8098016802324bc03782cb01b9003e6388003001237e2006c6f702da0032004c009001d00361c5808e8013022400c4003801a00640218003001a0064004808100020044969915709ee004c09580e72096041c3b380930f2200aa009c00d0032000c0448013136500460bd800300e6004c016800d00320224008801f13650046001800d0026004200fd04b0eca1ddc08287bc8023006404480108007003400f800118ee339c006801925a6022400f80010026010400180090102106c44d90d31e0e1094664865b0046126c8ab89990122022c0884023801a006420d92d3011233540378041044a32f401c89e90069004e00680190012020400980430032010401b80030112000477d8bbf19aa4b4c06286cf087a10fc03785d905723b3c06d802306ca1d2c0d74013801a0024040817b006e0064020808900064b4c00580010d9e004c15c89a906c60d941bd83c9008a036c3a580228027004c601823b17dd004e0058001080e10f421f806f0bb2403402980db0026008c28e874b0a8202bc2a782b526422432011c407087e01bc2ec80530d9e455c26384991ec6243405b83d0803f011c006c017000e003400f8d930065007e003800d01b9007662b822518b50036006901d18b6005607b8c3c801b315c00a8c53001a007400a80072592013420d8017080e01bc5ce80090102008c32b801f0292111a011c01724f231aa00fc59b0b32195c061813d0a9d00760048081002e101c367801d18e20fbc894401d802a314c62b801d001b3f2c006401d802e101c00480810d9e45fc626800b18de312c01e8f4b18d1005600b800901024b346354009802a001c00e80170012314c204803a803b00540048c53002e101c83a801e803708cc61e40158012006c01f80190112005200dc019011207b200ac01d01ea3352004c009009e005a004c15718ee0022009c06f0675002600c8089001100361178c3c80130cbc713823919a9001600c80068007006402180048003000400140078002311a002c0151f5a332400d91bf002a0064044800f1b960064044800f0046001c01380090036005402080050eca1d9c3bb879d1b1e35247ec8e3b02ce0d5c2508ed702220034049831d0026371c719402380324b4c004801507e6363a004c007002a015401190d50ec23b1c6a490551c75001e0008019011200240034023803202240078dca8013006496980090136024c011804100de00dc2ec80151f5a0224007840700de372c5fa8cc91b1e00bc4108e3b083e) (ReplayFast.packedGroup 2 0x40408007003500060048017173e2e7462986cf004a0004807919b1ec6195c8de4001802e002462986cf00160014000800f1bce003462d8de50766034c058400d800e0052004c01d18d617fc0018c4f00022e7400b802106d6003a003cd93002d00060008009000d00068748011000200643d780130022)) (q (ReplayFast.packedGroup 1 0x1467340018002000c003815e800b001c82d80048013001406e8007800a0224000c005000e000406e40078002001c01440018002000c627400198ae) (ReplayFast.packedGroup 0 0x4800b000a000480e80a30016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27693 : (runProg 6 (evenMask 217) (s27693,get4 s27693 0) p27693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h78 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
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
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z4858 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1902 101),(R (R Z6462 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2900,(R Z7483 u52 52),Z2900,Z2900⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4042 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u22 Z1212 22),(R Z5134 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6906,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3105,(R (R (R Z7771 u35 35) u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u108 108),Z4456,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),Z5417,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),(R Z7031 u52 52),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3265⟩,⟨⟨Z781,Z4730,Z781,Z781⟩,⟨(R u91 Z1586 91),Z5848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2691,(R Z7303 u52 52),Z2691,Z2691⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1044 22),(R (R Z4892 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u101 Z2000 101),(R (R (R Z6615 u40 40) u52 52) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),(R (R Z7543 u40 40) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5172 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6931,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R (R (R Z7813 u40 40) u52 52) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z677,Z4538,Z677,Z677⟩,⟨Z1483,Z5601,Z1483,Z1483⟩,⟨(R u57 Z2490 57),(R (R Z7120 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3281⟩,⟨⟨(R Z826 u78 78),(R (R (R Z4764 u8 8) u72 72) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1632,(R Z6008 u4 4),Z1632,Z1632⟩,⟨(R Z2748 u85 85),(R Z7349 u52 52),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1110 22),Z5025,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6727 u4 4) u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7610 u40 40) u85 85) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4184 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1354,Z5205,Z1354,Z1354⟩,⟨Z2376,Z6956,Z2376,Z2376⟩,Z3197⟩,⟨⟨Z724,Z4614,Z724,Z724⟩,⟨Z1510,Z5705,Z1510,Z1510⟩,⟨Z2578,Z7196,Z2578,Z2578⟩,Z3305⟩,⟨⟨Z924,(R (R Z4787 u8 8) u72 72),Z924,Z924⟩,⟨Z1653,Z6078,Z1653,Z1653⟩,⟨Z2806,Z7405,Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4004 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1183,(R Z5084 u78 78),Z1183,Z1183⟩,⟨(R u44 Z2224 44),(R (R (R Z6831 u4 4) u40 40) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7673,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4286,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),Z5372,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R (R Z6984 u40 40) u104 104),Z2415,Z2415⟩,Z3234⟩,⟨⟨Z761,Z4670,Z761,Z761⟩,⟨(R (R Z1550 u78 78) u86 86),Z5792,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2630,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2630,Z2630⟩,Z3372⟩,⟨⟨(R u91 Z971 91),(R (R Z4825 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z6276,Z1817,Z1817⟩,⟨Z2854,Z7432,Z2854,Z2854⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R (R Z4871 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1940 101),Z6488,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2909 u104 104),(R Z7495 u85 85),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4050 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1232,(R Z5141 u78 78),Z1232,Z1232⟩,⟨Z2276,Z6914,Z2276,Z2276⟩,⟨(R u121 Z3132 121),(R (R (R Z7775 u35 35) u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z639,Z4486,Z639,Z639⟩,⟨(R u91 Z1427 91),Z5555,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R (R Z7060 u40 40) u104 104),Z2451,Z2451⟩,Z3269⟩,⟨⟨Z789,(R (R Z4744 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1596 91),Z5852,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2697 u100 100),Z7317,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u22 Z1098 22),(R (R Z4899 u8 8) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u121 Z2100 121),(R (R Z6622 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R (R Z7569 u35 35) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z472,(R Z4126 u78 78),Z472,Z472⟩,⟨Z1324,(R Z5177 u78 78),Z1324,Z1324⟩,⟨Z2329,Z6935,Z2329,Z2329⟩,⟨Z3181,(R (R Z7817 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z681,Z4546,Z681,Z681⟩,⟨Z1496,Z5637,Z1496,Z1496⟩,⟨(R u121 Z2525 121),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3291⟩,⟨⟨(R u65 Z859 65),(R (R Z4768 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨(R u22 Z2771 22),(R (R Z7372 u40 40) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3976 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1115 22),Z5038,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2168 u98 98),(R Z6752 u4 4),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2973 121),(R (R Z7629 u52 52) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨(R u27 Z1364 27),Z5283,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2380 u78 78),(R (R (R Z6963 u40 40) u85 85) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3201⟩,⟨⟨Z739,Z4628,Z739,Z739⟩,⟨(R u22 Z1514 22),Z5722,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2588 u98 98),(R (R (R Z7219 u40 40) u85 85) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3309⟩,⟨⟨(R Z931 u86 86),(R (R Z4793 u8 8) u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1657,Z6090,Z1657,Z1657⟩,⟨Z2824,(R Z7412 u85 85),Z2824,Z2824⟩,Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4016 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1196 u85 85),(R Z5104 u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),(R (R (R Z6858 u4 4) u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7678 u52 52),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4308,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1393 91),Z5386,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2428,(R (R Z7005 u35 35) u52 52),Z2428,Z2428⟩,Z3245⟩,⟨⟨Z766,Z4688,Z766,Z766⟩,⟨(R u27 Z1554 27),Z5808,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2642,Z7278,Z2642,Z2642⟩,Z3378⟩,⟨⟨(R u91 Z980 91),(R (R Z4838 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),Z6332,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,(R Z7440 u52 52),Z2858,Z2858⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R (R Z4876 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1972 37),(R Z6520 u52 52),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2923 57),Z7506,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z352,Z4072,Z352,Z352⟩,⟨(R Z1249 u86 86),(R Z5147 u78 78),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u37 Z2285 37),(R Z6919 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),(R (R Z7805 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4506,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1446,Z5569,Z1446,Z1446⟩,⟨Z2471,(R (R Z7074 u40 40) u104 104),Z2471,Z2471⟩,Z3273⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,Z5869,Z1620,Z1620⟩,⟨(R u37 Z2703 37),(R Z7329 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3873,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u22 Z1102 22),(R (R Z4903 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2112,Z6684,Z2112,Z2112⟩,⟨(R u121 Z2944 121),(R Z7576 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z485,(R Z4154 u78 78),Z485,Z485⟩,⟨Z1331,(R Z5187 u78 78),Z1331,Z1331⟩,⟨Z2348,(R Z6942 u52 52),Z2348,Z2348⟩,Z3186⟩,⟨⟨Z685,Z4592,Z685,Z685⟩,⟨Z1501,Z5677,Z1501,Z1501⟩,⟨Z2541,Z7177,Z2541,Z2541⟩,Z3297⟩,⟨⟨Z883,(R (R Z4776 u8 8) u72 72),Z883,Z883⟩,⟨Z1644,Z6054,Z1644,Z1644⟩,⟨Z2793,(R (R Z7376 u40 40) u104 104),Z2793,Z2793⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3984 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z5066 u78 78),Z1154,Z1154⟩,⟨Z2209,(R (R Z6797 u4 4) u35 35),Z2209,Z2209⟩,⟨(R u121 Z2977 121),Z7640,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z5308,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z6971,Z2389,Z2389⟩,Z3206⟩,⟨⟨Z752,Z4648,Z752,Z752⟩,⟨(R u22 Z1518 22),Z5737,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2592 u98 98),Z7232,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3313⟩,⟨⟨(R Z935 u86 86),(R (R Z4814 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6140 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2832,(R Z7420 u85 85),Z2832,Z2832⟩,Z3633⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4024 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),(R Z5116 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2233 44),(R (R (R Z6862 u4 4) u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3074 u52 52),(R (R Z7707 u40 40) u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z602,Z4400,Z602,Z602⟩,⟨(R u27 Z1398 27),Z5390,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R (R Z7013 u40 40) u104 104),Z2432,Z2432⟩,Z3252⟩,⟨⟨Z772,Z4710,Z772,Z772⟩,⟨(R u27 Z1564 27),Z5813,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2675,(R Z7289 u52 52),Z2675,Z2675⟩,Z3386⟩,⟨⟨(R Z1011 u52 52),(R (R Z4845 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1893 101),(R Z6406 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2881 u52 52),(R (R Z7463 u40 40) u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,(R (R Z4886 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1996 101),(R (R Z6610 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R Z7537 u35 35),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5163 u78 78),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u101 Z2310 101),Z6926,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R (R Z7809 u40 40) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z673,Z4526,Z673,Z673⟩,⟨Z1469,Z5584,Z1469,Z1469⟩,⟨(R Z2484 u108 108),(R (R Z7110 u40 40) u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3277⟩,⟨⟨Z813,(R (R (R Z4760 u8 8) u72 72) u78 78),Z813,Z813⟩,⟨Z1627,(R Z5968 u4 4),Z1627,Z1627⟩,⟨(R u101 Z2732 101),Z7338,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1106 22),Z4970,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6708,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2948 57),(R (R (R Z7606 u40 40) u85 85) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z499,(R Z4176 u78 78),Z499,Z499⟩,⟨Z1350,(R Z5191 u78 78),Z1350,Z1350⟩,⟨(R Z2355 u38 38),(R Z6946 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3193⟩,⟨⟨Z689,Z4604,Z689,Z689⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨(R Z2563 u52 52),Z7187,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3301⟩,⟨⟨(R u22 Z901 22),(R (R Z4781 u8 8) u72 72),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1649,(R (R Z6069 u40 40) u104 104),Z1649,Z1649⟩,⟨(R Z2802 u86 86),(R Z7392 u52 52),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3591⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3996 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1170,(R Z5077 u78 78),Z1170,Z1170⟩,⟨(R Z2219 u108 108),(R (R Z6815 u4 4) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7663 u40 40) u52 52) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4258,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),Z5354,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6977,Z2404,Z2404⟩,Z3210⟩,⟨⟨Z757,Z4664,Z757,Z757⟩,⟨Z1539,Z5750,Z1539,Z1539⟩,⟨Z2621,Z7245,Z2621,Z2621⟩,Z3326⟩,⟨⟨(R u27 Z954 27),(R (R Z4820 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1812 u100 100),Z6252,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2840,Z7428,Z2840,Z2840⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4034 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u22 Z1205 22),(R Z5127 u78 78),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6893 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z3100,(R (R Z7711 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z612,Z4416,Z612,Z612⟩,⟨(R u27 Z1403 27),Z5401,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2436 44),(R Z7023 u52 52),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨Z776,Z4722,Z776,Z776⟩,⟨(R u27 Z1572 27),Z5820,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2682,Z7296,Z2682,Z2682⟩,Z3417⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R (R Z4852 u8 8) u72 72),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1897 101),(R Z6438 u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2890,(R (R Z7467 u40 40) u104 104),Z2890,Z2890⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,(R (R Z4868 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1903 101),(R (R Z6464 u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2903,(R Z7485 u52 52),Z2903,Z2903⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4044 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u22 Z1214 22),(R Z5135 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u44 Z2242 44),(R (R Z6909 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3106 57),(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4460,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),Z5530,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,(R (R Z7045 u40 40) u104 104),Z2445,Z2445⟩,Z3266⟩,⟨⟨Z783,Z4732,Z783,Z783⟩,⟨(R u91 Z1590 91),Z5849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2694 u100 100),Z7304,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1068,(R (R Z4895 u8 8) u72 72),Z1068,Z1068⟩,⟨(R Z2009 u104 104),(R (R (R Z6616 u40 40) u52 52) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2937 121),(R (R Z7544 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5174 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6932,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R (R (R Z7814 u40 40) u52 52) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z678,Z4540,Z678,Z678⟩,⟨Z1489,Z5618,Z1489,Z1489⟩,⟨(R Z2511 u33 33),(R (R (R Z7137 u35 35) u40 40) u104 104),(R Z2511 u33 33),(R Z2511 u33 33)⟩,Z3282⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R (R Z4765 u8 8) u72 72) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1634,(R (R Z6016 u4 4) u52 52),Z1634,Z1634⟩,⟨Z2753,Z7350,Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1111 22),Z5026,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6728 u4 4),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z7611 u40 40) u85 85) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,(R Z4188 u78 78),Z509,Z509⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨(R Z2377 u78 78),(R Z6959 u85 85),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3198⟩,⟨⟨Z726,Z4616,Z726,Z726⟩,⟨(R u22 Z1511 22),Z5706,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2580,(R Z7198 u52 52),Z2580,Z2580⟩,Z3306⟩,⟨⟨Z925,(R (R Z4788 u8 8) u72 72),Z925,Z925⟩,⟨Z1654,Z6080,Z1654,Z1654⟩,⟨Z2811,(R Z7407 u52 52),Z2811,Z2811⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4006 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1184,(R Z5085 u78 78),Z1184,Z1184⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7674 u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨(R u91 Z1390 91),Z5382,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,Z3239⟩,⟨⟨Z763,Z4672,Z763,Z763⟩,⟨(R (R Z1551 u78 78) u86 86),Z5793,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2632,(R (R Z7269 u40 40) u104 104),Z2632,Z2632⟩,Z3373⟩,⟨⟨(R u91 Z973 91),(R (R Z4827 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R Z6280 u52 52),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2855,(R (R Z7436 u40 40) u104 104),Z2855,Z2855⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,(R (R Z4873 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1941 101),(R (R Z6502 u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2910 u104 104),(R Z7498 u85 85),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z348 u72 72),Z4054,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1236,(R Z5142 u78 78),Z1236,Z1236⟩,⟨(R u37 Z2278 37),Z6916,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),(R (R Z7791 u35 35) u52 52),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z640,Z4488,Z640,Z640⟩,⟨(R u91 Z1428 91),Z5556,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),(R Z7069 u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3270⟩,⟨⟨Z793,(R (R (R Z4751 u8 8) u72 72) u78 78),Z793,Z793⟩,⟨(R u91 Z1597 91),Z5864,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u100 100),(R Z7320 u85 85),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1099 22),(R (R Z4900 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u121 Z2102 121),(R (R Z6624 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z7570 u40 40) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z478,(R Z4142 u78 78),Z478,Z478⟩,⟨Z1327,(R Z5181 u78 78),Z1327,Z1327⟩,⟨Z2341,(R (R Z6938 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3182,(R Z7839 u52 52),Z3182,Z3182⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨(R Z1498 u85 85),Z5649,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),(R (R Z7149 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3293⟩,⟨⟨(R u65 Z866 65),(R (R Z4770 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1641,Z6048,Z1641,Z1641⟩,⟨Z2781,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2781,Z2781⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6756 u4 4) u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7635 u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4210,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5292,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2381 u78 78),(R Z6965 u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3202⟩,⟨⟨Z747,Z4636,Z747,Z747⟩,⟨(R u22 Z1515 22),Z5734,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2589,(R Z7224 u85 85),Z2589,Z2589⟩,Z3310⟩,⟨⟨(R Z932 u86 86),(R (R Z4795 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1658,Z6092,Z1658,Z1658⟩,⟨Z2827,(R (R (R Z7415 u40 40) u85 85) u104 104),Z2827,Z2827⟩,Z3619⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4018 u8 8) u72 72),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1197 u85 85),(R Z5106 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2230 44),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7679,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z592,Z4378,Z592,Z592⟩,⟨(R u27 Z1395 27),Z5387,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R (R Z7010 u40 40) u104 104),Z2429,Z2429⟩,Z3246⟩,⟨⟨Z768,Z4692,Z768,Z768⟩,⟨(R u27 Z1558 27),Z5809,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2644,(R Z7279 u52 52),Z2644,Z2644⟩,Z3380⟩,⟨⟨(R u91 Z982 91),(R (R Z4840 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),Z6348,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2859,Z7441,Z2859,Z2859⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z4882 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1973 37),(R (R (R Z6570 u35 35) u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),Z7509,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,⟨(R (R Z1250 u72 72) u86 86),(R Z5158 u78 78),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u37 Z2291 37),Z6920,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R Z7806 u40 40) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z669 u78 78),Z4508,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2477,(R (R Z7087 u40 40) u104 104),Z2477,Z2477⟩,Z3274⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z5870,Z1621,Z1621⟩,⟨(R u37 Z2710 37),Z7332,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3874,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u22 Z1103 22),(R Z4912 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2117,Z6688,Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R (R (R Z7580 u40 40) u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z488,(R Z4162 u78 78),Z488,Z488⟩,⟨Z1344,(R Z5188 u78 78),Z1344,Z1344⟩,⟨(R Z2350 u38 38),Z6943,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3187⟩,⟨⟨Z686,Z4594,Z686,Z686⟩,⟨(R u22 Z1502 22),Z5678,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u34 Z2551 34),(R Z7179 u35 35),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3298⟩,⟨⟨(R u22 Z894 22),(R (R Z4777 u8 8) u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1646,Z6056,Z1646,Z1646⟩,⟨Z2796,Z7383,Z2796,Z2796⟩,Z3578⟩⟩,⟨⟨⟨Z139,(R (R Z3986 u8 8) u72 72),Z139,Z139⟩,⟨Z1158,(R Z5072 u78 78),Z1158,Z1158⟩,⟨Z2211,(R (R (R Z6798 u4 4) u40 40) u104 104),Z2211,Z2211⟩,⟨(R u121 Z2978 121),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z5312,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z6973 u35 35),Z2392,Z2392⟩,Z3207⟩,⟨⟨Z753,Z4658,Z753,Z753⟩,⟨(R u22 Z1520 22),Z5747,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2593 u98 98),(R (R Z7240 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3314⟩,⟨⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6176,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2834,Z7423,Z2834,Z2834⟩,Z3635⟩⟩,⟨⟨⟨Z247,(R (R Z4026 u8 8) u72 72),Z247,Z247⟩,⟨Z1201,(R Z5118 u78 78),Z1201,Z1201⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6870 u4 4) u52 52),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z3089,(R (R (R Z7708 u40 40) u52 52) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z603,Z4404,Z603,Z603⟩,⟨(R u27 Z1399 27),Z5394,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,(R (R Z7014 u40 40) u104 104),Z2433,Z2433⟩,Z3257⟩,⟨⟨Z773,Z4712,Z773,Z773⟩,⟨(R u27 Z1565 27),Z5814,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2677,Z7293,Z2677,Z2677⟩,Z3390⟩,⟨⟨(R (R Z1012 u4 4) u52 52),(R (R Z4846 u8 8) u72 72),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1894 101),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2886,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2886,Z2886⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,(R (R Z4887 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1997 101),(R (R Z6612 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),(R (R Z7540 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5165 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z6927,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R (R Z7810 u40 40) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z674,Z4528,Z674,Z674⟩,⟨Z1470,Z5586,Z1470,Z1470⟩,⟨(R Z2485 u104 104),Z7112,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3278⟩,⟨⟨Z822,(R (R (R Z4761 u8 8) u72 72) u78 78),Z822,Z822⟩,⟨Z1628,(R Z5988 u4 4),Z1628,Z1628⟩,⟨(R u101 Z2734 101),(R Z7339 u52 52),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1107 22),Z5003,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u34 Z2135 34),(R Z6719 u4 4),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2949 57),(R (R (R Z7607 u40 40) u85 85) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z501,(R Z4178 u78 78),Z501,Z501⟩,⟨Z1351,(R Z5192 u78 78),Z1351,Z1351⟩,⟨Z2358,Z6947,Z2358,Z2358⟩,Z3194⟩,⟨⟨Z690,Z4608,Z690,Z690⟩,⟨Z1507,Z5702,Z1507,Z1507⟩,⟨Z2568,Z7190,Z2568,Z2568⟩,Z3302⟩,⟨⟨Z911,(R (R Z4782 u8 8) u72 72),Z911,Z911⟩,⟨Z1650,(R (R Z6070 u40 40) u104 104),Z1650,Z1650⟩,⟨(R Z2803 u86 86),(R Z7394 u52 52),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3998 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1180,(R Z5079 u78 78),Z1180,Z1180⟩,⟨(R Z2220 u108 108),(R (R (R Z6821 u4 4) u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z7664 u40 40) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4270,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),Z5360,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R Z6978 u52 52),Z2406,Z2406⟩,Z3211⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨(R (R Z1547 u78 78) u86 86),Z5751,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2623,(R Z7259 u35 35),Z2623,Z2623⟩,Z3337⟩,⟨⟨(R u91 Z964 91),(R (R Z4822 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u100 100),(R (R Z6262 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2841,Z7429,Z2841,Z2841⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4036 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1206,(R Z5129 u78 78),Z1206,Z1206⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6901,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R Z3101 u108 108),(R Z7719 u52 52),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4436,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1404 27),Z5413,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z7024,Z2438,Z2438⟩,Z3262⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨(R u91 Z1580 91),Z5837,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2684,(R (R Z7299 u40 40) u104 104),Z2684,Z2684⟩,Z3420⟩,⟨⟨Z1016,(R (R Z4855 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1898 101),(R Z6440 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2892,(R Z7475 u52 52),Z2892,Z2892⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R (R Z4869 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1904 101),Z6472,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2907,(R Z7489 u85 85),Z2907,Z2907⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4046 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u22 Z1216 22),(R Z5136 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6911,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z3112 57),(R (R (R Z7773 u35 35) u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R u91 Z1425 91),Z5538,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2447 44),Z7053,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3267⟩,⟨⟨Z784,(R (R (R Z4733 u8 8) u72 72) u78 78),Z784,Z784⟩,⟨(R u91 Z1591 91),Z5850,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,Z7308,Z2695,Z2695⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1096 22),(R (R Z4896 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u121 Z2093 121),(R (R Z6618 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),Z7554,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5175 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6933 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R (R Z7815 u40 40) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨(R Z1494 u85 85),Z5624,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7146 u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R (R Z4766 u8 8) u72 72) u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1635,Z6038,Z1635,Z1635⟩,⟨Z2764,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2764,Z2764⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1112 22),Z5029,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z2166 u108 108),(R Z6736 u4 4),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7619 u52 52) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z510 u78 78),Z4198,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1356,Z5281,Z1356,Z1356⟩,⟨(R Z2378 u78 78),(R Z6960 u85 85),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3199⟩,⟨⟨Z728,Z4620,Z728,Z728⟩,⟨Z1512,Z5707,Z1512,Z1512⟩,⟨Z2582,Z7199,Z2582,Z2582⟩,Z3307⟩,⟨⟨Z929,(R (R Z4790 u8 8) u72 72),Z929,Z929⟩,⟨Z1655,Z6084,Z1655,Z1655⟩,⟨Z2813,Z7408,Z2813,Z2813⟩,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4008 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R Z5086 u78 78),Z1193,Z1193⟩,⟨(R u44 Z2226 44),(R (R (R Z6852 u4 4) u35 35) u52 52),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7675,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z565,Z4298,Z565,Z565⟩,⟨(R u91 Z1391 91),Z5383,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,(R Z6988 u52 52),Z2420,Z2420⟩,Z3240⟩,⟨⟨Z764,Z4680,Z764,Z764⟩,⟨(R (R Z1552 u78 78) u86 86),Z5799,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2639,(R (R Z7270 u40 40) u104 104),Z2639,Z2639⟩,Z3375⟩,⟨⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z6304,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z7438,Z2856,Z2856⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R (R Z4874 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6504 u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2911 u104 104),(R Z7503 u35 35),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z349 u72 72),Z4060,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1245,(R Z5144 u78 78),Z1245,Z1245⟩,⟨(R u37 Z2281 37),Z6917,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3137 121),(R (R Z7803 u40 40) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4502,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1429 91),Z5557,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,Z7070,Z2464,Z2464⟩,Z3271⟩,⟨⟨Z796,(R (R (R Z4752 u8 8) u72 72) u78 78),Z796,Z796⟩,⟨(R u91 Z1598 91),Z5866,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u100 100),(R Z7321 u85 85),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1100 22),(R (R Z4901 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u121 Z2106 121),Z6656,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R Z7572 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z481,(R Z4144 u78 78),Z481,Z481⟩,⟨Z1329,(R Z5184 u78 78),Z1329,Z1329⟩,⟨Z2342,Z6940,Z2342,Z2342⟩,⟨Z3183,(R Z7843 u52 52),Z3183,Z3183⟩⟩,⟨⟨Z683,Z4550,Z683,Z683⟩,⟨(R Z1499 u85 85),Z5672,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2532 121),(R (R Z7150 u40 40) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3294⟩,⟨⟨(R u65 Z872 65),(R (R Z4772 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1642,(R Z6050 u85 85),Z1642,Z1642⟩,⟨Z2790,(R (R Z7374 u40 40) u104 104),Z2790,Z2790⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,Z5053,Z1151,Z1151⟩,⟨Z2170,(R (R (R Z6771 u4 4) u40 40) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2975 121),Z7637,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4226,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z5305,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R Z6968 u85 85),Z2382,Z2382⟩,Z3203⟩,⟨⟨Z749,Z4640,Z749,Z749⟩,⟨Z1516,Z5735,Z1516,Z1516⟩,⟨(R Z2590 u98 98),Z7227,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3311⟩,⟨⟨Z933,(R (R Z4796 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6100,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2829,(R Z7418 u85 85),Z2829,Z2829⟩,Z3620⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4020 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),(R Z5111 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R (R Z6860 u4 4) u40 40) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z593,Z4380,Z593,Z593⟩,⟨(R u27 Z1396 27),Z5388,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R (R Z7011 u40 40) u104 104),Z2430,Z2430⟩,Z3247⟩,⟨⟨Z770,Z4700,Z770,Z770⟩,⟨(R u27 Z1559 27),Z5811,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z7280,Z2646,Z2646⟩,Z3382⟩,⟨⟨Z985,(R (R Z4842 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1891 101),(R (R Z6370 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2863,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2863,Z2863⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R (R Z4883 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1974 37),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),(R (R Z7514 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z5161 u78 78),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u101 Z2304 101),Z6921,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),(R (R Z7807 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4512,Z670,Z670⟩,⟨Z1455,Z5582,Z1455,Z1455⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7099 u40 40) u85 85) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3275⟩,⟨⟨Z809,(R (R (R Z4757 u8 8) u72 72) u78 78),Z809,Z809⟩,⟨Z1622,Z5871,Z1622,Z1622⟩,⟨(R u37 Z2716 37),(R (R Z7335 u40 40) u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1104 22),(R Z4917 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6696 u52 52),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2946,(R Z7585 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z489,(R Z4164 u78 78),Z489,Z489⟩,⟨Z1345,(R Z5189 u78 78),Z1345,Z1345⟩,⟨(R Z2351 u38 38),Z6944,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3188⟩,⟨⟨Z687,Z4596,Z687,Z687⟩,⟨Z1504,Z5679,Z1504,Z1504⟩,⟨(R u34 Z2560 34),(R (R Z7180 u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3299⟩,⟨⟨(R u22 Z896 22),(R (R Z4778 u8 8) u72 72),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1647,Z6058,Z1647,Z1647⟩,⟨Z2800,(R Z7384 u52 52),Z2800,Z2800⟩,Z3579⟩⟩,⟨⟨⟨Z175,(R (R Z3988 u8 8) u72 72),Z175,Z175⟩,⟨Z1164,(R Z5074 u78 78),Z1164,Z1164⟩,⟨Z2214,(R (R Z6806 u4 4) u85 85),Z2214,Z2214⟩,⟨(R u121 Z2979 121),(R (R Z7661 u40 40) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4246,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),Z5331,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R (R Z6974 u40 40) u104 104),Z2401,Z2401⟩,Z3208⟩,⟨⟨Z754,Z4660,Z754,Z754⟩,⟨Z1527,Z5748,Z1527,Z1527⟩,⟨Z2594,Z7242,Z2594,Z2594⟩,Z3315⟩,⟨⟨(R u27 Z941 27),(R (R Z4817 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6188,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2837,(R Z7425 u35 35),Z2837,Z2837⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u22 Z1202 22),(R Z5124 u78 78),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u44 Z2235 44),Z6886,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3096,(R (R Z7709 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z605,Z4406,Z605,Z605⟩,⟨(R u27 Z1400 27),Z5399,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,(R (R Z7015 u40 40) u104 104),Z2434,Z2434⟩,Z3258⟩,⟨⟨Z774,Z4716,Z774,Z774⟩,⟨(R u27 Z1566 27),Z5815,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2678,(R Z7294 u85 85),Z2678,Z2678⟩,Z3412⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R (R Z4847 u8 8) u72 72),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1895 101),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2887,(R (R Z7465 u40 40) u104 104),Z2887,Z2887⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R (R Z4888 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1998 101),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),(R (R Z7541 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5168 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6928 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,(R (R Z7811 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z675,Z4532,Z675,Z675⟩,⟨Z1476,Z5587,Z1476,Z1476⟩,⟨(R (R Z2486 u104 104) u108 108),Z7113,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3279⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1629,(R (R (R Z5998 u4 4) u40 40) u104 104),Z1629,Z1629⟩,⟨(R u101 Z2738 101),(R (R Z7345 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1108 22),Z5021,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2150,(R (R (R Z6723 u4 4) u40 40) u104 104),Z2150,Z2150⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4180 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,Z5199,Z1352,Z1352⟩,⟨Z2367,(R (R Z6951 u40 40) u104 104),Z2367,Z2367⟩,Z3195⟩,⟨⟨Z691,Z4610,Z691,Z691⟩,⟨(R u22 Z1508 22),Z5703,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2571,Z7191,Z2571,Z2571⟩,Z3303⟩,⟨⟨Z913,(R (R Z4783 u8 8) u72 72),Z913,Z913⟩,⟨Z1651,(R (R Z6071 u40 40) u104 104),Z1651,Z1651⟩,⟨(R Z2804 u86 86),(R Z7398 u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4000 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1181,(R Z5081 u78 78),Z1181,Z1181⟩,⟨(R Z2221 u108 108),(R Z6823 u4 4),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2998,(R (R Z7665 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,Z6979,Z2409,Z2409⟩,Z3219⟩,⟨⟨Z759,Z4668,Z759,Z759⟩,⟨(R Z1548 u86 86),Z5752,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2626,(R (R Z7266 u40 40) u104 104),Z2626,Z2626⟩,Z3339⟩,⟨⟨(R u91 Z967 91),(R (R Z4823 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u100 100),Z6270,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2850,(R Z7430 u52 52),Z2850,Z2850⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4038 u8 8) u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1208,(R Z5131 u78 78),Z1208,Z1208⟩,⟨(R u44 Z2239 44),Z6902,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3102 u108 108),Z7720,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),Z4442,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),Z5415,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z7026,Z2439,Z2439⟩,Z3263⟩,⟨⟨Z778,Z4726,Z778,Z778⟩,⟨(R u91 Z1584 91),Z5840,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2686,Z7301,Z2686,Z2686⟩,Z3437⟩,⟨⟨Z1018,(R (R Z4856 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1899 101),(R Z6444 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2896,Z7476,Z2896,Z2896⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,(R (R Z4870 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1939 101),Z6484,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2908 u104 104),(R (R (R Z7493 u40 40) u85 85) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z345,(R (R Z4048 u8 8) u72 72),Z345,Z345⟩,⟨Z1219,(R Z5139 u78 78),Z1219,Z1219⟩,⟨(R u44 Z2246 44),(R Z6913 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z3118 57),(R (R (R Z7774 u35 35) u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4470,Z621,Z621⟩,⟨(R u91 Z1426 91),Z5552,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2448 44),Z7056,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3268⟩,⟨⟨Z787,(R (R Z4742 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1592 91),Z5851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2696 u100 100),(R (R Z7312 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1097 22),(R (R Z4898 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u121 Z2096 121),(R (R Z6620 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R Z7567 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z471,(R Z4122 u78 78),Z471,Z471⟩,⟨Z1307,(R Z5176 u78 78),Z1307,Z1307⟩,⟨Z2325,Z6934,Z2325,Z2325⟩,⟨Z3180,(R (R Z7816 u40 40) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z680,Z4544,Z680,Z680⟩,⟨(R Z1495 u85 85),Z5635,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3284⟩,⟨⟨(R u1 Z836 1),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1636,Z6040,Z1636,Z1636⟩,⟨(R u22 Z2768 22),(R (R Z7371 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3974 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1114 22),Z5033,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6740 u4 4) u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R Z7620 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z511 u78 78),Z4202,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1357,Z5282,Z1357,Z1357⟩,⟨(R Z2379 u78 78),(R (R Z6962 u35 35) u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3200⟩,⟨⟨Z733,Z4624,Z733,Z733⟩,⟨Z1513,Z5718,Z1513,Z1513⟩,⟨Z2585,(R (R Z7207 u40 40) u104 104),Z2585,Z2585⟩,Z3308⟩,⟨⟨(R Z930 u86 86),(R (R Z4792 u8 8) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1656,(R Z6088 u52 52),Z1656,Z1656⟩,⟨Z2815,(R Z7411 u85 85),Z2815,Z2815⟩,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4014 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1195 u85 85),(R Z5087 u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2227 44),(R (R (R Z6857 u4 4) u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7676,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4304,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1392 91),Z5385,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R (R (R Z7001 u35 35) u40 40) u104 104),Z2427,Z2427⟩,Z3241⟩,⟨⟨Z765,Z4684,Z765,Z765⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨Z2641,(R (R Z7271 u40 40) u104 104),Z2641,Z2641⟩,Z3376⟩,⟨⟨(R u91 Z979 91),(R (R Z4834 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6318 u40 40) u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2857,Z7439,Z2857,Z2857⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R (R Z4875 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1958,Z6512,Z1958,Z1958⟩,⟨(R u57 Z2915 57),(R (R Z7504 u40 40) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z350 u72 72),Z4068,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5146 u78 78),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u37 Z2284 37),Z6918,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),(R (R (R Z7804 u40 40) u52 52) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4504,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1430 91),Z5568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z7071,Z2465,Z2465⟩,Z3272⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4754 u8 8) u72 72) u78 78),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z5868,Z1606,Z1606⟩,⟨Z2700,(R (R (R Z7324 u40 40) u85 85) u104 104),Z2700,Z2700⟩,Z3470⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3868,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u22 Z1101 22),(R (R Z4902 u8 8) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u121 Z2109 121),(R Z6660 u52 52),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2943 121),(R Z7575 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z482,(R Z4146 u78 78),Z482,Z482⟩,⟨Z1330,(R Z5185 u78 78),Z1330,Z1330⟩,⟨Z2345,Z6941,Z2345,Z2345⟩,⟨Z3184,(R Z7850 u52 52),Z3184,Z3184⟩⟩,⟨⟨Z684,Z4552,Z684,Z684⟩,⟨Z1500,Z5676,Z1500,Z1500⟩,⟨Z2537,Z7173,Z2537,Z2537⟩,Z3296⟩,⟨⟨(R Z878 u85 85),(R (R Z4775 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1643,(R Z6052 u85 85),Z1643,Z1643⟩,⟨Z2791,(R (R Z7375 u40 40) u104 104),Z2791,Z2791⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3982 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,(R Z5065 u78 78),Z1152,Z1152⟩,⟨Z2207,(R (R (R Z6785 u4 4) u40 40) u104 104),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7638,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4238,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z5307,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R Z6970 u85 85),Z2388,Z2388⟩,Z3204⟩,⟨⟨Z751,Z4644,Z751,Z751⟩,⟨(R u22 Z1517 22),Z5736,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2591 u98 98),(R (R Z7230 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3312⟩,⟨⟨(R Z934 u86 86),(R (R Z4797 u8 8) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6138 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2830,(R (R Z7419 u52 52) u85 85),Z2830,Z2830⟩,Z3632⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4022 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,(R Z5115 u78 78),Z1199,Z1199⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z6861 u4 4) u40 40) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z3052,(R (R Z7706 u40 40) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z596,Z4388,Z596,Z596⟩,⟨(R u27 Z1397 27),Z5389,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,(R (R (R Z7012 u40 40) u52 52) u104 104),Z2431,Z2431⟩,Z3251⟩,⟨⟨Z771,Z4704,Z771,Z771⟩,⟨(R u27 Z1560 27),Z5812,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2674,Z7282,Z2674,Z2674⟩,Z3384⟩,⟨⟨Z989,(R (R Z4843 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1892 101),(R (R Z6372 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2868,(R (R Z7462 u40 40) u104 104),Z2868,Z2868⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,(R (R Z4885 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1995 101),(R (R Z6588 u35 35) u52 52),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u72 72),(R Z5162 u78 78),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2307 101),(R (R Z6924 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),(R (R (R Z7808 u40 40) u52 52) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z672,Z4520,Z672,Z672⟩,⟨Z1468,Z5583,Z1468,Z1468⟩,⟨(R (R Z2483 u104 104) u108 108),Z7107,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z810,(R (R (R Z4759 u8 8) u72 72) u78 78),Z810,Z810⟩,⟨Z1626,Z5872,Z1626,Z1626⟩,⟨(R u101 Z2729 101),Z7337,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1105 22),Z4943,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u44 Z2130 44),(R Z6700 u52 52),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z495,(R Z4174 u78 78),Z495,Z495⟩,⟨Z1347,(R Z5190 u78 78),Z1347,Z1347⟩,⟨(R Z2353 u38 38),Z6945,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3192⟩,⟨⟨Z688,Z4600,Z688,Z688⟩,⟨(R u22 Z1505 22),Z5699,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u34 Z2561 34),Z7182,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3300⟩,⟨⟨Z898,(R (R Z4780 u8 8) u72 72),Z898,Z898⟩,⟨Z1648,Z6060,Z1648,Z1648⟩,⟨(R Z2801 u86 86),Z7387,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3589⟩⟩,⟨⟨⟨Z181,(R (R Z3994 u8 8) u72 72),Z181,Z181⟩,⟨Z1169,(R Z5076 u78 78),Z1169,Z1169⟩,⟨(R Z2217 u108 108),(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7662 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4250,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),Z5338,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z6976,Z2403,Z2403⟩,Z3209⟩,⟨⟨Z755,Z4662,Z755,Z755⟩,⟨Z1530,Z5749,Z1530,Z1530⟩,⟨(R Z2616 u52 52),(R Z7244 u52 52),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3316⟩,⟨⟨(R u27 Z945 27),(R (R Z4819 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z6248,Z1811,Z1811⟩,⟨Z2839,(R (R Z7426 u40 40) u104 104),Z2839,Z2839⟩,Z3639⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4032 u8 8) u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z1203 22),(R Z5125 u78 78),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u44 Z2236 44),Z6889,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3099 u108 108),(R (R Z7710 u40 40) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z608,Z4412,Z608,Z608⟩,⟨(R u27 Z1401 27),Z5400,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z7022,Z2435,Z2435⟩,Z3259⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨(R u27 Z1571 27),Z5816,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2680,Z7295,Z2680,Z2680⟩,Z3415⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z4848 u8 8) u72 72),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),(R Z6432 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2889,(R (R Z7466 u40 40) u104 104),Z2889,Z2889⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,(R (R Z4891 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1999 101),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7542 u40 40) u52 52) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5171 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6929,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3170,(R (R (R Z7812 u40 40) u52 52) u104 104),Z3170,Z3170⟩⟩,⟨⟨Z676,Z4536,Z676,Z676⟩,⟨Z1477,Z5596,Z1477,Z1477⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7114 u52 52),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3280⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z4763 u8 8) u72 72) u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1630,(R (R (R Z6000 u4 4) u40 40) u104 104),Z1630,Z1630⟩,⟨(R u101 Z2740 101),Z7347,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1109 22),Z5022,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2162,(R Z6725 u4 4),Z2162,Z2162⟩,⟨(R u57 Z2951 57),(R (R (R Z7609 u40 40) u85 85) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4182 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,Z5201,Z1353,Z1353⟩,⟨Z2369,Z6953,Z2369,Z2369⟩,Z3196⟩,⟨⟨Z694,Z4612,Z694,Z694⟩,⟨(R u22 Z1509 22),Z5704,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2574,(R (R Z7194 u40 40) u104 104),Z2574,Z2574⟩,Z3304⟩,⟨⟨Z918,(R (R Z4785 u8 8) u72 72),Z918,Z918⟩,⟨Z1652,(R (R Z6072 u40 40) u104 104),Z1652,Z1652⟩,⟨(R Z2805 u86 86),(R (R Z7403 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3595⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4002 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1182,(R Z5083 u78 78),Z1182,Z1182⟩,⟨Z2222,(R Z6827 u4 4),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7666 u40 40) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4280,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z5370,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6980,Z2414,Z2414⟩,Z3233⟩,⟨⟨Z760,Z4669,Z760,Z760⟩,⟨(R Z1549 u78 78),Z5789,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2627,(R (R Z7267 u40 40) u104 104),Z2627,Z2627⟩,Z3341⟩,⟨⟨(R u91 Z970 91),(R (R Z4824 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1815 u100 100),Z6272,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2853,Z7431,Z2853,Z2853⟩,Z3665⟩⟩,⟨⟨⟨Z300,(R (R Z4040 u8 8) u72 72),Z300,Z300⟩,⟨Z1210,(R Z5132 u78 78),Z1210,Z1210⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6905,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R Z3103 u108 108),(R (R (R Z7770 u35 35) u40 40) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),Z4448,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),Z5416,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2441 44),Z7028,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3264⟩,⟨⟨Z780,Z4728,Z780,Z780⟩,⟨(R u91 Z1585 91),Z5847,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2688,Z7302,Z2688,Z2688⟩,Z3441⟩,⟨⟨Z1019,(R (R Z4857 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1901 101),Z6452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2898,Z7482,Z2898,Z2898⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27693 ok27693)
