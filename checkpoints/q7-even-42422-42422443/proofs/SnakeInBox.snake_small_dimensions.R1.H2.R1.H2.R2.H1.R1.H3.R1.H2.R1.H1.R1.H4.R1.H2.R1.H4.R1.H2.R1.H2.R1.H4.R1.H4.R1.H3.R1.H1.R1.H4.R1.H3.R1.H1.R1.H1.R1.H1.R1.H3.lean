import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 98417297195044) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229092) (lf 8707746005082144538672) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436219405) (lf 3359063) (lf 5436219405) (lf 5436219405)) (node (lf 1062946280693858444) (lf 8486529180390187106332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 108861986488346) (lf 1744981) (lf 1744981)) (lf 13429720636300764741676)) (node (node (lf 85232590831888008332066826) (lf 3211649) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 139649520484396) (lf 1466519) (lf 1466519)) (node (lf 1117015867253129368) (lf 127558247841886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16443547829)) (node (node (lf 14966579351) (lf 1144021519816441908) (lf 14966579351) (lf 14966579351)) (node (lf 8523341883) (lf 139654620758136) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 891794095449096212) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894))) (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 9297933718055750565916) (lf 57728185999397) (lf 57728185999397)) (node (lf 647179) (lf 135802974240838) (lf 647179) (lf 647179)) (node (lf 9076843046387410583718) (lf 8560280149878373056580) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 102265185058846) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 129753110380576) (lf 121510330785989) (lf 121510330785989)) (lf 13503516619794991923246)) (node (node (lf 2214830107) (lf 878297595318222876) (lf 2214830107) (lf 2214830107)) (node (lf 8120639513) (lf 116560715481146) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 5903651734897633214476) (lf 16846151899) (lf 16846151899)) (lf 13872528070710259417144)) (node (node (lf 106113677910173) (lf 1135014321366990912) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575985) (lf 12013928496) (lf 8657575985) (lf 8657575985)) (node (lf 123710025212065) (lf 7231916395095520575514) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808577))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 7379535384781250838556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315497029) (lf 1112518865231642718) (lf 7315497029) (lf 7315497029)) (node (lf 13282196222757367775272) (lf 8781713137456840015942) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7822230220957683957892) (lf 3260781) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 123156577386536) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 120958090969136) (lf 52232641372183) (lf 52232641372183)) (lf 2023669)) (node (node (lf 6241361941) (lf 878307491728326696) (lf 6241361941) (lf 6241361941)) (node (lf 12819325083) (lf 138551351017536) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726917660) (lf 8707655913298387664908) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16980598971)) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 565315) (lf 16577708126) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 792721500716531744) (lf 1876069) (lf 1876069)) (lf 141304224555201))) (node (node (node (lf 221195) (lf 3490121) (lf 221195) (lf 221195)) (node (lf 7315267629) (lf 109961632350236) (lf 7315267629) (lf 7315267629)) (node (lf 1827023) (lf 84672327663636) (lf 1827023) (lf 1827023)) (lf 7449960547)) (node (node (lf 1261025489527685140) (lf 3252619) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 828761849185206420) (lf 9371783753541599313964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711868617) (lf 122059079008326) (lf 16711868617) (lf 16711868617)) (lf 8121131093)) (node (node (lf 990879889489035404) (lf 13087637548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389140533) (lf 139652339056726) (lf 8389140533) (lf 8389140533)) (node (lf 69825498701855) (lf 693635711844433940) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768221)) (node (node (lf 88255274414894044227608580) (lf 8264916047727113371672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 1112510063635562508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 9445723845626832846880) (lf 128108474425541) (lf 128108474425541)) (lf 3244301)))) (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 8486258964412544385052) (lf 11342766243) (lf 11342766243)) (node (lf 1477237857281687620) (lf 135801497845808) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9003074085041038983332) (lf 990888681219424304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5570207763) (lf 3539291) (lf 5570207763) (lf 5570207763)) (node (lf 11142328850567662002214) (lf 9371972895929856196636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 64327672045637) (lf 127553684439066) (lf 64327672045637) (lf 64327672045637)) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 878294296514854936) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 9297996781644673400884) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 129757942218856) (lf 6241869907) (lf 6241869907)) (lf 974951)) (node (node (lf 2214846489) (lf 1035935129162006586) (lf 2214846489) (lf 2214846489)) (node (lf 12953575599) (lf 9396215820) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 1071938082557263892) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887615))) (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227366) (lf 7895990175650529263644) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 1112518863621029958) (lf 1695939) (lf 1695939)) (node (lf 66527500755045) (lf 8707908145663846449220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719405) (lf 125354929586206) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 107763145932836) (lf 16443482325) (lf 16443482325)) (lf 140203773485231)) (node (node (lf 51129237069845) (lf 954870333855924252) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 9371954898024021098554) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 8559982881516640485388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712016057)) (node (node (lf 123708011454623) (lf 13423370312) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 16577495108) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821469) (lf 8117450182627737239578) (lf 17248821469) (lf 17248821469)) (lf 70926889394241))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 12550791341) (lf 102265050841116) (lf 12550791341) (lf 12550791341)) (node (lf 7315496973) (lf 87970325725196) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915945) (lf 1153042459476590672) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838659603) (lf 3211631) (lf 5838659603) (lf 5838659603)) (node (lf 483379) (lf 136350717116456) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 130853695766576) (lf 14430134471) (lf 14430134471)) (lf 2007219)) (node (node (lf 121506840682651) (lf 1008913530189774888) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362559541) (lf 123158724870216) (lf 4362559541) (lf 4362559541)) (node (lf 139103322218709) (lf 9445615748240659480588) (lf 139103322218709) (lf 139103322218709)) (lf 16846119099)) (node (node (lf 1859747) (lf 15436636262) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 15839158380) (lf 1630403) (lf 1630403)) (node (lf 55531981545509) (lf 8781532972581023940640) (lf 55531981545509) (lf 55531981545509)) (lf 9482770506747171569856))) (node (node (node (lf 10470137988) (lf 3260747) (lf 10470137988) (lf 10470137988)) (node (lf 59926403915789) (lf 8412670146501176623132) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502292552) (lf 107762072190996) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16846266603)) (node (node (lf 1261038684137005076) (lf 3449251) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 466983) (lf 8412580083304722071596) (lf 466983) (lf 466983)) (node (lf 16711950549) (lf 140750776959046) (lf 16711950549) (lf 16711950549)) (lf 8389566517)) (node (node (lf 52231030431771) (lf 13087653934) (lf 52231030431771) (lf 52231030431771)) (node (lf 3557138461) (lf 136354475212896) (lf 3557138461) (lf 3557138461)) (node (lf 105785658228184424664186958) (lf 7231844334202947633172) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 990890334245060628) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 8707655926492527198244) (lf 125909316706469) (lf 125909316706469)) (lf 3522835)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 6420241642551826022428) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 135802840023108) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 1153018270220681264) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 138548935098396) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879364) (lf 90170691190816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 138554371817644)) (node (node (lf 837756402579759250) (lf 963877532842246168) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 8486403092794760036404) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 140753327095916) (lf 8255168603) (lf 8255168603)) (lf 2023655)) (node (node (lf 2214830105) (lf 1144021520219095098) (lf 2214830105) (lf 2214830105)) (node (lf 12819325087) (lf 16577151002) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 9445723839029763080212) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099733975230))) (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289447) (lf 9150368772665060474908) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 127555362160720) (lf 1925315) (lf 1925315)) (node (lf 66527500754985) (lf 1062958370958999622) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477613) (lf 8412490009113151242280) (lf 4362477613) (lf 4362477613)) (node (lf 16443416725) (lf 122056797306916) (lf 16443416725) (lf 16443416725)) (lf 1144045712696983726)) (node (node (lf 18143888187405) (lf 13087506460) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 139650460008506) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 8117288045344570212364) (lf 68725718605853) (lf 68725718605853)) (lf 8389615723)) (node (node (lf 864779649745649816) (lf 14228676692) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 1466448) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564941984) (lf 1044919782925271066) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 14167680482238152835136))) (node (node (node (lf 4764917767) (lf 3227973) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124076) (lf 105563585773596) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449747535) (lf 108861046964236) (lf 7449747535) (lf 7449747535)) (node (lf 136904835670185) (lf 1071984262045827152) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893319) (lf 3309935) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 7084360466799689891884) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 120959433146436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056403)) (node (node (lf 88521223348365) (lf 13087604776) (lf 88521223348365) (lf 88521223348365)) (node (lf 3959857197) (lf 126457259802696) (lf 3959857197) (lf 3959857197)) (node (lf 1008927827197329564) (lf 8707754992490189996044) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8389615709)) (node (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 16577839214) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8560181050895361425440) (lf 57731139018789) (lf 57731139018789)) (lf 3162371))) (node (node (node (lf 11745353863) (lf 3211601) (lf 11745353863) (lf 11745353863)) (node (lf 15906250925) (lf 8265105201110486532124) (lf 15906250925) (lf 15906250925)) (node (lf 6107619411) (lf 122055723565076) (lf 6107619411) (lf 6107619411)) (lf 1958123)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 8486403088396713525292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 15838576720) (lf 16711852185) (lf 16711852185)) (lf 16980582645)) (node (node (lf 122606352326811) (lf 878307492533633076) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658630516849915559964) (lf 126459138850916) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 140202833862871) (lf 7231862348601457147924) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606975708)) (node (node (lf 125906229502117) (lf 7822131141761518780444) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 135800021450778) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705812644037) (lf 990882084149657636) (lf 134705812644037) (lf 134705812644037)) (lf 3277077)))) (node (node (node (node (lf 548899) (lf 3326245) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 8412490002516081475612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745549) (lf 1112516664463523908) (lf 745549) (lf 745549)) (node (lf 128108608413863) (lf 999906875724660804) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 9372080982320913285148) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509764628) (lf 10738073632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 69826438324327)) (node (node (lf 981886983952621714) (lf 1116999920173121560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 139650057355316) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 7231790286609372577804) (lf 14832853203) (lf 14832853203)) (lf 13872528070710259515496)) (node (node (lf 6509830169) (lf 1008913531800387648) (lf 6509830169) (lf 6509830169)) (node (lf 17114325151) (lf 16577200160) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450596896) (lf 8117288053041151606810) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023841401))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 7379508363183486566428) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241787981) (lf 135805658841168) (lf 6241787981) (lf 6241787981)) (node (lf 57731139051561) (lf 8781641079862801956934) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 102265856147496) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 140748495257636) (lf 134704470204565) (lf 134704470204565)) (lf 9372022478413690945710)) (node (node (lf 51129505521677) (lf 1026927928028200990) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 7231862344203410636812) (lf 68725718556701) (lf 68725718556701)) (lf 8523833403)) (node (node (lf 1008911880453079192) (lf 1026943873429831776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119024) (lf 16577691740) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 8707854079378573721626) (lf 15504023779) (lf 15504023779)) (lf 141304358969537))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 7822320292945868685340) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 127552744914956) (lf 14966972615) (lf 14966972615)) (lf 1117020816129196200)) (node (node (lf 10671546503) (lf 3391859) (lf 10671546503) (lf 10671546503)) (node (lf 3557072917) (lf 9371756731943835041836) (lf 3557072917) (lf 3557072917)) (node (lf 14430150809) (lf 130855037943876) (lf 14430150809) (lf 14430150809)) (lf 9224480056518695862450)) (node (node (lf 720662262378037388) (lf 878307491996762156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389091373) (lf 138552693194836) (lf 8389091373) (lf 8389091373)) (node (lf 1826911) (lf 1152998479011381260) (lf 1826911) (lf 1826911)) (lf 8389566573)) (node (node (lf 88253503491431971867082756) (lf 1144050657881211000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 1112485874379390988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304280612) (lf 1071944679627030560) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567))) (node (node (node (lf 13825851550) (lf 3342675) (lf 13825851550) (lf 13825851550)) (node (lf 97318390243469) (lf 123155772080156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 87971265249306) (lf 14698602707) (lf 14698602707)) (lf 68726792478821)) (node (node (lf 828750302635278484) (lf 3383707) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 126455380754476) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 127558113624156) (lf 16711753881) (lf 16711753881)) (lf 16980549861)) (node (node (lf 14966595743) (lf 1035935128759353396) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 8117360107336654782484) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087)) (node (node (lf 8412490009117514285188) (lf 86871887822876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 98417028759584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 7305793455477668479024) (lf 134706081079461) (lf 134706081079461)) (lf 3424537))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 90117) (lf 90117)) (node (lf 3154452519) (lf 6862945485923151052828) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 135800692539428) (lf 57729259987013) (lf 57729259987013)) (node (lf 8707908163813707907236) (lf 8781532981377116962864) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5436219425) (lf 3408215) (lf 5436219425) (lf 5436219425)) (node (lf 1433647) (lf 125354795368476) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 10335420442) (lf 51132995625029) (lf 51132995625029)) (lf 13429788191944845393964)) (node (node (lf 85232590957989897477251082) (lf 3277185) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 9372080991117006307372) (lf 1564839) (lf 1564839)) (node (lf 1117015867118911640) (lf 129757271130206) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16443416757)) (node (node (lf 14966841503) (lf 878307492936286266) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 8191246162823429537812) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967))) (node (node (node (lf 1597573) (lf 3440943) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 9371720694350722990108) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876611) (lf 990900781685899334) (lf 876611) (lf 876611)) (node (lf 9076870068535266164902) (lf 8707854102468317904964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 9297996769550045495326) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785941) (lf 130852622024736) (lf 121510330785941) (lf 121510330785941)) (lf 13503584176538449985582)) (node (node (lf 51129505521691) (lf 878300893853155356) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 117660227125306) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 7231817308207136849932) (lf 14967070875) (lf 14967070875)) (lf 16712114361)) (node (node (lf 123705863954589) (lf 1144021520621748288) (lf 123705863954589) (lf 123705863954589)) (node (lf 8657575969) (lf 11812134960) (lf 8657575969) (lf 8657575969)) (node (lf 17248821471) (lf 792718202181648410) (lf 17248821471) (lf 17248821471)) (lf 70927023611969))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432255142) (lf 7822257242551085383708) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5167947789) (lf 1112518865902731368) (lf 5167947789) (lf 5167947789)) (node (lf 136904835916005) (lf 9445795924111591833670) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961000) (lf 9298167911833444024360) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248672278) (lf 122057602613296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056437)) (node (node (lf 6241361933) (lf 900827139132686376) (lf 6241361933) (lf 6241361933)) (node (lf 16845889723) (lf 139650862661696) (lf 16845889723) (lf 16845889723)) (node (lf 105181121517887267174711324) (lf 882782498147827724) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114816747)) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 15570722920) (lf 581699) (lf 581699)) (node (lf 57731139264549) (lf 8781442900588476366880) (lf 57731139264549) (lf 57731139264549)) (lf 141303956119745))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 9150485866255372320796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958095) (lf 87970862596116) (lf 1958095) (lf 1958095)) (lf 8255299691)) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319140) (lf 7379562415175108132908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430052505) (lf 127556637229126) (lf 14430052505) (lf 14430052505)) (lf 8121131061)) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 4362444829) (lf 125359358771296) (lf 4362444829) (lf 4362444829)) (node (lf 69825364451415) (lf 8117261028144852451348) (lf 69825364451415) (lf 69825364451415)) (lf 139105067180253)) (node (node (lf 99517145063587) (lf 9297933715856727310360) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 1112516660705427468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 9445732852826087604256) (lf 128108474425509) (lf 128108474425509)) (lf 3260685)))) (node (node (node (node (lf 90119) (lf 3326235) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 92369446043676) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1112516663121346608) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 999895880608383024) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 126454307012636) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 129752707727386) (lf 51132995510293) (lf 51132995510293)) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 878304192119652376) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023591) (lf 105565196386356) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 130857453863016) (lf 8255152219) (lf 8255152219)) (lf 974935)) (node (node (lf 53328528793625) (lf 13087752250) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 16577036300) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 1153002877057892372) (lf 53332689952801) (lf 53332689952801)) (lf 141304358756543))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848227364) (lf 8264925057125391384604) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794255) (lf 1071965574978715718) (lf 1794255) (lf 1794255)) (node (lf 57731273498697) (lf 9445795923012080205892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840616371656237060) (lf 3342691) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 126454441230366) (lf 3288719401) (lf 3288719401)) (node (lf 14832803989) (lf 108862657576996) (lf 14832803989) (lf 14832803989)) (lf 140203773452463)) (node (node (lf 1946378253) (lf 1008913529384468508) (lf 1946378253) (lf 1946378253)) (node (lf 12953526441) (lf 126456320278586) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 7231844329804901122060) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 106113677893785) (lf 1135017070347386952) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 13289021510) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304993) (lf 891797393983979546) (lf 15101304993) (lf 15101304993)) (lf 70926620958785))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 15772016813) (lf 9150422815860589019164) (lf 15772016813) (lf 15772016813)) (node (lf 1695823) (lf 90169349013516) (lf 1695823) (lf 1695823)) (node (lf 128108608430249) (lf 1062971565098647632) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838725143) (lf 3244399) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 138549740404776) (lf 417811) (lf 417811)) (node (lf 14967038151) (lf 140749300564016) (lf 14967038151) (lf 14967038151)) (lf 2056439)) (node (node (lf 86322065875085) (lf 1026927928699289640) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362559533) (lf 8486529204579442917448) (lf 4362559533) (lf 4362559533)) (node (lf 139103322218653) (lf 891789697402585100) (lf 139103322218653) (lf 139103322218653)) (lf 9372081034554964132026)) (node (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 15838666860) (lf 1728707) (lf 1728707)) (node (lf 59930430971973) (lf 9445615759235775758368) (lf 59930430971973) (lf 59930430971973)) (lf 1157564759124213952))) (node (node (node (lf 11543879812) (lf 3293515) (lf 11543879812) (lf 11543879812)) (node (lf 7315234829) (lf 116558702215196) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 108861583835156) (lf 1728595) (lf 1728595)) (lf 1941739)) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (node (lf 466967) (lf 105564659515436) (lf 466967) (lf 466967)) (node (lf 15101239449) (lf 14764703824) (lf 15101239449) (lf 15101239449)) (lf 7852564565)) (node (node (lf 10551960982613844549654) (lf 1116999921649516590) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8389042221) (lf 138553498501216) (lf 8389042221) (lf 8389042221)) (node (lf 105784551419033653416149022) (lf 720657309608706068) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 1112510064172433428) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081112293) (lf 882795692287361060) (lf 134706081112293) (lf 134706081112293)) (lf 3178773)))) (node (node (node (node (lf 286731) (lf 3195173) (lf 286731) (lf 286731)) (node (lf 11745419399) (lf 6641602571436743295004) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325892) (lf 1112510067393658948) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608643271) (lf 8191345257408394657840) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 3293533) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 139648446742556) (lf 11879702695) (lf 11879702695)) (node (lf 12544200348022960848916) (lf 96767761055776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1135037413930598572)) (node (node (lf 981871590655615122) (lf 1008913529116033048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 109963242962996) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 140753461313646) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 4362346525) (lf 900827140743299136) (lf 4362346525) (lf 4362346525)) (node (lf 17114325179) (lf 10737836064) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 9445732846229017837588) (lf 70925010313249) (lf 70925010313249)) (lf 9445881518900173848766))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 9297942725255005323292) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 135805256138832) (lf 1925339) (lf 1925339)) (node (lf 57731273269289) (lf 1071965570347958342) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516071190661) (lf 3359079) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477609) (lf 94569274638376) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206597) (lf 127554355527716) (lf 134705007206597) (lf 134705007206597)) (lf 1076488969238724782)) (node (node (lf 2214830101) (lf 1144021518205829148) (lf 2214830101) (lf 2214830101)) (node (lf 16711622825) (lf 9298276008120105762874) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 8191075021639542636556) (lf 68725987057749) (lf 68725987057749)) (lf 8389615707)) (node (node (lf 1008894837821505688) (lf 1144030866671910996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 974928) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1071941381092147226) (lf 6913040483) (lf 6913040483)) (lf 141304359002361))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 128655344107682) (lf 9150449837458353291292) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989319) (lf 9395896332) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425608) (lf 1071986461069115472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429659287) (lf 3342703) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 7822230229749414133804) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 122058944790596) (lf 15101255893) (lf 15101255893)) (lf 2056371)) (node (node (lf 121506840682645) (lf 1116999921246863400) (lf 121506840682645) (lf 121506840682645)) (node (lf 3959857181) (lf 136352864600136) (lf 3959857181) (lf 3959857181)) (node (lf 1135030266232520860) (lf 990868890010124300) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889492573)) (node (node (lf 55528357437477) (lf 17046683715) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 806229005090111500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328745918533) (lf 8707755003485306273824) (lf 64328745918533) (lf 64328745918533)) (lf 3227907))) (node (node (node (lf 11678236806) (lf 3244369) (lf 11678236806) (lf 11678236806)) (node (lf 11611185293) (lf 117658213859356) (lf 11611185293) (lf 11611185293)) (node (lf 102157552558725185994768402) (lf 129752305074196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1925347)) (node (node (lf 10805780629) (lf 3219847) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 109962706092076) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 15972810832) (lf 16711950537) (lf 16711950537)) (lf 16712114405)) (node (node (lf 10805829783) (lf 900827139937992756) (lf 10805829783) (lf 10805829783)) (node (lf 11658900736126495326236) (lf 136354743648356) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 140202833862815) (lf 738671708118220820) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606910172)) (node (node (lf 125906229436549) (lf 7895918118056491204636) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1112485875721568288) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 999889283538616356) (lf 134705812644005) (lf 134705812644005)) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8486276978811053899804) (lf 1384489) (lf 1384489)) (node (lf 876621) (lf 1112518863486812228) (lf 876621) (lf 876621)) (node (lf 131407143297191) (lf 1044942872669454404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 1433767) (lf 9150341752166807830558) (lf 1433767) (lf 1433767)) (node (lf 14832804051) (lf 120957017227296) (lf 14832804051) (lf 14832804051)) (lf 61030076833839)) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 105565599039546) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 666609716033650700) (lf 16846135515) (lf 16846135515)) (lf 113643749955258445950943288)) (node (node (lf 6510092321) (lf 1026927930309902400) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 12013830180) (lf 1581121) (lf 1581121)) (node (lf 12987084341976316379168) (lf 8560009910810986151962) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70927023841377))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173604) (lf 8264952078723155656732) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315529805) (lf 1112516666074136668) (lf 7315529805) (lf 7315529805)) (node (lf 66527500509225) (lf 9445723866517553774662) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822122132367603810436) (lf 3178861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 9297996775047603634216) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 107763951239216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 958563)) (node (node (lf 6241394717) (lf 13087522846) (lf 6241394717) (lf 6241394717)) (node (lf 4228341787) (lf 9371954901322555981888) (lf 4228341787) (lf 4228341787)) (node (lf 105181121531399715726983244) (lf 738667310071709708) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17114833147)) (node (node (lf 1008911880453062808) (lf 15033171979) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 14898937907) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772475619) (lf 6493992592248802672672) (lf 15772475619) (lf 15772475619)) (lf 141304358772929))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 7896107269240841109532) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 129751768203276) (lf 16040714439) (lf 16040714439)) (lf 1117020815994978472)) (node (node (lf 14429708439) (lf 3473779) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 7084387488397454164012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255881) (lf 140750642741316) (lf 15101255881) (lf 15101255881)) (lf 2007157)) (node (node (lf 990879889489084564) (lf 1008913530458210348) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091357) (lf 139652204838996) (lf 8389091357) (lf 8389091357)) (node (lf 69825498701915) (lf 8560280119092047478796) (lf 69825498701915) (lf 69825498701915)) (lf 8389566557)) (node (node (lf 88255274414894044227608610) (lf 1144052856904466556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 1112496869495832588) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598382910851810972958756) (lf 1153009474127659040) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3383707))) (node (node (node (lf 113261375897734) (lf 3375445) (lf 113261375897734) (lf 113261375897734)) (node (lf 130304007577765) (lf 9150593952646429409308) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 68726792429613)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 9371981911925203976236) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 129757136912476) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980549845)) (node (node (lf 10671579287) (lf 13087703092) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 138553901154406) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161129118) (lf 8191147083631627206676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023726687)) (node (node (lf 8412526037914533249156) (lf 9297870667660967264284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 135800424103968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 882802289357127728) (lf 130307497435301) (lf 130307497435301)) (lf 3473689))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 8264898035527627112476) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874311) (lf 882803945067020336) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003056068993060733092) (lf 891809488611885104) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 61027123601455) (lf 9150611967044938924060) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132995624981) (lf 120956614574106) (lf 51132995624981) (lf 51132995624981)) (lf 110016824868412175078228012)) (node (node (lf 85232590957988797898440714) (lf 3309953) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 8412616113201252728878) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 130856782774366) (lf 1794139) (lf 1794139)) (lf 991351)) (node (node (lf 8191210140627843104918) (lf 954870335869190202) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9395658764) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 990873288056635412) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985951))) (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929636) (lf 6862972507520915324956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 876635) (lf 1112510067527876678) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 9445723865418042146884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 123155906297886) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 140748226822176) (lf 117112149942421) (lf 117112149942421)) (lf 13503584176538181550126)) (node (node (lf 15944730714125) (lf 878304192388087836) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 123157785346106) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 693631313797922828) (lf 14698569883) (lf 14698569883)) (lf 17249018089)) (node (node (lf 106113677910169) (lf 954873085252239432) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 16577331248) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101321377) (lf 8191147086930162090010) (lf 15101321377) (lf 15101321377)) (lf 70926889590881))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432255140) (lf 8264979100320919928860) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315628109) (lf 81373255860236) (lf 7315628109) (lf 7315628109)) (node (lf 128108608659657) (lf 999920069864292432) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2080579607) (lf 3342701) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 125355600674856) (lf 105564995944616) (lf 105564995944616)) (node (lf 12618104419007622332438) (lf 127555160834096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007267)) (node (node (lf 88521223397525) (lf 954870334661230632) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845856923) (lf 9372081002112122585152) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715324264476) (lf 8117450174931155845132) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816731)) (node (node (lf 15235063971) (lf 15302418532) (lf 15235063971) (lf 15235063971)) (node (lf 811075) (lf 16577790056) (lf 811075) (lf 811075)) (node (lf 59930162520133) (lf 8560172043696106668064) (lf 59930162520133) (lf 59930162520133)) (lf 1157564759124410592))) (node (node (node (lf 81000834017453136196747268) (lf 3195211) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020201997) (lf 9298059818845317169180) (lf 3020201997) (lf 3020201997)) (node (lf 6510223439) (lf 90169885884436) (lf 6510223439) (lf 6510223439)) (lf 16040960235)) (node (node (lf 1261038683667218452) (lf 3408249) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1098979476296319124) (lf 7822284272944942678060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 129755660517446) (lf 16711868569) (lf 16711868569)) (lf 8389566565)) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389140525) (lf 9298185957018279116896) (lf 8389140525) (lf 8389140525)) (node (lf 52232909938719) (lf 8191048004439824875540) (lf 52232909938719) (lf 52232909938719)) (lf 141304224719085)) (node (node (lf 99517413499043) (lf 123155503644696) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276495052932) (lf 1112519959240359948) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497681093) (lf 7231916400593078714404) (lf 130307497681093) (lf 130307497681093)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 9150341751067296202780) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 1112497972765573188) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 1044931877553176624) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 82814444134824463330082835) (lf 3195229) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 64327672045589) (lf 130852219371546) (lf 64327672045589) (lf 64327672045589)) (lf 138554371817700)) (node (node (lf 102815008776339) (lf 878307490654584856) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 140753058660456) (lf 6241869851) (lf 6241869851)) (lf 2040055)) (node (node (lf 4362346527) (lf 1116999922454822970) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 12013699092) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 8191345242015231868948) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106334))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 8412499009715336232988) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 120958292295760) (lf 1925327) (lf 1925327)) (node (lf 57731273498665) (lf 990900775847329862) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 138549069316126) (lf 4362477615) (lf 4362477615)) (node (lf 16443416773) (lf 11006509092) (lf 16443416773) (lf 16443416773)) (lf 140203773255855)) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 136351925076026) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 7305631306099873546252) (lf 68725718605909) (lf 68725718605909)) (lf 2056315)) (node (node (lf 123708011454621) (lf 1144024269602144328) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 16577511494) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474209) (lf 8191246166121964421146) (lf 141302345474209) (lf 141302345474209)) (lf 14167680482238421467232))) (node (node (node (lf 882795696851353733) (lf 3178821) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 102266259734690) (lf 9371783744745506291740) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465223) (lf 96766418878476) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899593) (lf 1071978764487606352) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838659591) (lf 3260783) (lf 5838659591) (lf 5838659591)) (node (lf 1482931) (lf 139649252048936) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 108864805060676) (lf 14967038103) (lf 14967038103)) (lf 2023603)) (node (node (lf 121506572230805) (lf 11274616843) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362559517) (lf 125357748158536) (lf 4362559517) (lf 4362559517)) (node (lf 139103053717661) (lf 8117459182130410602508) (lf 139103053717661) (lf 139103053717661)) (lf 2072701)) (node (node (lf 55528088969251) (lf 16644595832) (lf 55528088969251) (lf 55528088969251)) (node (lf 1859779) (lf 16577822828) (lf 1859779) (lf 1859779)) (node (lf 59930430971941) (lf 891800692518862880) (lf 59930430971941) (lf 59930430971941)) (lf 1157564758855778496))) (node (node (node (lf 11544002701) (lf 3342667) (lf 11544002701) (lf 11544002701)) (node (lf 11879686309) (lf 9150539909450900865052) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 9932767252) (lf 5839167571) (lf 5839167571)) (lf 16040943843)) (node (node (lf 10268893333) (lf 3506553) (lf 10268893333) (lf 10268893333)) (node (lf 516135) (lf 9298023798844391161900) (lf 516135) (lf 516135)) (node (lf 16711852233) (lf 14898937936) (lf 16711852233) (lf 16711852233)) (lf 7852564533)) (node (node (lf 88521357615255) (lf 1144021519413788718) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389042205) (lf 139653010145376) (lf 8389042205) (lf 8389042205)) (node (lf 105785658228184424664121374) (lf 8117288049742616723476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131228)) (node (node (lf 125906229469349) (lf 6420178592157042720796) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 1112519959777230868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 891802891542118436) (lf 130307766132933) (lf 130307766132933)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 7379472334386467536924) (lf 15503581351) (lf 15503581351)) (node (lf 647245) (lf 1112511166905303108) (lf 647245) (lf 647245)) (node (lf 131407277777095) (lf 8781650074967428808752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 9298275991627431346204) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879316) (lf 107762877497376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 138554371768492)) (node (node (lf 981886983952629915) (lf 1035935126880305176) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 123157382692916) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 5682263784414951669772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2039929)) (node (node (lf 6509830173) (lf 954870336271843392) (lf 6509830173) (lf 6509830173)) (node (lf 12819226783) (lf 12013797408) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 7231844337501482516506) (lf 70925010214945) (lf 70925010214945)) (lf 9408965512754617893054))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 9371729701549977747484) (lf 128104984289445) (lf 128104984289445)) (node (lf 128657491869890) (lf 129754385449040) (lf 128657491869890) (lf 128657491869890)) (node (lf 66527500738633) (lf 8191345269503022563398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 3211625) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681343016) (lf 8486313014205142695976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330671253) (lf 129753378816036) (lf 121510330671253) (lf 121510330671253)) (lf 1144045712696787118)) (node (node (lf 51129505521685) (lf 878294296917508126) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 8412616123096857378880) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 8560009903114404757516) (lf 53332555767837) (lf 53332555767837)) (lf 8389615675)) (node (node (lf 8265006124671624773784) (lf 14362894422) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 2023504) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1153006175592775706) (lf 7181475939) (lf 7181475939)) (lf 141304359002337))) (node (node (node (lf 1237127) (lf 3293509) (lf 1237127) (lf 1237127)) (node (lf 128655344124066) (lf 9298023790048298139676) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731143) (lf 120955675049996) (lf 7449731143) (lf 7449731143)) (node (lf 1117020816129425576) (lf 9445732885811436437596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8486313016404165951532) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 127556503011396) (lf 14430150857) (lf 14430150857)) (lf 1859795)) (node (node (lf 121506840682637) (lf 1144021519011135528) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389091381) (lf 139651399532616) (lf 8389091381) (lf 8389091381)) (node (lf 1135028616763703452) (lf 999876089399083020) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067565)) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1112473779751305228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64328745918501) (lf 990879885126402080) (lf 64328745918501) (lf 64328745918501)) (lf 3318163))) (node (node (node (lf 13825720454) (lf 3260753) (lf 13825720454) (lf 13825720454)) (node (lf 15906218149) (lf 9371909845535072895004) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 130851816718356) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 123156845821996) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 17180917840) (lf 15101141145) (lf 15101141145)) (lf 16712114389)) (node (node (lf 122606352326807) (lf 1008913530995081268) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900732827557789724) (lf 138553766936676) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 9371954918371161194702) (lf 7231916391796985692180) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1139548161054703836)) (node (node (lf 6641602578041397330052) (lf 8264852999531353325596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 1112496870838009888) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474179749) (lf 1071946878650286116) (lf 128108474179749) (lf 128108474179749)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 745551) (lf 1112519962998456388) (lf 745551) (lf 745551)) (node (lf 9076870068535266394310) (lf 1062957271447371844) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 29139004497941) (lf 3293535) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 6641602572536254922782) (lf 1564847) (lf 1564847)) (node (lf 14295916741) (lf 122056528871456) (lf 14295916741) (lf 14295916741)) (lf 69826438291503)) (node (node (lf 18143888236565) (lf 1144021517937393688) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 9298023806540972556346) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 8117234002149041668108) (lf 14832853147) (lf 14832853147)) (lf 13872528070710259515448)) (node (node (lf 87046201075363972919820312) (lf 13087801408) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592305) (lf 16577232932) (lf 4362592305) (lf 4362592305)) (node (lf 15101321437) (lf 8707583863400931000346) (lf 15101321437) (lf 15101321437)) (lf 70927023841345))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 98966515908636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448781) (lf 1112518865097424988) (lf 5436448781) (lf 5436448781)) (node (lf 13282196222757368004680) (lf 8707863110767084290118) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7822230220957885309074) (lf 3195245) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 8412616109902717845544) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 108863462883376) (lf 1761367) (lf 1761367)) (lf 958547)) (node (node (lf 1946329101) (lf 878296496611885096) (lf 1946329101) (lf 1946329101)) (node (lf 8254873627) (lf 126456722931776) (lf 8254873627) (lf 8254873627)) (node (lf 105180088500219139439820828) (lf 8707601870102859120652) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980599019)) (node (node (lf 1335331) (lf 15033983072) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 14899634270) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 738678305187987488) (lf 15504007331) (lf 15504007331)) (lf 141304224751841))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 8265042150715703230492) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695943) (lf 130851279847436) (lf 1695943) (lf 1695943)) (lf 1925227)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 102266124582956) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 13288210502) (lf 16711950551) (lf 16711950551)) (lf 8389599349)) (node (node (lf 990879889489084556) (lf 1026927928967725100) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362510381) (lf 123159664394326) (lf 4362510381) (lf 4362510381)) (node (lf 69825498701911) (lf 9445732841830971326476) (lf 69825498701911) (lf 69825498701911)) (lf 8389501021)) (node (node (lf 88255274378863047984037892) (lf 8264843990133075312664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 98415686582284) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 107598678076773038304034852) (lf 8191345248612301635616) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178765))) (node (node (node (lf 3288604685) (lf 3391829) (lf 3288604685) (lf 3288604685)) (node (lf 130304007577741) (lf 9298167905236374257692) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 96767358402586) (lf 14698569875) (lf 14698569875)) (lf 13429788191944845590604)) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 136350985551916) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 130856648556636) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980549813)) (node (node (lf 12819095707) (lf 1116999922052169780) (lf 12819095707) (lf 12819095707)) (node (lf 4362592303) (lf 139653412798566) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918370892693662) (lf 882786896194338836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 69826438225983)) (node (node (lf 8412526040113556504708) (lf 9371657643955939688476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1112510064977739808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705543946405) (lf 8117450194722365145136) (lf 134705543946405) (lf 134705543946405)) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 8412471988117571960860) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874309) (lf 1112496871911751728) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074083391570215076) (lf 8560181059691454447664) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3539287) (lf 1812111379) (lf 1812111379)) (node (lf 1360121175547961382) (lf 9298185919634883772444) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 46734814781461) (lf 122056126218266) (lf 46734814781461) (lf 46734814781461)) (lf 13429788191944442740780)) (node (node (lf 85232590957989897410068490) (lf 878288798956634136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023615) (lf 7084387492795500675124) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 140752387571806) (lf 6376104027) (lf 6376104027)) (lf 1040503)) (node (node (lf 1318945) (lf 1008913531397734458) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 12013633548) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 999880487445594132) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887647))) (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440740) (lf 7822203199355556839452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 99740291233317385855844362) (lf 1062958375723958342) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1908841) (lf 9445732872617296904260) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237074) (lf 3490145) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 26941189365801) (lf 9371954882630858309662) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 96768029491236) (lf 14832804037) (lf 14832804037)) (lf 131407411994799)) (node (node (lf 1946378261) (lf 878307490923020316) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 9298167921729048674362) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 8117261023746805940236) (lf 16846119067) (lf 16846119067)) (lf 17249018041)) (node (node (lf 123705863954585) (lf 1008916280780783688) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 13154803780) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490593) (lf 882790194729222170) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590849))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 11745468579) (lf 8412553052910864777244) (lf 11745468579) (lf 11745468579)) (node (lf 6241755149) (lf 84671790792716) (lf 6241755149) (lf 6241755149)) (node (lf 128108608659625) (lf 1071977664975962192) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838675991) (lf 3162479) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 126455112319016) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 129754184122416) (lf 14967038163) (lf 14967038163)) (lf 2007251)) (node (node (lf 88521223397517) (lf 963877533915988008) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 8486511190180933402696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766869) (lf 8560172032700990390284) (lf 139103053766869) (lf 139103053766869)) (lf 17114816699)) (node (node (lf 1368227) (lf 1135032463510175844) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 15838576691) (lf 1614019) (lf 1614019)) (node (lf 59930162520101) (lf 8707745996286051516448) (lf 59930162520101) (lf 59930162520101)) (lf 1157564759124410560))) (node (node (node (lf 94568470126724) (lf 3244363) (lf 94568470126724) (lf 94568470126724)) (node (lf 7315234853) (lf 9371846795140289593372) (lf 7315234853) (lf 7315234853)) (node (lf 6510223433) (lf 96766955749396) (lf 6510223433) (lf 6510223433)) (lf 15906726115)) (node (node (lf 1261038684137005078) (lf 3424633) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1098977826827436180) (lf 8265006130714777223212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101239497) (lf 130855172161606) (lf 15101239497) (lf 15101239497)) (lf 8389566549)) (node (node (lf 52228882915351) (lf 1035935128356700206) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389140509) (lf 126458870415456) (lf 8389140509) (lf 8389140509)) (node (lf 69825364418591) (lf 6493974571253223391252) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 125906229436579) (lf 9371954879332323426328) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 882803943187972116) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 792723699739787300) (lf 130307497681061) (lf 130307497681061)) (lf 3326221)))) (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 9297915703657241051164) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 107764152664132) (lf 15638012103) (lf 15638012103)) (node (lf 61029808365639) (lf 1071953475720052784) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 3244381) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 136349911810076) (lf 1450159) (lf 1450159)) (node (lf 64327135043605) (lf 140747824168986) (lf 64327135043605) (lf 64327135043605)) (lf 130307833233580)) (node (node (lf 120409073901723) (lf 900827138058944536) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 8412616116499787612212) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 130857722298476) (lf 6376087635) (lf 6376087635)) (lf 2089207)) (node (node (lf 6509830175) (lf 1135014320964337722) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 12013748250) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 8560280123490093989908) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106302))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 95667980976156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 135804450734160) (lf 1794243) (lf 1794243)) (node (lf 66527500755017) (lf 999907975236288582) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516339658901) (lf 3457381) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703017) (lf 139648580960286) (lf 3288703017) (lf 3288703017)) (node (lf 14295802005) (lf 120957285662756) (lf 14295802005) (lf 14295802005)) (lf 1144045712696983758)) (node (node (lf 6241361947) (lf 10469531676) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 138550948364346) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 720652911562194956) (lf 51133398294557) (lf 51133398294557)) (lf 8523849851)) (node (node (lf 123708011454617) (lf 1026937276360065108) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 655411) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821409) (lf 990876586591518746) (lf 17248821409) (lf 17248821409)) (lf 14167680482238421270592))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 128654538801314) (lf 7822284264148849655836) (lf 128654538801314) (lf 128654538801314)) (node (lf 6376005711) (lf 107761535320076) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899561) (lf 1153043558988234832) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 6862999537914772619308) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 13153992772) (lf 14430036119) (lf 14430036119)) (lf 2056419)) (node (node (lf 121506572230797) (lf 11274838056) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389140539) (lf 9150611991234194735176) (lf 8389140539) (lf 8389140539)) (node (lf 1135030266232520916) (lf 8191246158425383026700) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8389615725)) (node (node (lf 55528894275619) (lf 16912449547) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 15973376110) (lf 1613893) (lf 1613893)) (node (lf 64328477483045) (lf 8117459193125526880288) (lf 64328477483045) (lf 64328477483045)) (lf 1157563659344150720))) (node (node (node (lf 94568470126724) (lf 3178833) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879686285) (lf 9298113862040845713436) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 120956211920916) (lf 6107603027) (lf 6107603027)) (lf 16846282987)) (node (node (lf 10805780631) (lf 3539321) (lf 10805780631) (lf 10805780631)) (node (lf 319511) (lf 9371810775139363586092) (lf 319511) (lf 319511)) (node (lf 14295834777) (lf 15570108496) (lf 14295834777) (lf 14295834777)) (lf 7852433461)) (node (node (lf 10805829787) (lf 878304193998700596) (lf 10805829787) (lf 10805829787)) (node (lf 8388976669) (lf 9298276029010826690656) (lf 8388976669) (lf 8388976669)) (node (lf 105785658228184424395685918) (lf 8560009907512451268628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975724)) (node (node (lf 99517413499013) (lf 6862900449926877265948) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 98416626106394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 8707755005684329529380) (lf 130307766132901) (lf 130307766132901)) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 7822194192156302082076) (lf 15503515783) (lf 15503515783)) (node (lf 630851) (lf 1044942877702815812) (lf 630851) (lf 630851)) (node (lf 131407277777063) (lf 990899676335702084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 9372062967922403770396) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 108862389141536) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1957999)) (node (node (lf 981886983818403986) (lf 13087473688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 9371954894725486215220) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 5903624713299868942348) (lf 14967087323) (lf 14967087323)) (lf 70926621122665)) (node (node (lf 4362346521) (lf 963877535526600768) (lf 4362346521) (lf 4362346521)) (node (lf 17114325167) (lf 10738393120) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695200) (lf 720660608143589402) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105473))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 7084360458003596869660) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448837) (lf 130853897093200) (lf 5436448837) (lf 5436448837)) (node (lf 66527500738601) (lf 8707854103567829532742) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136348821) (lf 3228009) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 98967321215016) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206549) (lf 130852890460196) (lf 134705007206549) (lf 134705007206549)) (lf 1144045712428351662)) (node (node (lf 2214830093) (lf 878307491057238046) (lf 2214830093) (lf 2214830093)) (node (lf 9150449853405299277976) (lf 123158187999296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 8781370831999322030092) (lf 68725987057693) (lf 68725987057693)) (lf 8523833435)) (node (node (lf 1008911880453079196) (lf 1117010368419266646) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 14765416540) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106993846205060452603936802) (lf 8560280126788628873242) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304359002305))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 122055186694156) (lf 7449862223) (lf 7449862223)) (node (lf 1049465172316979368) (lf 8707908158857985982556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429642899) (lf 3359091) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868629) (lf 129755526299716) (lf 16711868629) (lf 16711868629)) (lf 1859763)) (node (node (lf 121506572181645) (lf 878300894926897196) (lf 121506572181645) (lf 121506572181645)) (node (lf 3959791645) (lf 125358553464916) (lf 3959791645) (lf 3959791645)) (node (lf 1135030266232471708) (lf 1071933684510752780) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067549)) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1112477078286237708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 999887084515360800) (lf 59930162274341) (lf 59930162274341)) (lf 3514795))) (node (node (node (lf 13825851526) (lf 3293521) (lf 13825851526) (lf 13825851526)) (node (lf 15906218125) (lf 8412724189696705167388) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 140747421515796) (lf 14698586323) (lf 14698586323)) (lf 1941613)) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 9371954890327439704108) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 122060555403356) (lf 16711950489) (lf 16711950489)) (lf 16712114357)) (node (node (lf 12819112095) (lf 1026927929504596020) (lf 12819112095) (lf 12819112095)) (node (lf 11658900736126092673052) (lf 139653278580836) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8265145767599913156766) (lf 792714903646765076) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153060609204256988)) (node (node (lf 8412526040113757855906) (lf 8412426952121298173980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489772093634) (lf 1112497970349654048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079493) (lf 8781695104366632828964) (lf 134706081079493) (lf 134706081079493)) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 9150359765465805717532) (lf 57727649128485) (lf 57727649128485)) (node (lf 876623) (lf 108863664291910) (lf 876623) (lf 876623)) (node (lf 9076870068535266394278) (lf 1153029265336959044) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 1958063) (lf 9371720695450234617886) (lf 1958063) (lf 1958063)) (node (lf 14295916693) (lf 127554087092256) (lf 14295916693) (lf 14295916693)) (lf 13503584176538450182222)) (node (node (lf 18143888236557) (lf 878294296783290396) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 109963645616186) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 8559955859918876213260) (lf 14967070931) (lf 14967070931)) (lf 13872496543863466164280)) (node (node (lf 88521357631641) (lf 1116999922857476160) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362477601) (lf 11811577904) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490653) (lf 738675006653104154) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808609))) (node (node (node (lf 4630814725) (lf 3326269) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 9371756723147742019612) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6241755205) (lf 1112519964609069148) (lf 6241755205) (lf 6241755205)) (node (lf 13282128667113555558440) (lf 8781650087062056714310) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 3244397) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318457409704) (lf 109962437656616) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232641470535) (lf 11811815472) (lf 52232641470535) (lf 52232641470535)) (lf 111830139851395718072385586)) (node (node (lf 51129237020685) (lf 878300894658461736) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104751532957909018) (lf 136352327729216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726983196) (lf 7231916387398939181068) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980599003)) (node (node (lf 6644080675) (lf 1117015865977405536) (lf 6644080675) (lf 6644080675)) (node (lf 1153027619828400288) (lf 14899142750) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8634112179769926238370) (lf 7231916398394055458848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751809))) (node (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 8412616103305648078876) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 140746884644876) (lf 16040845519) (lf 16040845519)) (lf 7449976939)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 9297996777246626889772) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 120959567364166) (lf 15101255833) (lf 15101255833)) (lf 8121131109)) (node (node (lf 990878240020267148) (lf 1035935128222482476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362510365) (lf 125358687682646) (lf 4362510365) (lf 4362510365)) (node (lf 53332690001951) (lf 7231817312605183361044) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768237)) (node (node (lf 88255274414894044026257412) (lf 92369177608216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 135799081926668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307766132963) (lf 8560280130087163756576) (lf 130307766132963) (lf 130307766132963)) (lf 3195149))) (node (node (node (lf 5436088333) (lf 3490133) (lf 5436088333) (lf 5436088333)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 107762474844186) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13429788191944845590572)) (node (node (lf 85231410240267290920763402) (lf 3178881) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466535) (lf 138550008840236) (lf 1466535) (lf 1466535)) (node (lf 1117010369560772760) (lf 140752253354076) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16443547861)) (node (node (lf 14966579355) (lf 1135014320561684532) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 138555109113976) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 8191237155624174780436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747966)) (node (node (lf 8412526040113757855876) (lf 6346436651858344083484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1112518861070893088) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 8560172052492199690288) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p30151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d746148c271c820cd47214c2382f2308c6128e391c760cd679a82a30b4e1e1c3e481b9066a0c326e7ce350eba38f26a8cdd30eba373a6a6cd4d08ca1d342258f6d02aa35447178f711e99354628b8f169a9f145c2cf87870a9e15d426b87c48cdb19bc33686d89a9b11946a78d4d010235426d6c7550eae38da6a8ce310eba38b26a6cd510eba35326a7c4651ee636b46a74e3384aa009c03d4dad9b5a1d34210841d082a145c2d085530a9e046c0a98149090238fc6a58d811b5600d40438e3300c938fe0408c509c671f743f088f111c220043f7810506aa02a26a7ccdd089e353a717c8d71c66115c71748d788a2113c71f487d91ae21f2773c5171eb63b9c2bd4f8d8a4604527c5c1c904a93e2637887749f0f010c139806e9f0b10d47c1c3cd0db13e0633884349eff09cc75d4f7d828e01a27bdc5850a813de60138f509187108420e84151176230c478889f10021f94080800500c911962328cdc9eef0b7405f4f759e6a06e27b9cc9700fa3142785c421083a3c2a7b7cf6f02053dc600e8f6a9e97233c41d4dad84c2097c6a847e790821f9a6c1c4a70aa111962328163089e11447b6817902de38fc7a58dad117623c44008d831a9f02046a74d838896108420e8f6f020604bc0938e351d32360a7b7c339053e19c412a802700ed3db60418c969ed70a7c03b4f698a2e055c2cf8f67895615427b2c7830d692236479888c9bdf19c412a802f086911962288def08c93d8e7a6801d00e93d864608f5f9d0215027aec5170af53d6e28b87870b3e15ea6f7c25704b209846f78e411eb30a7c3388eba88cb114420f841519ca1a0c46088cf112211940408083192e112c20e841500ea01e4012801d00ae01546288ce717562eb47a682a319be0c3429d85410282120408d8c6b01e202ea7abc13b0a813d561e380450bea0f827a9c0910eed3d4633882549e9f024429181129e97107c20a8f4b1c793d360aa80689e9709843414f498e261c3c2bf4f478e261c3c2ba4f4585fe1b5c30f48b991720f527a1c29900ed201e46788069e83070c1404f3f8386095279ec1c303f13cee07984af0122012405d4f398d063cde79188929e6b0eb41d9830c9ce739cc3414f339e4e3992798c615081a0fea797c4ab09f9209e44f88269e5b05e42bb4f2b809212d41ef4f298cd610d2793c17302ee0c32792c449006a019473986809e47227c461457d80960f8a2bcc57d085615e2790c42d086615da76ac70f07263b523c8c70f0f213c7e3a0876e9e3b0ccc1214f1b859a02bc19382e49e3316ac2a94f178b42154a436c86d084d3c5642788709e270e341dc4ef18902153a47bcef111ed3c4647988bc9e1f23e447b4f0d835a0ef2785c0870201213e479884e9e13216445d4f078202383673a87dc9c0f1f9c4208856906b23e441a4dff9c1a381c2008dfe9e0b0c941214f03841e1882780c30501f13bfe2ef86d89da31c341998ed09dfb1c34327872a9df71c347684ef989361b62440c7050dc239b438f8ef1110120b60a08d268fb31f644164ef78e1e1cec3c64ef591ea21f2779c2cd06461bf41724ef191f2238a772c31f0e0a3b9240ec8d510393bbe42288e791d2239a776c6f90ee13bae0738ee98fae23b2173c2cd05cd3b9e39d876e9dcb08a438f8ee3903a2354475482990522392770c4ab01813b7e37e877090931f6442447f991d21fe276ec70d0de63b5c17b872a9db71c3437b83290e55235e47a87f68fb71f6c46b86be9db33b143fa4ed78b721882414c8f510513b563a38790905f1f6c41782f0916723e44594ed38ff223a44224ed18de21caa767c6d306191fee18e822901ce207446a87fa9d9b1cec36c42958e1e0e5c3c887930da60a541864ecb997e32f42008cba8ffb1cec3b847d78fae1ff2764ccad080232a2763c2cf0e1e1d1c36c42e3859a0b8a762c8f911013b0e39d878e9d83314c627840118a13afe3358eba9d7b16ac079815303753aee0e1824e9d73070410c47f1919e1fc23bbc51d02250b8616682e08ee71ddc36187729d6f1be43ba86cf0c01182637d87748c071c4410885bd0c3d0efe30186c50c110ef61df82f507793ad617a830304812dfe59f8b7f0f3a2e02759c153096a1542758c09102253abe0aa8ead808a01a2755c7bb071a1e42754c33104853a9e0a88ea29d4b02c4751c04100d10ec61d883ab06193a8626583f89173215431f87d58faa22e274fc27f008601aa74ec8bf10a323844284e9b86060ee274cc04102ae01a274bc04507c1208e178882311d220c21fdc3c907f53a56022806a9d270cac19881b8916b22f447988b49d2309e4035482591aa2092122c20f0c4508fe11f82f704893a3e10a85b90c3d3a361988e689d170a443594e898882172c3404e8786460eea742c5411d071f8c740c8cf112139fe1e084410bae00fc1ea4e7d90aa205e44f88169cf71d743424e798a5a1a1273bc4c30d7e220c47a88d890b323c442c4e6b87321cec7354e7591e22002739c8c3113e1f92738c7e1102b238440a4e6f8b9a1a02453c8a9114d39b623684c29cd71c3c2b987b50f2139a6388820f0619399e1c98747068d3996231807a9cc71c3c3558e61842a189272fcb790c5a2b22315c62b16a53976107861e81a7134406985029cb72d8c3148b669cb308e4118830c8c23016c1fe45b38b66184238cc7050e31) (ReplayFast.packedGroup 6 0x20c2409c8f3102521fe454887e90c322a443048ab91aa22ba41dc8f51075227e47a88ac906f23d441b482191f22082406c8f91019225e44f8904907b227c41e4889919e240a00dc8e1003521e647088b690bb238442e47d391e21f4a3e8c8f10fa121ae47888c690d323c444b46bf91be1afa433c8dd0d7d219646d86be8b6f22ac2db451591121452239c87908e5109e434842690c7219c213483190ca109a3f4c86b084d1f4e431842685e320c4178408d8fd2023200dc7d300351f463e8801a9f6711047d94f038e223c0a761c70f1d853bf61998efc8afb0f1c2be4edd8c863b7276bc7111dad3aae3878eaa9d1f1c4474742458e2209121fec3c907f90fde1e483f68c230f24308478d8e1e1e323cac70f0f291e3e387878e88ff0f2c23f472b8e1a1caa1efc3c707bd1e4e387879281330b4c04c42e5859a0b92310c7110c4139863888e608c4b1c44312461d8e22187272ec7111cb9187e388861e8c471c4431143f987920fe22dfc3cd0b7d0f761e383dc87cb0f1c1f243e3878e0f8a1f0c3c707c1134638984d09f4b0f1c7e84f4588c63e92366c6cd1e893cae1e38f2a9d7f09d475f4e97878e3a5a7f1c28f02de01e42168eba9fc3016422e8fdf851e01da7eec6a31fb715b47ecc8cd1137233c44d4f0780be04940438f0700c93f5e1368eba9fab0c3407882dd01713f4e11a81f89fa3012c25985fd07c93f3e2d58d829f3f146c7cf4fcd8792102c7954fcb8b563af407984ab075e06cc7938057052601dc7e4c42b0aa13f1e0b78777036e009404a83a9075e01cc7e2c2930619234644f88d09f8717842f886d89f830f1c25383e49f7f09b414781c3049a3aec21686751f7b0d1c03c4fbb8ef61a8a796c4610a2e16847964f4388c63d0a7dcc04703f13ede0de8f509f6b197c3514fb387aa3ec674e86809f5f0554137806c9f5b1be43b74fab878e129c02583de9f5319c4148824e9f4f1d742a041ff846e0c320fbc1ff004207da7d2c057054201da7d1c323065a02e27d0c17b06193e7e28c86d89ccf399c7214e2f9c5e114c22a8e4c9f3b3cdc3424d97865a0c8c05f4d4f9b2e04dc6a74d979a5e04ac6cb483385e2212c4194f898f963e243e64f9b8e4a140a401c8f310053e661398f589f1719cc7c54e8d8a06196c74686528caf196c32c85b90c49138632a84e10cad3dce291817f1ee51f7e47987de9f2f07ac11f4f95879610d27c9c3c700960f827c8c2cf1ccd3e3e4cc89a30f3e267a448c891119e214a7b9ce3502253dc60b78f529edf0ce47a84e658e8a1e42729c75d0d05366614e830c9a4f02fc0af4347859e0e441a3441d883a04dc090813b1a4d348614f8e64883b10740a1812f1a411076698812b1b31105620f841d082a1d747294f6d8d9e19bc31086b89ed3015c03b4f67859e0d1a59cc59316713d8616a80be9eb7054407981b29e9f09cc74a4dd384e610860e18252866b108419a8453089a374c0bc8cec9c7306dc0d9832d0771374e19a8dd31c7111d623a86d89e2f037c0514f0b8b3a3d9a729cf610d0538ee39387c891b30a0414f88c38ce23cfa41dc8d90d7d108619a8e3b066a113467888c3066a20ec2104e4b8082052c04880c0907720ec226817f1c96048409d8dae9c970984226844b083e107420a8e391c621a0c46088cf112233ac2a0859319ea1e1c721c29f1c8319c435a4e3988aa1134679483b889a20ec08d8121026604ec6d78f4f1b0920ee225839f04c21154226841f082a33cc72086831182233c41d8e389c831134718c75d19d5200601381f888430984461833508aa11342258421083e107420a8dd51bb21d7434188bb11e22004718816302fe365c0978f6e9c7f0b540604e3986e60ce47194e37823238d601280749c670a7c3388e329c630cd4226844b08aa373c6ec4dd38896373e14f807891870cd4229844d19da16744614d4f82423492461c3351186114c2268ced1a9e11346784d4f8a2e353c22a844d0896107c20a82611ba638c434188bb118223c446788011076373c0b1817f1c6a3a6471c4e35873e112c1b983391d3237bc22a844d1b663c2c6c44dcf8af601e403a8dcf19e538c6226875519e9374e1308d4f08aa1134225841f082a376c6ec87550d0622ec47888011c62058c0bf8d971d32374a718c5170af601e403a8dcf8d52373a6a7c44d1932113471b48c3866a1154229844d0896230c61a8e4b1ca6145c7ad818302fe353c3b083471bdd230e19a8e35118638c471d4e3d88ca1b6271dc44d08a633b2718c415083e098434188c1119e20ec45d88f110021154226844b0a2e38c41cf8cf31eb605fc7b48e3906e60ce46f7c29f1bdd38e609081331ac138c622a844d089637647ad816302fe365c7b48dd39ad6049c78548c3866a230c229844d1c61230e19a8261082a107c71a86831ba611342258f5b02c605fc4618e3780fa314a461cd2f1b2e04ac4614dd388aa11346e94e358e9a0cd4229844d19da1154226844b1a9e33ca6e9cdd31aad38c66aa807d1bad374e03e8dd89b9f00a421a4dad8a7a354644688709a9b05fc7a748bd917a23cc43847ed91e61fb2613c305076d1fbe47087ee914b239c4524c25900223c4426488591d22212611c1c303f511961e6867308690cd666e8465089611442278d4d1b9e0cd40418d50866b36b43a6817900f201d402b80551846)) (q (ReplayFast.packedGroup 6 0x44862308576a23f16942bb511d82f22412811c1792045446e2cf85529f670f047d951198cca1ad288bc48107a543c638090f0a22b3c943f45113a0de15aa888c7411ecd442e12e910aa21f12bc20883dea21b170474b510b8cbe43fc8655109808201aa883cfc5220b060403a51038a4219d421a51018a42147c86b50ff9e461fa287ec46100e943ee2908434a1f300fc2eb83d8a1ef217443150f5899e0fe2879c041029601a2785c51702ae3c2a878c1f105c543be0a58eaca1a312bc86850ed829e01a2875c43f091641044489018a1d30c5438d4fb38b963eca873c4cb21be187c1fe50e588820f4a871c5530aa21bec39e86d8a1c3103c30a50df8792103c38450dd810e42c21c9c74707261e3a820c03d2081436e13e806aa1b3149c29290d78bca17dc36c504b9006412a86ac26f00d5434e25390d188160f7a867c5f503f5433622b86a0a197175c86250c98b3a153a863c7e700c9431632f86809f0b1d8c8408f84a187115c3e94fc580ea3f1403b50c1864e0b92841d08300c90a8615082a3061942fe0e1827503f1366614d8d989f8b0e547e250198b0e406285ec14d0122045a85dc3df07c2178480d50b9810a005406090b785aa077a85ac7290cb542ce0f38030907320e435f50b182ca42be28981009eef16a42a740f581ea3dda856c0552157015c18650a98096149c292848507c93e8622a8e6c90ff05f47d0486790fe219a853d0810869429602484af07bd428e07a80ed0619221e4198886a1430174186509f810e029284ec66b04e21a3a84dc4c708fd3cc60e18f30896f1dac25b8554a13307242df5097a0ce1b6230ac45b0c2942562f68e9684ff09fc849c04300dd424613b806ca11f09f4036508d8516093a845c741068d422625580bca10f16b42a9508588aa18341f550839c0e0f52840c66920ff199c36c507d817202ec38182e2a0f71a4421a874d0a0a150a83cc70105cd41de0e48604a0eb1da434850739f3e1b643348434a0e317041ea506f90622262836c3c7086941762d5905ca02f115480b506b899211fa834c527068a045a833c09308fd419601581f8a0c717ec7c94fb99f720b92061c4bd07d902f6061801f0179418628d851d1ecd417e3358271049d417602c845d11be01dc1498f27075e416e07b81baa0b305bc03d50578a4a1b6282ac90505323d140bb81731e4e39641d782c2a0a70a7c75f50518d1a3e563b587631f3e3e5436c4fe582de3f92827c5eb0bbe3e7c2a985510ec63be27ffc1251ffd401e3358271200d413613b806aa08310fc820504b913215aa824c45d00ed411e20190429ed7118c7b5500d84ea4032822c7690d19410e2e883d4a083122c1e9503f864a1c0c172503d84fa3a5281dc7250b5e1f3a81cc04b0bf60f9281bc7cf0f9a40d639d87949dff0e4c3a38794915717ac77f48658b72187a2ecc5d911562192819c42d0d1d40c60b7815ea05f01d402a830ca05b12bc1f2502b9ece1d043485029900e109a813c5c10d1d409628680850209408e230857aa0430a3c75f501f90da202c080500d809617ec1f2866b0386403c0fe81f9064a403280ec6690cce406e24e84ad0db14066283853ca02f174420183d50c1a213442c83eea02b17bc34750138e820ea41da8f6702921dc2808c38f1ecd042e08585250a4e094c0e486d8a01f17dc34986fb07c9403605b82e4a0171bec3b850098572093a803c5ed0d1d09e6021827900cd40160798f9b8b5e3e6a801c08702520402800c749068d036606a80d900613ffe04381009ffb05540364ffb8b5e06ca7fcc6ff09753fde22287530d0d373e2318dce8c031bfc3004ff58076078405485c109020f927f9c4450ea61a0a7f8c4cb07ed3fbe445853c9ecb11147b24fed84de019a7f5c26f1d293fa620783fa9fcf16bc2804fe5828a3ac27f1c42b051e01e27eac1451e813f4628681029ee70ed41614f71827e00d403248f180920f9225fc14511e112162f485fd0db111ce24583d88113121425f808908e53db637986430b7218027b2cf11106214c43414f41808e3f52798c26d03f13c9646886a0802f39d4286801702010bc617888fc9e0f39d42868105002f005c3e94ee78a1a3a8604381049cdb18341f74e4387de1a84468885e9c67012425a83e49c5f396416148b78a2622da078c0eb01e20c32482c2991207118c03c48f9885a093a47ac45d00b201ea479c02704a923c604880ba91d3146428d85e90db1086630b821891c319c47a88f4104a1185630a83fa9083016442048df88ba016403a48dd846a0b1246dc33911af118c71948b9878222e246ac45f1dcd233e3658f6c918f017c79240d38e26034a45bc0351e0d1e061368fe28cdf19bc7b2470988b23a822d9c7090b650f4e1e083d287af0f041eb43d987820f621eac3c107a90cfe164833e89871c2c261477f8e1639b238ec7050e391c8638287208e371c1438d471f8e0a1c7a262c70b09891c1e38387808c571c1c3bf410780c2041a07fc06101fd041603081048207018408143eb87860faa1f7c3c307dd0b6e314862a8203018408042c7858e0b6a1f6c3c307d9019602f8064915f05147b8484b909638ba456c4631c8522a62308f729097113446b484188b63cc2046c84b011920e642588388fff212c3ff42f191d20bc241fc841107d2066420881890172104405483191e6) (ReplayFast.packedGroup 6 0x16148d0470987921c2272ec5b90c8e397293ac5a10aa13d4e0a68f52a4e70e7c1b850cb84ba432a864c517219149c621b8451208e3c5678a8468a1d704d4875526f8bde07e2936c60d117149ae2008e7ea4d3044c933c42b00e9499622b9114a4c702b401852618cd61a3a870c05921c1497e02c90de9f070f2c7c1525da29a055c02080910a3a392c05d85550dfa0c9c13982e2a1bb047486e525b8296353284fc11d213d1af602c86bc9d1719c474552598786141c22987d2a4af17041ee502d809240b28a1c523228549562f691ec9f9f14740a48fcea4a7141c2a152518cd6093a800c10f2001493e02284a707bd430e28390c2a49b10147d048cf919e3d9a35bc1a522e51ac635b842d0d6147c62c191b1111647c2925c09102211ab626685768d531aa43568434a3030a448c050c18abe03a205ac703016a4302924c6df0c6e491e18f871aa48b1a5c315524389560b92917c381245d490627880b8a46b1b8c91a523f864648f637e82e2a47702bc0ac471d8dc61c7291cc3970f2548de3978706a46b3bbc38e4ed39da60382919ce7103bd48c639c8706a45f1ce42b08706a45b0e2c1dd522b86520b92914c3290dee0b8a913cf4b0fc548962248064a44721444315221865e1ee47894fd98d4a3f642b4521f87421d5c3d7521d899615d290dc059006146ae1e491aaa433010c90bc27300d547fe1d091fea42b117402c88df07f2058c25e856aa42711840bc8f62a4230c9c170520f8106371a8fdc05910ee47ec46884250d3d3fc622c8ff0a35310e48d4520d9aa21502905c4310061482614c9048a40f0994032512fa25e11a247cc26f11f1200600e8800a40b009c30183fa88cb187431186cf1f16119418185231ecd480e2dc861ca403037c2c081b8a3ff1d5c1b9416d812a05b4089461580b218528fec5f90bce1b627eec07500ee058c1418fdca3f7117443b886f11a221a42b6856902c612f403d83fd0506182c35241a38346237a8fcc75d0cbe39ca8fbc451086e410478a9162884309d421048f9851e01ac00e802111f201da8fac24f04a60a3481551f38276161c8f8c507088a3e9a8f7c44300720f4a8f6c411094e0f728f5c74d0cf947a62f285f71f3e153a8f3c1c30499479603a81b900aa015c79a512ba28e06e2850c5ef0d293c160b788de8eff05e446f46bd8792102c384459f83f207f41078f048933145c2cf912a8927145c79442eb89321af424940e981961dfa070c0e905d6038238ec3150e393f9e3928fe680b7016c8504ae9829e454a572cae507a22ba28f1c04507c9034e06984faa3c300ac01080bea3bf088c8eecee30e3d308e6118280a3b70e2c0c282f90775476631b8ee4a3af016422e83f8a2e70cb41dd4f0183a607541bb4ee1865a3c041dd482990520b1a706c6e10e3935062a486fb0ed92bce2428aed80960f9256fc27b22e52b6e16682d31dc12b5e0438035020a38340324acfa3923502423caf508ce2bca412c82515da2b5c1a48ade904b209456d835515a120961a78361159d1a1e41288468cff19fc20d8686a3ab054c25a8049018146f68de8ccea3a7087c5624e678856147473351d18882172c20383d4a39f381c0324e7d9cfa07828e6c5df1f3d472e389870d09f9399e14f8077004e3d441678e66a393097c1328de89a7b096469e51c79f3e1d9c2548556a38b0b640938a3ca3870e541c88f50a38312a47cf51bf880633728dec407080a33328dac03d231146ce8da91b2a377087c65a50e98dc643a28dcc631151546de388870f0d5d46d68da8ac90c722dca8dac63b0c6a2b128d9cabf169a18dc5a943f389a20fcc28151b18cbe11443e951af82c612f42b751ad84c61a0a8d5c0590e1146a6283844f1061469e1a083450f1d46963a0880ca3473a042a251a18ef615b2469c7e711a539ce2248e7300c9467e0a48776a33b0554848519b9dce466605483550a85465e3ae8542a007143480151958cd6094a8c9c2771d29225641f8894a323202c44a518f9f223d428c6c7dd00c9462e1e988910a79462621b83d2a30f1b7c38c5185842a187a8c1c73d0e7e10d2868c04921a10a8e151817700f146063388fd6a2ff1b8c38f517d870e3d9a8bdc1ad0775412602c9048a2f31cbc31551778dfa1d047b382f5071e3afc171480d82120d1a0b5c0e702d620343fa51758e4a16bc27e51738cca1a428b8c73b0f213dee2838f7a9fa7012c0e185f51fa545be7cf87630a9d44a60259128a1ef0f0c87b516d8b0611a27dfc7811f7d45ae3a08252a2d309b40e184330a3a146c75d8253051a3d9a8b3c77b16d945961cc8794a2c7163c23451618b5244aa8afc74d0a9d45762a5806ca2b715442ab85050e9a45663e988bb0d053a460218e909e433c842ba83990f1d20ae40e882aa2af05e40dc4fcb82a63f2a7e3c1491f8d45560a491538a3a15428a8c4330aa1453e02a83b0a29b01040ab806ea297126c2549080a293052c758514781ee03bc1865145884e3a0429d5143828a05c4758514182de06ca89fc70d0ca941fe34a868f0e7a41fa89ec5ed1c6544ee027913988c205e403a51378ed216b42a984330d1944d61418078a2670ed40dd5131876a0b12897c7d310dd206640c88c4a1ef3e8432f90f6a25b11fc86b512b8ed2153a894c5fb1f81449e2fd827b07ca407434751258a4a11fa891cd510a89))) (q (q (ReplayFast.packedGroup 6 0x167478585170aa2153c636811b0e9a0e7c16c83771e96230433f4ae9890205fc291914918da122c675859d15d13ede32f91589c97197c41fc3770d0620fc4624011997e0f3c0088e4b19ba3b2464c8ced1906114c79c81650a2633cc7db8e9919d6161c8f9888b10d215b43bc88ac9f6f320c12e85d7007e4aa46368809023a205c41e829f073e0b641b881df06723eda725ccbf079e33747648c9919da43e42eb84811fde31b402080910296392c05d832724ba33ac949923d02761d745434fef890209742eb8c99091633ac0a7851d15d215542c085a90e9a33d41d2867f118222243d787790ef622b46794011888232fc1e08f991096004464c8ced190633cc03085130cbe1f4c436888b10164aa47f792eda3e633aa7f7c1571f0d00462208cdd193233b4679865f002231b497592ed19d5004632f8043088200f49778ceb0a0e161c7f7848b08e604d4008853d0b82223c0e182730fde07f416a80a8a5df010c87652ed84c21fa2971d2e30b521d843b38ef915d14bae255925ca5d30184289910b8782442a973c7250b52037c2814fefa4b2141c2c3813509163fba96bc0130802444a117d16310dd07fe11781fea2270604708c0831979374e28e85549ba3185c75c40139ba2016496a8c5321be33c422e83ff00b20fec309860b07f212f430a83c9078211040098dc11c16383c32f8457099e13246e98de721f2175c24092d71b4601840b2851310da109c889880b1136382486e856b1aee16042c681570aa2471c70852d784ce115c32f86810fd222ec704886b25ae1a7c3bd8e108027004c67650e380c24b9a85bc1650a2615aa009c45d07fe01641fd86130c160fe430a83c9099e13246e98cf300263ce2814c0610a2640a486e4f3988ae197c22083c1195a320c1e292a51175004e22090e300251fa68f9875d1e71004e22b865f08820f046568ceb007e43e42eb825d078a141c2458481117e3c8c3f48c6d102a004c85b8e4aa1c7115c32f92d7029e147421a90e309a615543a682610d0622ec435869f0ef633d2973c51322294b5e0a7851d25ad4b9628e8114a227141c2c39112a5c7053c96dc5a923814a9603092a4a52f148c94b52d59ba211741ff805907f6184c30583f90c2a10dc96f92d5198e3324228865f21be133c2648dd3194e175c82482830d42232478882670d01374e02c83c904e6010c0e192db0062366411b81f903ea17cc16e86d9013219d46e952d587fe4b54970c08319414b5602c90df0c2a016422e83f907f64b8430584cf0cbe114421b808325c64b5464852e38cbe09cc02181c325b60a0c6cc86a1046e23240fc8f110b82098434052db80b20f24139804303864b6c01852e18106328a6e9c2730086070c6e98237068a07e42f986d8a5bf31340418c48a5af16a48718434a5ab0f1445d886b0d420a0c8244e5da5ae0f126ffcf110789374672e845d237e0f3c2038dd1010637fa72ec3ff079e4b6402c83fb25aa314c2cf83bf047e33bc85e8cbf195a172c8e9459f84e6010c0e18f590b3e16e472e85ff0e0207d296ec29f20914b5620392d4a5b723d4126810d872204340c252d9a5b246fe8df8ceea5b3101c2008ce2a5ab4b540418cc4a5af1a8443588baa383154c8e08556a5ab32642038c9ea17b33c42038d08a167147485e41f383e642ca969c1f71de60b12832c01f20c94b460b0929702b94b3e2218039025a4b2c966ce8300c9441602a9104a597143409685409f8b015c7e252c98e221c4c02c83fca58f05bc08a52b984f617bc11a913f03ee0b3495c52c5828604f46b652c3825604f46304e0780ca381c1e952c1852e05dc03952bf8a1a141c6434c25a082309480152bd88a2113467352bb8b06163c68352b9a0664ae41498297205e0ebc11c82c4a57301dc03c82bf00aa05dc72c52b7889a113c67052b598c6326c959d0411c0e3dc2958cca50b1e326a0c0c401192d03b602a8181099a023c07680dc9bc7160c2c78de29adf377c09f8d6e9ba3101c2008dd0a55f33dc8d58cdea55b1a34219854ea557114423452a998da320c86e8ceca54f113c952c5130fa5040e289816502054a8e335828f04a14a8616982cf022d4a7e2c585951ca94a7603a817b1f89489e230817f00e938d6032922706e11dde0a4816f1c6a1dda82bc52720ad40461299011049d45de0fe91770d254a6e230817900f14a66011802f03e94a5e0488118a52b10b434952938e020b8a948c6c30d9e1812817cf27205d4a3e38980db061944fe388913ea51b05ec72c528b864648b2944c66b04a6108483b40ff824a03fa7ddc4571f7547e6306877b16f946c637c8604a35b09ac8fc50bb882242ea085c43302153c1e0308f06802f018400b517b889246b256bc12515ad458e21d91b0a1cf11448b15017807e405a865c45921cd02261e18088a08f0c8c8bd5015807e411a2dbc27b20290f1622090ca85970f142db408d85960232239c03d08e537be2318dee8d6f0e2c35b5231870248c27e9c26d1fa5443e024910ea1f3110487c517f862a45fa151c4630545426e28f909a9ee3111c7b84ee782523b9a7d8c4411f620f52943c46103060e5c03d44218cd61082942c04507bd42663399098a5071bf478d4efd8de63bf2940c42d0d2149fe61283d49f733ee40fb527d88063e8293dc51d0292154a93cc66b0d2149de283856aa343) (ReplayFast.packedGroup 6 0x315c23081790b4a44e4882877f2536013c02b8c51089a11a41f6858f097a317c2bc8f35072e44aa0dac44f22d9041e62d8b87171610dc00183c10b56041c457815301e6011c2558c471f92155c05d80bd00c21d341308025011e0b7416f81b518ae113c2898fb718ba109c43884690b12317c75e8f451e69109e5c38b8b1e2219fc2e5829f1eb231640f48dd0836b05e428b88d50af606d494387b71d85041e62d8b87171610dc00183c1188a00f485c8c57089e3ccc012804f00ae01646288f6f188e01842898087020e451c1518c5d0cbe458c0ab842710de216c403846907da157c11bc1270201041e799805700aa000c622803d2172315c2d58b871716041c793830d03720a8c1d6838d18ba317c2c49166820f000c62d8c45007a42e462b8f33004a3dbc623851300c20164628805700aa113c2d583c1020e3174985916318b2213411b4f6f82de467a11bc729046e00f496f47c98e9a1f22083c05918a2013c0138c57089e16ac21b84630eee311c2898087236a21344288e7510b221cc1f684690abe041c14f8f6ea36b0bd402c8055007a316c21b91b523a20f542408c590b8208dc394880109fa236426886d11ecd3cce0018c5b188a00f485c8c570b562e1c5c58f6b18ba197c90c8f3301ee03bc6cc455b8ab611a2799c0030b56311462d803d2172315c7b58c5d0cbe4864227843707823ccc9768481231221349528c4702de05240d952eda5da01d40d9842b0292153c623874d00c2144c1308fb6a5db2e1c5c581731b313cce00185ab188a316c01e90b918ae3dac62e865f24320a0c7998c59089e10dc1e082f905ee08dc3949315236a4bb4240840f0a054c5617b82f9170e2e2c42a884d11a24a947dd8c4718be05bc7ba52ed98b6000c62b8f6b007a3ccc62c85ab25bf10dc8da83d50902170427e84d10daa189432a5219889e10dc1e0807700e6058c0b78c4700c2144c04392a5084e213440391b50202120408d8fc89e67113c21b83c123a221347b58c5d0cbe4c2c9528c511e0a311a6e8cdd11e6542e62d58b87171610dc23081791e5a145c356857b097a132c628844d22724a6c00e8027009e015c1cb83ed061a451c42d8e930372213c19193149e1702d417286fd0aad39de2c1844f1e2900461c483b88007004496f8003264520fe22083d51d3a1a122cfc3a11bb5112e32f84550fa5055e32f84551061047624484831ced000e65f8c9919e20f3c998884d023a00fc656815719e6197c001844b0b3d000e01f8cad007a31b40018441078220fc3e98ced0a0e09cc8a68cea82af00fc994411da66221546788cbf023a055a1b8c5a90aa5055e79192191d91047699888531d02213473a8855107a205c6788cbf193204746768f99195a175c12e837119064aa4976804102ae12ac85c812121610476998885519e232fc7cc811c8b3f115c22a8ced0b3e337241fc03d18da000c656804308820f04785925b19d6320c2868f9904e6070c679865f0fa620fc45d81fd0b820984862533199e239fc90c8caca65f0984995c75d1f6d4ca67cc8caca6474b7c6295321871a1e4a41fc2d504c20e7c3ae813b107d127e24f9322a5bf004496f932126524cac664865f265e4864653532f807e4cb62eb82671f614cae96e932119264ca421b8cbd089a3e646538e7f10a221cc995911319854cae73f885110e610dc9958cc10b2211a2995c4630a2e3e0614f8f81005201da8d1d1a310a54ca69908cc6a64f186c1fe532581220612991c0932135437e39286548b3f016426590df0b3e0ff2990c083194248646488e7f25ee213420f865d0cbe2164651829f08c6412403b8c97009e0fbc30586b28d471a8c2bd530980c24c2298fc5831939446e28b911aa63b09843ae931b8cbe1a0a351c77905061a8a79ec04304e63cf2082c12302094c660278076a62f10b403b52a780c24a9a98ad07103f54c4e2c08468a6231f6c471530f88c61c3c388829f0ce21ae2986c17f11bd4c2e30685cb0cbe11041ea8fb1117221541538f24a61314348b1530782c63092117c22f08d14c1632f92f6a6072154980cf230cfd407e043901ea5ff0e2c1db52fd8b063d7a97dc5d722b14be60cc84688e373b8c38d52f7807e175c12e8fb0844f3b8c11352f58fde028a821c03f20854bce25e800107d934ce2308d32a5e3118403b52ef8cbe4a9296bc0cf06194b5642c8fa0a59300c40478d98a4e72d34306920316a1043603b8429085a1184018825500e6035606a810ca4bb21fc7a951598cbe3ec2889c44f0b1611a2008c01115d22ed459cc40117592ba622e92c880232ce4574801110a63a044268e7510aa3c8c65f8cf124323b24889811d907a3c8c64c8cad0bae097408e8ceb1fee456467a411da4ba320c78585171bde31b419c811d05b249ca92ec29f08c605fc03c51499f2222b2889c83d193232b4676837125523a64976437184ba0e7c8f98ceb0a3a4bac6f78c6d067204cc16c83709fdf09847294e3788c205fc71b4ec9995a0f146794b3998a62ba6200911315d24b52008c01117622ba65d0801381062e52008c01325ae314c6788011088232fc1e78cdd1932486476490f90bae09742408ae9190601847f78ceb0a1a048c19a839f0eba442c6799149167245663c388ac967333ac64c8cf50ee60ef459c51498b02168c2a08cf511263c8c7fb4fef84ba)) (q (ReplayFast.packedGroup 6 0x407c6c24237810e08da3e4c54700060fcc08387c902c6309414f81518a1a3d14231817302ee110403b8bb1176a31b4012914702a202ec05c8f4109023ccc65690f90376214c2c0812f0eba3d7a3e4cf4d19d50406043812705b204048b6880501be4bd22a3c10719e114fe32f90411d3a3fba1f9cc53020f000c1e08437020e1fdc1ff840708020fcc2a3801d1cee44e46628cbd198e31f466186b921c24124030844f0a26182c66482830a7d151e7be8f4d18fa331465e8cc71982018402c845d21c21dfc82483fb257e33247b182830c1614fe32f911487e714fc20083ff086e0f043e4801d0066008c02180411cee44e47b183f30a8e117446f904907f605dc141860b042a236c5e890e3257e160c90a88991e2237fc64683c518f537fe44683c100c22f1c418865f18e92f4614183c11ffa055412b824b086a14145e8865f222a1a8403088c91bfe31ea46dcd051962197c72e454799c2339c64092e919550fce29f8f63227210041ff84370782343c64590bd19ca2f245e68c731a06018428986b90c32184c22e88df20920fe43058f2702c605cc14184c901ee1ca488a865d07e633ec2c18bc72322400a1f9c5ab02aa470421a854707e51f2629f840107fe10dc1e08f7d1e9a3d8c3e4918911b6016422e88df20920fe41fd8163050612f4305922321c64afc2c1856b113222744689219191a49a632f86a0a43322343c450e399fa321432f90e291b710dc1e088db19bd46267a68f7d0ab21dfc95788db99ce320432f930911763fba3e4c53f07fe3d8c7a68f7d080210dc6878c8b217a33945e48bcd19f6143402c845d0efe237c82486b907f2340c0b1817702e60a0c3058619097a4a3c2c18fd924ee1ca43bc877b11323444446812f0b5e3cd43e485408a7f101c20091891faa3df47a68f2524324afc9348f4d24323df47a282a325ba2eb45d591471902160c46d815100ce095c7cc8f6b195600942eb80bb0eba04bc240853f25bf3cdc33f48db8b0610dc6358bc7111639d48018ee702c6236a934cce121c2340290cccf921c2337a8c4d0bd21c2339246ac0610a26197c46a501f82a23e1a7f4d04111222f1a7bac16311bd39de00e801f02de051c93441b180ea009405c832303612f1e286848b025214f251cc5af1ee922f645e84688fef000c08387f71472331c7b18cc90cbe2f1c0198043265a329a5e3c43707823df47a68c7d19824c24426886f208211a40da8c670b02330c079815102f206ca51cc463198e3fa46608a39003a010403a8c6702c605bc6128c7c947310dc7be8c7d0a1a3e6414f8ca7253639fc661875d025e4bf442947f7886e1fdc73b8a39178e3d8e228844f257a1dfc6824a39886e3394687877f11be1144681816302de28e46458cfb0a2630942c181b518e621c4437804102a2213c4348067242a09cc2078cb52086342273bc7f7086e3d8c7cc829f1ed64a6c824801d19c232ac7a68e7f1cee337a7b1d2dd19c91fde21b844d0fee46d45e3cbc7003a010c020913925be3d8c90c81b510e2213c73f904118c93d8e5e380410086008c019801d003e10dc7fe85ab02aa3dbc12b8f6308563f242a984810e9a462442a8f230d0619fc32f85d7196d3d8e7fe825702aa0f047b1807702c605dc14d824b086a14145e8865f25ee31ec6328061024e407a5e8c5ab179e2f446468cb718ea451c16c916ca5bf32c49828d04978f10dc7be8f4d178e01aa911cd05190e33dc1309222978f0f0412b827324324b7c73f85d710aa3c8c5e352df996e31ec911c0610a1a4caa90cccfd260a32ba8dac463053e3dac03c802702de45247a8512b8e261c3c2bc4f339e8a0a8c23182cd064640ba5e5c261178f1d7433f47f7889a10dc0c383c11e662f1c5e5912b1a1e28e467d85830a0e06d4438886f111a213c8208c73008203cc0a88f7d19164a9409786610cc6150429e87570eb6120c688883b0b5e1fdc07089dc94732f345e48f4d1ffa3a642d58155003e0074019804304ae31cc7b78cb51916144c09382d922da03dc0778f0b1b3228e403b84ef1f9145b60938087036606ec0b1839b02022024402883d0fde0ddc054874d0902155a895cbcd179210dc1518f45228e3fa467d8583225621c4234512b909e4104639804102a23e647b58cb5004a00fc05d848123113fa67a68fd5803a3daa799cbc9179a340c0bc92130b4a44e494d8cfb1e4a343c230910500ae3b0c5e68bc9037206cc79a81511a2247dc6394f25853e4a6a083c003079e041c62d8fd5089e3ccc1ff83cf1faa3fa402c845d07f6182c8958c5518ba160c283865f209248541418f25113944ae22e805907f6182c21b83c118ba197c82487770506438c62350b98a2620c44644fe9879e3b027eac3ff1d8201643848c569e670f3c96e8ec09d8703dc6cc4107820e31326e8c60d0c7d23569118e7e8f131d7409785408d7311747f4410798b6041c62592f70cba197c62e8f6b053e109e0138281049d041e62d8b87171610dc001810718aa109c6228dd1004a009c027805500ae0164628844d1d86315c0da887110de3c4442c83ef0c162354231829f0ce23d4435c8ed50f123f547c84ec380ae015400180f318aa2e1c62d8b8b02f216940dc8f3518be1dcc2c7875316d5374689c8c57036a21c47888f6b11ab4c7462e4427970e2e2c21b9041109a214442c8873036a) (ReplayFast.packedGroup 6 0x110c02f83c10b0a141c861914511760f4485e4bc58c2642625e1cbc517860c32866c153114542f632f867c9ff71c3c3584ff78bae172c6594ff3884a14ea7eacc6d256633aa7becceb1d3a33ca7b2c26d04a53d8e77c8f4118d93d6e2eb93031cfd3d0609e87551ce53ce64388f1126353cce386870f0f993a2674483d49df3197c8c08cf28a63017c42a884d10ae3c8c3e987e70d0a14c40324ec9859e3d4274ec1432359381670286f90cb53a2642b87e70286019273bc5f30dfa07da72ec7250cb5381632d86590b72181a6ffc4a91df1379e01c854f0aa6120408d8e069b9f05346e94da3853e452446147f79f22235a29bc125046e4632213c65f1d11041e09e80648007041c65f81070006110c02f83c1084e151c3bf88df209233c4676816f0506098c64185130a6e197c22b8237106222ec46487f69aef3cd481b4bef8e4a16bc3e648db82924b9246ac48b0a0e465a3fbce8900b233bc35c925f0c164334676408f811e4c9229bc0591ed633ca213c1070006110c01c805f078214dc13184270a8e3374679865f012a22ec3ee917b00ca1d3408d87f718da03cc4518ceb025a3fcc6418cf502de3fea451c5ab0956155a3fbc11b1ee204946758c830b5614742a9409588aa197c5d88bb510d6112c28286a319da430c11b8ceb190616ac0b78f6f012a052401281b31d8601ca351c46102f21694351929a8e67054c2ab44278006018c399829f0ce2109c7b547c982921474963473388c60a7c3388f6b118601e40149001086903d602380f48cdf114c952454780fa326229bc10719e107161e681c5006114b633185110fa507fe10a8622820f000c22183c103fe0ffc2038401020e32f46638cc500b211741fd870921c2182c6618cc90cbe14b429f441f88a249a20ffc003020e151c66381ff04d6107c664865f00b2110c01c83c11f66331492f86b91986182c296c8df209205bc141866f18f9107e8708cc511aa00e48e8885110e6215c3f388551e46172c2218fb3083e1fdc23441ff820e000c2a38cc7197a236c66281ff199209ac32f844d088600e402f83c11f62174c2e2852d23de2154426885710a23c8c22587e710e61a0c282806508d21d3429b811b0b02154c660452d8cbe11345d18b9f030e017c24087c900ca39cc3ee87df0e9a112c438846f0a5a1ccc2348cc10fb61604451855702921d5463e82370b2d1f26240805f02362fbc43884690b0214d46608fc90f912fbe08d8f111eca1a0c660874d17a316ac2ab41ff91aa0a8c5d08463174a3d148179147089a110c01c8bd123de39fc1ea8481194e17040ff4bd190ae21443f3887300ca11a408d87c90b0206cc0dd8cc102f20ecc95d41ff85462e945d084631e8a40bc17c81ff0e52451c226844300722f4403287dd0fbe216443884690b0213f425e83ed07d6013c305913921be330c2c48cca97a31f240a18cc091b7041c65e844d0006151c663844300720f3c31385cb23a2104c42a885710a23c8c3f3887308d21fdc9398cc88fef118c3fb88d584ae09a47ac8ca68fef19fc032853719821f263bb812b18f9151e08380030a7f01fc64943f38cea093a0a8c3230619041e0408002820312f427d4003820e32fc00183f3078a041c641810100060fcc083854702a214fa337c0610a26499229fc44100c20f046798ceb0a1a09843ae8fb7066a115c3bf8cec82a30f147a69213008633cc79c8cec8203000c1f983c5020e320c7ea81070202000c1ff83f319e23d141518463078a0f3c7a6930f053e3dac03c929b2092009c02a91bf1ea20b3c1a3830d228e1b44361872909a213fc25d809b08c601e47a6815119d50f1673b8f7c846f115c9524101820e000c1f98547088204041e28237003a010c73b80751b3e368c2318e7f0bae09746d988551e46431211bc3c50a8e110400183f3020e3df47a68da31b5e08dc29f43c580060fcc0808547020e01841e2801d0066010c020913900e601d423187f70f9219bc2868bd1208221547918ec88f933ff42d5815504ae06cc3e480f701de30dc61c8d98878b018400183f30202237c2a38441020e0f047a68237078a19bc28688d5066a04bc3ae82611f6e37d473f88531d02150c2a0848b0b023d6c6c448d588820f046f38e0f1c0a39fc225884c8cdf37c472393051c110f1690b83f2846f373c080c54700060fcc083816f0202368c11b801d0086367c73f88551e460f147b58db2846f05bc2208f4d1b5e08dc29fcdb30cbe4bdc6cf853f203e358211bc16f1e9a36bc5f78bf102e605dc2318f45228e3e646cf8e7f0bae097442a8f231fee36d414f86711ed616bc79a802703760954337880c8203000c0bc81630a8e0fcc0838061046e00740218041020230942868d771ed62f42080c3f3046e0104021803300c2000c0bc81630a8e11040838fd50fee04047228df11c8e144c46d41018b5604023fbc44107822352080cffd04ae05543e48e4d1bea144c0808d888f93018422083c10cbe4bdc6f98457254a456c4269116846f000c0bc81630a8e11041f9810707823d343e48237184a1fdc6ff88d59c16379c707845711a937fe2868163184a01840bc8ea717a311046c38d731b12236e22b910a8fef1434030817908820f043ae901f1aee361c6c4826108ae3eda11bc06108820f047048e451c8e144c32f845725ee21b46f8880b046e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f562c8929e9c8b164c7224ecf8d963b3a7d9c137027a318a5a9c4a3012602ea55fcb5316a218c455f4f4184ca32426dcc12b028636e26cec12b026e367224dc49b08fd08ce119822d0619309682088531d021fc42458c25010e2f1c0b1920101493be613d82350bde4b4c8504ec9a2d64042736ce610ca9390639d8e2d8de21dc26fbd2bb19ee162467f44b7896e15543b190969b5f0f542e0909c9b3f145c0a992749ae7110c01c8d1382864b3465cc7571ef53006219855497db1d7c36c4b4f90360afc1628389076245ca5a5c26d051a0afa59cc38d0d692c16098806495371c44386865890370b3416881f48ba70a3c5a545c5827204c463745658b823cc20a8c2cd02a1143e1488f5081ab025401c844301aa143c64c8cef0b960f54426885710b21f9c5f68269195a46041478fe11fae33cc66e842d26323e82287c0d50072143c2b285c516723eca2e2c0950a21159606a850f012a19dc01c83cf077e14442e5884b00fe328c7a1805908262d32287c0950072143c28891d1109a216403f828f23023f5c651842d08a2412403b8c97009e39b2288c07f193d143e134809500fe32420bdc2911c81035604a80390886017c1e08b0519322ecc5d7826b169e33b46008cad1df20a3c06a88f519ba114c0bd8c6d026201943ee87e110b21f4c42885110a1e0f542e985c50fb6206c4718f630b82114c65682350c4e0a9467a91870e4a195430583ef07d6014c2b28225153505ee582828f01aa23d466e8095193209ac6008cad1df22d3c67680390886017c1e0813700ca1f74337925919063d4c67540d5851e2c1404a8c9904d630046568b4f0072110c06a8fd518da04c403287dd0fc239d442892a921ca120428e826d038609347b1810919ea16a42a840d5851e2c1404a8c9904d630046568235169e2ec45da804704da3f5c0e1824d1e6207d4218867507223d9c06a81f305ba05ec8554c018072110c73f88570fce2fb609b8064969f11841478079051e2c1404a8c9904d62d3c656818302fe09b47eb81c3049a19d47b34b4f8072110c73f88570fce019408d811f1152320a5a5c26d057d2cd627a8556960b01fc7f08095192e2c14226918108c602546488e7f109a3d0c42c804f07de2c3e3058e8a960b0254651803904d645642e085d71922200611a826d051e3f5c4009316957b213c838483f8eaa0e8c1bb4821819e03e2144c07f19490256147904905124b6414790490512025435187250b5e3b241da87cd0f9e1cec94d90371dfe459496080790f97009c21682548d4733d42008ce88d0f05bc08c428985123d0c013890502de0d0e14c8f51115a1d1c1a342899f7e1a8c1e7828f2092104c1a18095030e0a9433b83bf1bee344c58283b5166a0df43438abd048a2d2c10382891042210c1d3831106362c3c9148b4e8d0f0df4101831705121a1c1d346a38686025414786a3046a3dcc68946a3851e02541a18d13179e0ed4161823104721a8c0398055004e009403c842d085609ac12a87cb06823f947b78e5917da4acc61f47cb8072110c65b8c8d1cfe04ac8e746a38d463c9a1a1c34304d63efc01c8ff722b10d0e7df828f04d630041da82c3047208c433b87cb085a20fc2d78c21076a0b0c11c823125363ccc7938073004e01541a1825498430b3c1688254907f10ac32f8039088616b47998de70e9a20fc2eb8b9b1e4e06dc08d8e728f974a6c03c85af0cbe00e47998f270da645943e5874d107e175c5cd4c03828604ac6d743439dfe39641a18f889803025401c92fb1971212e32f8fb28d4716bc79940958d46212c04a8fe1237d2ce632e916c909702543518401080e3f8467146a3812a0f3c7f084131f7e19dc1e783bf1fee2d32297c7552635025604a852f19e62ec45da90548a5f02544258fe10802339c59c8bab20a902567df865f109600e4221805f078209ac29786a319da438c60085d70d0222ec43582371f760a0c82480951842307c6d58d9f1c591a8e5d88297a5360a5c2d28179225644e402b84611ae514be32f80390886100429790e30d4622ec3ee90c500ca175c08d8cab173a2e6c82e8cae8d4710041e0886b046e3eec14190491672337c5d58d9f190114be22884010cbe0ffc01c844300be0f0460192af0ea64c6c73988bb117e21ac8b188510a0a14bc35190f91961300e32f80390b56300c5de8bc11f963d02601c4012272497c230929b220a015c59c8bab052e0c348a38c0290973efc4254db3863e477a6cfc5ab1f8d35ce8a3902f18070ebc8ab484b90961d4c1358f5b109609ac8bd9145196d212e3cb8039180635cc4258463229219746cf85d71f61367e8a2884b980635cc8c68fe10072110c4258cb71cfe215c42887e710e6019468291171c8e30dc61c85ab1f963f1c6c481251b6535ce134910b196d300e7f0803908860f0434b865f231a212c13591590bae32c46009117173a32bc5cd886f0b563f1c11b8c7a980337c46008c030b563f2c7e38d730a6e367a8c6c28f253546262eb883ea2f71d4c01c844300be0f0432f91592636175c73988bb1e46046c09690c310ee32c487388a91b3d45b61478fd69e833d04638514985324a6c15191b722921ad2764cf43004e0a649878ec920a9452682a86d30f2145165ce8b9b20a9445e2c48468a217095c7a180271f5137de2eb85cb1bed438e22b87530cbe) (ReplayFast.packedGroup 6 0x17042f4867d1f3e457a2e2c07f010a325463185c519423f4c64f869919363e942028b95173211542538aed0b8217a47cf826b0cbe10f446390c502363c8c90085508d3300d474e45c580962e545cc9126814b4aac3a69122810b171404283cf014a06fe5da81be814b0214052869910ce21ec2008437007e316c6228c590bae45ec73f90170c1a49c445c81d110a600340ca81990fe2028a43dc401086e00fc62c901724e2013c2ca85910b16317c62a8c57244e446a433c699014a0214200886718b6099c8bd4867880208e4622843718aa16448758fe918ae311c0b088a88d330294624460f8b521da4956914b0d19029603f8085080210dc01f83cf07ce318c3078413193e174480b860d24e2410c006858110aa213442987d510b21fc431e90850e2a12f428084fb01be12047d980a48c1f3d0420080d5194208e495a4085810a17166568c9100fe312a288c5c123d5126621c90e68923059486e851322ad02162e280850a22124434c8c631892326c09f83e70d2e058416c84990c1e327a3f4c66b20d91a66288807f0d311c5e62b8779188e11840bf857e8d333154622813507ce1a5c0b082d909323164307c60d151628f42e1c62305ee0b8224cc5ed0c1e28f2248c5c5010a14442e184a70eb2311401d8c49078e0b6424884190836311462484990926315a24ccc59080a183422a83e70d2e162c24c8c5f0ef63f6c34f81891192232c3f6885d239e46c224ccb6708664582248c133094e1d6462c84050d2e1264438887710de1fb440188d1112e21647d09085001a12f4054849118ae118428b859d219241b48b087631e4112462028859210a11b47d0800b0c1a2e245c2852b08aa0f0c2c590dd0a5a311c28e916118be0e8c3bd87b10d3e1c5c33088670921126695591130b2a315c24c8c5e8c1f48a417382e1064a195436282f70c49170e29585c5010a144421e807f094e1d6464f84050b85173e19c92648b872e4c5cb8c631f66170a288c5110b9e316c21d865f18aa31241e1816104ce1fa43ae8c57263622ec98488a9188d173e2e7803700fe3a7464d45118a2231246228c5b08761154133813305b2129c307869910e23c4486285c10b9a47b462c46998876444c2348c57033643243a68e4a8c1f129c16c813304ce10ec01d83ff080a0f7462c85c1218a22fc46087ef102a3d2c0ef883f002a317c97391b08a233ecc2e7843d006e09a403287e51e4643142e085cd23da14422e7c07f194102162e28c530c1e1a643078cf118a633ac2238c6d006e1a5c042826505b212042e7875988221d3e2f683dc8d3333c434c84a719e231b434b826505b21d3c20885cf99de18348b682710cd600843018ad5201e0b9a2e1c2d904ca00dc02f84550786488c3ee87e110b21fbc7d09085001e003402891970152170c2e7846d092221ec76287db0a5a130a3a7c3e70d2e0f742f685f7240633bc173860d16211a661ff84a717aa0f7a307cc9918a631b4098805f078611241348b050fba112c34c860f1fee1044677469998da314c64c844904d22c143f2883d0fba197c098805f19d6430c2868ced190605fc0b0875d05b23e3419c83748c1f31b464c82690cbe04c425383dd0b82231a2e2cccf192a0dce03f8c4e837f23e466781bf06e633c46298c9919d604e42218bb108aa0f9c34b826524461f743f08851202a33bc147926522da09c401381c70392189423785318672314c64c8ceb0272320c0ae8f911e0e286c34c8a2286e7333c0df8c9919e2314c221813704ca488c3f2883d24ca09c433583390d221d343b48373074633d2042cceb18a632642e28c6d02c20b6491187e10fc61fbc74080a9203202140438ced1906148c0bf811288df0b0415f807307164a32165c17f252d08e6147926504e219ac1608387057e1a4411c9144837f32b466792af193223e42eb803f0882197c22a83c318a6017c13481bf19d604e4298806521f21f943ee8f231cf2112a0dfcbaf1766026c295826900be175c01f84410cbe0f0c09b80650fca1f743f087e71e46112c428868521f21d3c3ac846f092a21ec3ed860f037e0b2a95dcc830e9a373a863d0c711894abe6678c99195a23e463685d70cbe314c1348131118d4a8e18f82228a8b1d742a2529f8dfa0b9a93ac5c11c652c1601a8b04a4e710f402f83c304d2173422588bb218949b640c8680a16f42dc86e504b8a26412c7ff449388c2124a934c43b0872388a932c271254548ce0959223806e481a90cc3c324324aaa858ce7510b2473c85852198cde21ba900c8772625477e21d91129fb7162c3bd8fdaa16f42dc450c80b1141473e0068fa095572be455582b7031a2cf25b3c7690b521a349018b668ab711443f287dd0fbe23443e988710ab61a7a6e8c4051ba14706007924c92bb255c0ea895c9fef17347fb51b1807604cc16c80a2a35b0b640ef5197827a0b649198064a30f1a7c842855d255544162309104a2f700fc97d4bd5804245b25e9cbd517a60c328b6c28f20bd45ae1e684310d2246c43475157900622642b6511b8ed2056488d51498ba249b27edcfdb0d3d45163b483baa21721441ec50e5886e10fc6a950e3824234d273ed0430ba239f2047c08f030a057417c80cf20f942ae3bd8589212f16ac5b64d638256050c6b15071a52648f434a505d8956458207fc08701fd3fde134865f118d)) (q (ReplayFast.packedGroup 6 0x3c8c42c886b10ee3e843509113009e0a0c9788c56812301fc048900718b5024622a8e4b18aa2c141338fd318950236047808507ce1a5c629808d19de02446758139019233c48108cad205a480c1328c53006e33ac223860d00ca1f7442c9085097a314c6758447006e01943ee8bb1176a1154138926522da2bc450d853100560f6c08540c984d6111c02f83090cbe04e4306845500ca00047d090f710be141c28688d119da320c350846102fe44d2048ccef0c1a2ebc5d88bb3176a11541f386970a5612d471985c1240602446568037019233c42f285f716ce3e7c676813704ca458467a83a30b1a1dec08080650832106c34f88cb119a217444d8fa10ada013c0b18aab00e504063bd858d0fca1f7444b90b125761eba064c0370c1a017c22a83c30cbe11241348681117622fc462885910d6112c43c87e71f42421434f86a10c7a18fc032805300a211c41c187370ac60c7c08f80a590661452048ce330b8217ec678813704d6197c22486811176231442c87e71f420004032408d98a6023c04280a519d604e40648cad011a401c678408d806e111c02f8baf1766026c22a83c30cbe09a403287e50fba3c8c41e88590896496428285090a1614346768c8308c202440bf811906721d74147868506ea01ec2ea85c7039e013c35f87d1011a0fb2064c5f51df10296736808f811e032456a80a48193023c08081f500fe313c62c8c55086e1644955887110de213c42c901524fa312c00091d12042316a047c3e7011e3b0403f83e7011e3b0408081bf199e08d401c80c9204209ac67840c9810a011c6758139088e01943f28f23051e40847eb8f3119e2197473d408f83ea01fc08081f5010a09140648257170e2e2c3398c5b051e023c8b640c9820207d404282450be6316c5c38b8b010a0a3c8b68271011f009c01082c100ee01cc237838b08c2023a046c0c9011909161b9845500fe10dc11a804718aa16448108c5b0cbe11a44388f110eba159433e41f598a606fc2e58cce820302142e281f515aa09141b98ad507ce104c03f84371896316480a803f0c1a17449388855109a16043ea88590c7a421425587150201091604281f50b8a01fc02383e708261a5c6278c590c1a109c12b824516a1109e62c860d07ce1a5c2138c5b04f6091457844279096109c00092d5117507d62e283e71002171403f869707ce02142e281f5094611546278c4b086e00fc40d8c5f0b2a11a4438884f1b5d206e0428b870b8a07d45c5860f20ba13862f591cc8947011c11a827b0b6e17bc89f90a1103610b421884330cce07e48328e7720e60704251847f0c4a13820fac1f500fe316a0fac3e703ea2004339c67304d63c1e1338c4a8ce701fc2f9cc4f22f6312a0fac3e7100209b411a8047038607d416e828f1fae19d4218842d1036093479885f30bc619cc1358b8b0db2024c0f9805724ba3ef2339c235008e09b440d8f310b8210ec32f84550d0201fc45d8b8b189e216433992f31f61200603f8ec08b8b02141f38c53037e333c2e28800848b0914901860303f117162e28443007203541ff84ab0cbe08d402f83c3026e09ac03287e50fba3c8c225852f0a0a33d42d48e5d0b82457c342410b8bee042c1a2912c96cf11845b34ef9809212bc20883e28ce7011c0e1826d046a3f5c8b481f50cea19cc16f86d90946419a73dc5c11cf539e62fd902c9cdb0214725c4111e552226444887497ab110c8724b678a2e16747a385170956127c864876b1f09021647c8084962310e48d4887103692c1621d85910eba3ce42344ad58802101466a449b894e126a463c4a70a9d126e2089284837f06fc65640a587ce46fc6674085814a021462942f1812e126a15ec3271e150216052808507ce0af464c82f1199e20068df85cb81aa17168108cf085e331b409885c519d644a41788cf10b82197c13588c68b8b00d48108e9d19e10c2632f83c30fba0c24861846119d90c2632f860d08aa0f0c3f287dd11a2216422590c30d423e842868ced0506013c641817f00f50bc60258fc0857b029404283e70d2e08d41788039176a326463685c5057a33c440085c10612172c67a430981aa0ffc22180390e4a16a432b830905ee03e41358503160a120446ed10b0fc1172e1358f62857b08d413d85ef214207dc34786fd1de60b9433382bd065239b22e2c0390d2e3be47be8cf085e302140528fd3199d02960428455014a10dc20085c511ba31246228b851712316401e860d2042316c32f85cb23a222e442a884d10a23c8c46887d510b221cc85e869f0d4218f493e91df0f320e0c397870704060c7c02882f091bb17140528401086e021422a8235171631246228b87007a3be462d88010b8245641ea825710a221cc23491df0b2a315c62f910511ba0afc14983b091531184883487b8a4605fc89045c5814a021403f840101aa15d68108ca0814b02142e2887b1152313c6228c59080a029462d843b080a012c5c38c45171615d495591130b02164462b8c5508c2145c2538d8320da0f94864873d02b2121404b909a8aeb197c3068455078621c443b886f1006234442c869f1f4242143bc800b097a055c282856318ae11842ba857f0b3a058c0bf8c552006311a052cb87171609ec2fd90390902129c80e8c550d2604d42c88439014922a62e280851fa6313a43dc5c51891219e7d2804b07ca) (ReplayFast.packedGroup 6 0x3d561e39101214d3d0676d85029e730e2c1dc48a1a006228493b4f2189524322785c3c721f642ea784c32524790ca619492429e0f190c4324e85859a0c941864e7b872e40d25bfc64510c92c260f49228960f0dac1ac8b06910f10ac216874a86970d2c1b2835d161121e64438b7f10f22d0a73bc2770bb130962d78c24910f1de444341b1888606c20fbc04b03ed002e0c3800a9cdb0f1c8b5466f878619ba5e3c43f178d393e21d90c49c7f10ec98d45478102151a29fc0810a7d06d621c81b49c6f068497f4de38b22378a6e8c0131761022628380888cfb1bbc33e400d8a4a00326e7c43724d107d621e81f49b5f070c7b246b980b21ae2239c43f08e52fe60098bf8986b130c61a4d9f88ae3f726c7c43923e105ae062816a9adf115c7ec4d5b88ae47ea69ac45521ed347e3a18434994b012407984af097d30ae2318f45054640ba612c3b320b5112e1e1844a837f177c0df4afb88c62bea5e4cf431e8a453a5cbc2770cd601ac21a80212002094a5cacec90d252e4e32f90ff21892c16216868c95f73dac338829f004e00a421a807920023d42578c48122b52b560e18ec8955700f46124a1b827e3a147b848dd8286488a462c26b2391228e1c483950371227643c8b7e910f2dfc44388798f4221e2443c799168121e63d38b8290c30ae419580108d4f218447641b18072237403240f180ea01e400e821301e206c481740938d4e0854049485f8ed2421a1b8c76906e1215e949868c90973af40a98471247e228a40dc5c123c5200614c8f728fa316e480d47af896a367a3a7c65f0e6311147f7467982e2467a2ecc06b004240422dac5b50cf21cc42ec4737888e4b2a2dec2110b7a188238bc1c325911a160d79173077a0e2415f467d8626027c163467384be09946f240d195262a3c3cf8a78819f033c06880748c7b135c27683f888f701dc1ca8074826304c46b78d34826311ec6ad81311b1d11ee09a81391a3d035e23d80d7013117ce1c3874a8837012c11a841a8bab0b3c21045cb885201da2e3c05908ba0fea238c15301e642220fbc2cd03ee11c2261c4c3010217165e484271741130e5e484c3170d07de13d82350bde07da2bac4511855159616882d30792486a122c149048911c617f82f308e2159413d82428acb0b4416685fb03f5158e2088f548a8b0a3c12645318bda1a3228ac2cf059a143e4bd850b8692262a284c68b0c0d130e33585088027004c261450985a20b3c13b825289872e8447c8b9500fe2e1a25bc4af2509129601d91ac89470b44167850e88e30b4416685fb03f911be2089094884f0b4416782712329106e16882cd219d1066206874e87b7010486d43738532118c33286b28613053c12242f18a4638da122c51d254108e605d8327018107d622384431c2d073e83f876b0d2906fe2f590728303111445d888b0d0214f42e0848107c5047e09d854482170a3c47a4105889209ac2974101803e0462064c40d011d029602590d2812716ec30f40919c92161c727408f8bea3e4a042c08500023f84046c07f18a102160008fe119b9003626482f0800323e4046800b1932023c64f84050c1a312421e808507ce1a5c0008c911e82003464d814324461f743ef885910e240b47d081b52406013c64e922702ba2a2a006cc99193e101421e8b93172a2e5c5cc84550a5612d471985c1001a32842f285f716ce3e7c64e9161194a445c438886f0fbe21649119085023612f425b400d880a183421e84550cbe49cc86288bb117e231442c886b10f21f9c7d09085083e1a7c6e8923300a60144238856307061cdc11080a48003326464f84050c1a003464d80011cf23282000c43d08aa09ac74e875d00024c6c78483ee801b326464f84050c1a017c5c98b9708aa0f0c71991290b82328432f800d117622fc42c886b22c621e47d09085083e1a7c23885631ba218f402980510706130c18f8886811b002c64c808f189202141f38c95082602346508039193e1014306843d2042324493890150ba2160442a884d10ae1f5442c87e70c7a42149118715097a13ec0a184ab1935023e042910f0016023c6508c49193210f404283e7192a060401c80911e8208e464d814300ca1f943f0883d10a247bc1ea84810b820a3c138926522da40cc34a83390056009c010807b0e9a1d041ba880d1c7d02460058575011f002c6248c99010a0f9c0468c951df217d464880371d3a392c64d408d83020352005c8f9010a023c00583ff2149002e0478085011a024403f800a801b10f471985c104d64312005cb8b170e3164306809318aa164421c92ab10e221dc437880311a221647d090850016003425e80c918b649948b6902d067200ac0808c470a1a0412080c3450202129486b4101868a449486b40c9887211541e1865f02ae4c2434f91a90a0a1c5a049cc590c1a2e1c5c583e70d2e38cc901809318b617942fb8b671f3e315c82e8c5f24ca1dec77f8b7c812731641f386971c66480c0648f070876197c71984b5170e2e2c02483c7051e070c7eb8675090a024c24f803101ea315c02b858b2432497462340c99c66170425a860d170e2e2c22a80c918b617942fb8b671f3e315c82e858b18be0e8c3bd810110be21dc44e9085255612f420c84b70ada05340b28c4682031dec44b87af0e9a09c49328dcf1f222bea064c60d08aa197c21d90c51176))) (q (q (ReplayFast.packedGroup 6 0xb7c07c81a507523ecc0a841c1864e0b9407981c1064e06741718b2b0b5245cc1c4826d84da479a595c0b51e360704193819d05c645446d74af9987a0afa564cac921c634a2564c12b026e366a55fc70d0e1e1f121f9cabf06b2292c51283f314052afe4ff8a11143e0fce10183f294e31dcc5388a9115531d5c3aa8e2294e31dcc7128e2b1d7235220e0c1c114e12a2e52c8a650a662972317c62f1b3604bc6ef4a71864e29c48b98b4b05c529c68b98389033a0c9c17182bb23cd28561e88a6a83830c9c17181c5059a0eac0e08235142a08ca0e0c3ab064e07140e08a9b142b0c2c5e141c1864e0b9478d82e3059a0ec40e08a1500ae24c41064a15864e0b8c16683b105ca02b478d819d041118be09d81211b6d082613c8a14838b067405a8327059a189c10481c50e1a1bdc76d84f909ee0b9478d83ab076a0ec43df8557015a08cc13c862f142b1074481c11708563f12317ca611262282c25c863315150fd65328a4106b22852126cac9157e18bc31d8ac6842f2a3c8dc8a0a83df1c3c1c6815083c7069478541c595f2078c1268209064e0afc0f281f103de46cc53881c5042e2714106890307ea06ac07c4903834a03e21fac24d03c62dcc1048af9057e07c4541832714e207940f791b3038a085c4e2820d06062ff4779819d016a3e3408a84e30a3a03e427a83b516ae2d7c5548b6316ea157c29a87a51ca9071638882090c4e0b340a883b107160ea41fa8ee1015a071410683c90c410fd61fa89030c452be65b981e3033a0adc61e8a710e023c6c61d863116562be41ab8a8a9877282c55c835715652dce0f18b73187a29c43808f1b187530f61c48711042a054261dcb73056e067457e8a8f06ae2cb2564cabf16f218cc5644b73841206745b991e698530e2c1d4924b08392dce126820903e22dca5ffc32703563ef2562c6c1151b03cc172424d951a078e15d819d057208240f1824c8cdb116c35a843320d619b216dc2db158a2d42220c44113992a3654685c104120c9c07c80b31e6120b65ff882d1a2a04bc68e482d824e20b25ffc13d1ac52ff6104832703ca07bc538871102a2085c25c803116e30b943638098951b170453883a90e2205440d28fb284130c9c17186c104122a340a84b4d969a2dc43178b72958b18d45bc4a8d864e189c120838d064e0b8c36292292526189c53886210c3e116c0bd4209864e484405680b324524a4c0ce8ac5041212e45384a0d951a18b45064a4d948a292c3cf8a4c94332a1c5238359143112e610884b8958b00bc2188ac505720952562ca71042a10c44fac02f04a9110631b8950833b0c9c1c3819d24224a4c1719229016602bc36086c302a245f422089f505162b142178eb1034a0432562c1c7015a02cc1068209042e29c65628e5f16e527d6908832701e60eda220c387033a484419382e30d82054436181c70c7245f40578441076e0694758842f00ae083231cc327059a0f2402d820c88830e1c193819d05c61b040a881c70516417c908923f24524a4c05a80f322e618e422044b9842e0832086c1c700ae0432220c0f30d8e110425c8ef918b2327c03f8cee888311041ff89f5101f4b6466a444181e6203c2d4858109ea11044fac2311cb911066598c9f19f23354684813b04ce1d74220480f89a213ec20982310caa185c7c94639833a484419382e30d8645f40578d4c87e74a8c36e83f28ba718b431c8b5087e73b8c38c419d864e0e1c53883b7038609b40ce8ecf05160fca0cec327070e29c41db81c31e160b7c7e089f5016a0b340ce81ed0ba508b661d8be31d72310a0cec3b704da46048b98fb9057208b4734823304f23afc7eb928f0e1a1c3c216865d15da06743e291510ee906760b191730736037c2c087c109ea16a42d183f714ea2f940ce8bff17f906765f281f500be29d40ce880f187e310461e9259185130fe53a80851d7230fa5f2cbd7010a2f927e0c3271f7b02bc07c49f59f7a0c9c1c38a71076e070c136828b1e160fcc4fa917c9f7b0c9c1c38a71076e054476786c122fa0b9478d8eb104da10cc1478eba97ff2ffc75cc26b0eba288253aca7517ae04ec5f04a75828604dc5fe4a7181e63ae24fac30b05be0b34758842f0e9214944fa820d0db207c410b909893eb10bc219820d04263aea4f9c9f313ea29c42b38a7e93eb15842af8a7493e727d44f9855d13f93ece02b829300e53ec63a0917c9f0b015c0394eb9864e0b9436083871f0a09240f48151034a3ae410b80729f273bfc3e24eb980ae3ae27c2c387064e0b9436081510e0206947c2802520ca082c0394f85834a06ac19382e50d821b0c8be82cd022610cc6cc8eba9e170c9c07c41f383e64a4a106c0b324c508261068208845f10ec1174675a17619d47854f7d897a22827b9d3091176393a2fcc7531ef5179e33582750842070c34786910bf2179c76487411f061b6429284348bbf10fc2ef4e8983d23c22104c20900612aae3a1878c904700e4744428790460a1a2efc129155507862a5877283b7076c84087650bd61a520edc68f0d2217ac2ef8bec800f078400381da9ebf1d248084e7f995e33e410f8cc09c43175c2e68e20897312e48f146d58daa1b3c2944441888239fc7b98853084a3d7a7b9c03f23113d9636186cf0c0d3ad675a82c2958b3d945628629158d3d9631b863116e13d8e18182f50475) (ReplayFast.packedGroup 6 0x78c0f381af077a1f0410682110236424c15f4211864e02d40ce807103c6079c0d783bd0f8208342d482112422046c7514211864e43c403881e7035e0ef43e181e909ea0842106c11b083a300410682511e7e0a02106d04521e21a420f3c11b038a0e2c0f1819d016a0c9c0f3820d2496084c20e855722a23cfc91e421382363a8c1064211a366196c317420d9e16079e0e2838b03c60674079811b24223e1c0f341f3828204bc6b041e782360af40888115004a10ac82c41e5990a04ac62a41c5864e01c40e241e380e20c9c1c481c5876e2b140a841c187160612056c327015a2dc2068c79914fd02ce14581c724160952038c32700e20b8c36082cd01660ec41d586c303ce02d494988f1247e48a40e084f509c61f1406881c50f2a104c02e845b264d07160f3832700e20b8c36086c501660eac16683b101a248fc91481c109ea1f143c384e3038a02d494988f103c618e420941e3804e104c22c83fc838b084431c861c81a302cc038832705c61b0416683b107564a4c0f3819d1cb2437c61e8211097210c412a40b383ce01c491481e503c6070435b84f509c603cc8b9838d01a227cc2bc8d0680e301c40f381f3039607940f181c5054a067405a80b3045a070c1064071833a01c4059c2b904d901c60f380b31e62079c07981c109c613d405981e503c60c9c878823304262d3c0f78071225627cc5e04233833a09b2116c91f125208b43708c3d1b660814496422d9242247c16f892883e707940f181c109f22a3a0f3c1e503c60714152819d064e0b3490882e51de6072c36086db0dee03e41d49147046608040f381f3152a287c1ac8a4a83e736cc5018a0f06b227fa0f3c1cb054a0adc5478a0b05d628ba0f2c1e5035602bc0ac8e91242107960f28bff0b7d07960f181c1038a067405a8327059a079405680af249642cc08b86b7071610ac21784330a4a149c27184f509f2079c116836f0762396402b84b903e6437a1b7c6c10e1e0b8c3e285b70ee908b6166841311e21c0494990f115e617ec3ba822c83cf0b34574805907c60ff20f2c32701f20c9c17287010dee1b0c360921103c607041ff819d016a0b340d783a9034a06ac1da88db04663e3408a879108be138c854825713e6034472a8d5d1b264acc71341e3838207140ce8327059a046c0f281e70e5e0dbc1fa921105ca078c32681310d821c041d4823308bd0fd6397811b033a492c85981a507e90dbe0f2811b06dd1cbe0f2811b06de079c0e28ac9035e03cc15ec11b057a20b2342c13702563652326c4f50579117e925811120ca48421b7c279057f019c059921083cf1cbc08d81c1033a0c9c22f8701252619342f782e50bea079c18386cb0e1e0dbc15f87750f8a1adc8b9924b04f21a1448180951b71240e0a18c128d0b0c2c1838be1025e2f4a15fc3270e5e117c949870105ca079c1b786cb0bea17bc08d81c107fe067405a90b31d32155c7e491510ede46dc1da8be51b3a035409b8bf4841310bc2a841e7864e1cbc22f870105ca4a4c2f181e703ca046c05a82cd04123e7c15f838902a2084c1068f830aa215543b0868484130c9c397845f0e020b9494980ad03ca046c0ce8327059a0afc1c4815101e60822397c1e5023607040ce80b5064e0b3411a8f0924220b8c27a80b30d82155c0338c291cb1117e0e0845f09f2195222fcaf903cb046c0f281af0e5e117c07982bc8e5f09e4079921088bf067415b81e5034a117c2bfc0f31059117e08d8115085601e20f2c11b03ca117c2df857f083916fe13c8ea3242115fe0f2811b038202d459a445f823602d46e983f5864e03e408d819d064e0b340568ea3185229d4481815083cb046c0ce83270dfa48f4779827b015a079485981170a4e1dd20f2c11b064e48f413c81e506de09ec0f88ef30dfa0aec0e280b5059a2b2420e913f0aa24544217873f1f3e1dbc2df83e389720ec21b7c4f503810bae1018db285bf080c951831f0dc24772165c001192d08c669b80011a5907060e2819d016a070436d86fd0dee1c0416f9211013602bc118852b2166155c0d78e9905962a3c5308a6b15062a441e882eb1dea239438c87970f3245cc1c68a9286af285c521835914dd0b2e2ab81af1592196c15d82cb06de0d6c56e42cb95fe0d5c597423185be4844079823105be484405780b303821c0437b86fd0d861b040e2819d016a0b341fa83ab0f8a3a341f1862f24960b2c5e4916487c7070438086f7016a0b34193819d038a1b0437e82df242202cc057823107ea0eac74683b107c629844078639042232cc22f827120e1117e22f85c7101d117e5458a5f1c42395a1fad17307ea0aec32d826f22e60e3461480d11a190fd61f1869500ce30a453883f5142a2862118c1c10e021bdc36286c1033a0b340d7872f0cb6194c15c82bb1cb208c41c5838d0756137c2d8857f08be1164312457f8afe10cc128472f85be484405780b31fda0b7c0e281af03821c0405a921101660f8c3978d471b8a01fc70d472f85be071465981c10e02484437b86fd0db61b04397838905260542397c1af016a06740e280ad015e1cbc614841d02a2045c2158f688e5f137c0d78b2b22e61e5c3dd8b4b14b6299c5318a5f14b22904532870b08da1cbc38c85c905924c425a5d1d725b12cae1c683ab1a1a2a445958a1515052cae533879914c50b7e19381c10d82)) (q (ReplayFast.packedGroup 6 0x6760408c5e81a303445f9808117f5063e40792d9237904c60418d42822b069403a41118a7e151c65f40f9982202045ed40d180fa01fc60440b597ae2f640418bde815b34746c280811af101c602b807480cf0c9c0ce807100ce0c0c1db80ad041603cc90881e923cd02b6193807100ce0c0c1db80d1064e01c40338303076e04c4193807100ce0c0c1db81af015a0ee43cb81a5030e06740c780b5022a2c9c5998aa3157614d407c88e311da3b1445390c10222166a08ac19d165a02b40ce8ab9064e01c40338303076e06bc0ce8b25033a01c4193806706060ee41db8187034a14e4550879701f2238c4768ec5114e43042cd819d0223119c58f84e3164502d6056835b064e01c4033830307721e5c1db81af040202d45b78ac301e60c7c193921105ca072c3808b650c6e089c92440b5864e01c40338303076e069455680ad031e03f4038832700ce0c0c1db80f3033a01c4193806706060edc0d281ab035e02d42ab85352422044415e8ead1d3e000c6d44111822204540129266831f02d45ac80ad033a02d41ad8b20815b0c9c038806706060edc0d580b514d60c9c038806706060edc0d581af038a1d340c780ad07721e5c0d28187057e29e40f18a8f0a661c6447688a70b36119c4fc8a610abe138c53941e38e9a0afc3cb81870a662a3c38c88a50b2d07160c780ad064e01c40338303076e06ac0d281af0772067405a8a910f6e29ac5478a4913f229e454986e10ac208420c7c32700e2019c1818131076d02b6193807100ce0c0c1db80ad02631bdc54640ad815a0c9c038806706060edc0d581a5042630f47c240d181e63bca056c32700e2019c18183b70e022a32033c071033a02d419382cd03de078c0e283070262079c056806704da0344313818f0dee3b6c3df84f9041a43c41ab8a1c841b189c121820d1506174c505418f81a201c4119818e8427084c5068a848427084c50386291411084e31886371501063e06881e700ce09b40568131038a0c1c0f180b5064e084c380818f2525084e09881e700ce09b406891b3042e189c0e2838b03c60c9c10982e50d8a23d43104213842607bc03884f50f8a0b7a109c0d100e2084c119c6271d51084e05a81e3038a0c1c09881e7015a019c13680d10dfa189c0f7819d059a085c106cf8b0c3e19b4310418f8c4e07bc16681ed042e3b5c2dc866d0c3d03460f3806704da04c403880b501a23bcc106818f14d61b84547420d8f7e0b7a0c7c07101a208cc77981e700ce09b409881c507160c1c0f181ef033a0b34106828b1e6a1e5c05a809b0e32239477a82130ab227cc47a84d108d60a9c53c8587031e12544f842a79892151c29f8dc084271c6447688a704260a9c2cc80790a7e34ca153c18f13de08444fe428b80e2034416f8ef2846706bc3e083bc841b04c40f3806704da2a3a068c1e700ce09b409881c5071607bc0ce80b5064e083487882c9054e034452389f7151229a45428a770ac20afc10840d1854e0b240f3806704da04c40e2838b03de067405a82eb05b62934145823301a229ea175c6df0dd629b216dc07103de0b2415382db0f8a0ef216dc0b5033a01c40f781c506f20e2c09881e700ce09b410682c903c60c9c87882db075a03cc665921103d20aac505428b95320a2c53e821115290a9e164832703ce019c1368131038a0e2c0f780710dee0b9415382de85b7289c4f68a25146a28cc5168a2b0dd615843cd9237042223f451888852182139451442c9864e083487881e700ce09b409881c507160de40f181ef00e2067405a81af077a1e5c3e18a910592289c4f68a35146228b437582db1402491c4718f0f246e159c26f8a2885930c9c8788a8306f22a443728a8f149227e454982c905b6282a164c73505921c14101831f248e238c41a8f0f105e48dc0b3833e85b707a47b1420d83ce019c136813103c601c40ce820d0b820b6c34a8a91143a19ec8f38ace85b706740f1813103ce019c13682db05520baa108c79f04210d5e548835914910bae09881e700ce09b450e42df81e60ef2106c1e700ce09b4098819d064e286438082e501e60c9c94981ed0262079c033826d038a0e2c0f78071077a08343e182a78e4a13942bc89f31a01083603883bd039602d40ce813103ce019c136835703c60afc16d82a7152a283c1068a20854f1e5c1f98a1d06b20a9c50142db944a28cc1ac8a10857f1b843738a9484ff3c3c918426d835648ea033cbff00cd083615382ea80cf019c74c826c81f30c7c706406780ce078c193923d0dfa4a0c13f87750e7a3dfa033c13103c607bc03880f9077a06ac05a8a6b077a06ac0d7832701e6484417281cb00861bdc380806703d2083451982bf1455083610682bf152a283c543863705b508361068a0514f60b6e15582de857f14cc67f82338f4a1e6c54b40f9859a07141838f3501f2079c1198ea2851729f44fd8561153103e619382cd038a0c1c79a80f884db3e1c9084233815e056a0f3c1c5071606740f3843317fe04520f3cbff03cd08b63538408842729ec5228a7f04231c6447b9230841b29ec53b86371409079e0f1819d038a0e2c9258f3f242104c60e2838b03c607bc038819d064e046c0f381af077a1f0c106924b0222045417284df003e009421584330a3a1b1438084f50d6a0fe4312865300d204c416d8b4c841b0c9c05a819d00e2) (ReplayFast.packedGroup 6 0x10a45878a0f054a0b442148431236e0a241e683c707922724781862108820bdc1818705138a287456f8a1114324a447558a1f8b4a0eea50ec431079a10a47ca873b1dd9283e1448431085e0f1c2148a0f05f60c1c386870f236e30744ea89cd0ef61e7c3d08c15137a26747a481a9077528664e889cd0f4e267250bc02908520adc03b4a11942226f2507c431141e28561388690942327443d289cc941f0a941688431005e0f2c1388253213a1d044554a0d93aa1e844e64a0b8b262662351c9d50f3a27420c5cbc7213e062c80145c5841e1892144c5c50d460a2467a48cf8dfa07ea144c28918bd1716011806b04de171400188ce940f008c86d83bc940b1c0c1734a0392e20d544c148cf919e0f1c70f48cf919e171415286a3078e020c0018dca940300540ec471b863e1c6a351c6a3199627ee01484291fbd27ce21789f2919f332c01190d48d47061c1e38023079228044fd8d591c3e3d3475380691c92362c4678db50d4627e24fdc3c719b627ec0ce8ea718ed27ee5008c5f0136280c0118f4d00d2051c4fd4a03878e0f243518cda9403020467a49ff8ab2134238cc0c71dd51b86370871893f731dc6478cff13f3049c21f803d0b6527de2218de680f7366403d46e7827a488a259c4a708160f72250c517078e12cc25086e68d9b0a4436649f38ec63c62169c5ef18b1025e169809723f90fc61f8861c93e3113c88b49ef9b2216246c649ed99fa3d0c66048a5914a04dc09d81331a3924b63828ed70d5d11fe00e801f099211fc21583f892531efc1d84921898630c227dc70d09f5247e57e8b010f3e2bd2481cb3f166e1e7c5a148f78c0621940fd48ed86323b4c1d3459b851e166a474c445250a3a5c24085c125be150a46dc66b0d19035662580d51969233e6ed81471ab10e5622a8e4286630cc41ca47b38e761bc43d9876e914f153480548a5a58a345c0a08d30910f1d043ba471b8e3608aa442c645240521f6370871e892f0c7436f86370e3d039623680e510fa125a2a2c2b90a8920d6837856c905f1534304422f88a208ba1bec2ad06fa0e9a40dc32b05760ee2407c32b05760eda400c389056e0eda3e1c2e905da0e9c77792488f73016c1fe46f58dea0ec23c3c3210e6b3bac38f407ba15a01ea071d17f1dd2038a397c323077103ae07580668e2f1c4410a830c8e0b1abc10a86b48dd717ec34746e7a20638f235dc5bd0c420f3401845dd83d63aea2edc5db0d761772372d11104a91b5e8c0905300051b4e286812f04ce4b7c2a046cd9ea23e4446746a78d4e320a1cac20b07291b067198eb31f4a23a2358c51b23061552353c6a700fe31e2353c6a70286321216fc0f3095e0b7a353cb91171e1a7463080811f9631f234ec09b25851a1e5b48b6b0f4e2cda33fc85f09c244da336c21f229119362e888b88c73173433f43f78e261c441fb462f87ce18349018b788c3710c401785d3870e0e2412a45c584ee008c03545bf8ebe1d947c145bb84ee1a4a2dbc1c705364942128c2770cd6118c14f925104a2009c017807b20023ca2172c6fd05c916ce043850d0916410442688531cea1fc4740919a840f081c34e85b28b6b1b7c8ec40af815e48422cdcf6f02de0094039447389160f0429e888b111e1f4c428865d204e11ca2ccc4450ea64b7c2fc45978902495a2bacec90d21157e1a0828d04aa10cc08c45478f721e3a2a2c32b041608ea29fc111189914e62908785110e15ea292c48108bd137e26491d689732ba45fb44a38dca16d224ac66b0842070c2fd804b22ed11ae23d818480bb017430d83fa88bf10e46d68468884f09dc928441f8b82411220dc6b10d6a16ec3104409808e1c5a1fac7b322e10fce3e083e38a92402a1d8c32f0e550e561ca92d681cf031c07343ab8dee48aa1bcc6df0e3d039606380e486df031c236809f098a3b64072435795563bdc34843018eba38fa175c48110350b6e335827722ba1a42168c227024a2e9a15ec68d04f61812113c5c5044e23e45d04227857a089c6e842bd974223e45d082bd0025089e0928ba1181e02545ee4125844e0bfc17e82f306022f0c5d082d1059e049412b85448467182c20f412597420b6c20d82331762004c261843b05a20b3c1758b8f024a1f7414782551fc24a6c32e8bab0cde2ef2092c4c30876004c16682d300ca04b409291d5176d0bae0b78fe305d504965c7812517190b7e2088f9a8517168c90e4233806e2e6a113c62717421b5c36986c905fe0bf417982df044e0a646e88f43223a412400e862106e61ac43c883b510020b0412081eb07c22bb43ba84ed09ce1f3a113cba1044e004c31386cd186e000411942279742109c5d0828b0c4e089c16f82db07fe30d45d88bb706ae0dbc5e78bab0cbe112402f83c31a6a44bc027858322722ef21b7c44d0ae90d5e282850d171e0bae16782d30d0d0a2e31382271762189c366828b16a22eac3068bce85bf2e846e88245059a0b4c8ea82db17622e3c5c684c3024a128c5e78ff71f7e2e6a16dcfeb170d0b260d48074857f11842d081791eb90af604a8b86851710145d5426d8b82393a113c6cd044d08ce60f82278816171a10bc66f0fb901f65ee807d17f1084e5d08bb101022e1a108c5f71ea90836359878e81a33304626813f18cd02d606880b483df1d2c7c141e7878e1a4430341e3871a1e420e2c46100e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc4e187a1137d15de3d587a313b10e5e1cb80110f6624c411a854b06da0a2426bc9d50f4626f21cbc9d1051200441e3875519ad0e263cf89a286db03744ce43538e02181a164c28901ba2862163c0110ee50a5627b802d004613a410cc0bb075503761c4820d01b903ae3538d2281c727344ea879913a1037614480eb01c6037411a8219137a27542a6879b13a108d60088289078e0e5a10cc38901d60684217842901c603742bd81ab078e054c1d589bd1276245c4d8897b13aa027c2b08d7e81c70e2407581ab0342061c163862700220a24508877302a61534779893b122e27344d8897b018a0c5404f80e281bb10a41c480eb03420044144842f078e1ecc06e932113a215dc55484d70a9d03761c49221054a0b4400887b3065e0e3407581ab03420b1c144842f078e037426b854f05910376387842f005e00a4214802d0aee037414a830d1cb20862075c353071200441448023005a26f407580b9018217ac27886fb0ede1cec1b640eb86a6026c1c48187058e189c011802d064603ac83e81b3122e072c1c583b9054a08d44a88225103e1f5c070436d93aa1e7c4e64353885e0db400887730aa21bec3b787411de624c44bd835313150db61448a11075624c44e8836d12f517ae1448023005a02e406081af09e228421c4c431005e1884127862112c20ef416383c705720e244a883bb064617ac4bd81d11951188650b83bc8be700bc01186f9119d17ae11a92988bb700bc7d44573886210a41c48b388ae3052c0a683bb245a0e1c96844eb8ae63b52220c431005e094a199c023005a02e427580c0858f0ccc50b8333002210c41e683c7005e008c1e4806b12c23ea4127861d057227241638e2904d6351a199c3c7079a0f2419986211392172c43082c719a90e5e3b982c995522742163c62d0e46271437983b0857b271433d89d0845711044e240118022287a106c02908520b22008c677078e28bc21880110d1a17ac106822b0e1a0af47c1832f086210bc91085f30771083621880110d1a17ac2f7822b057a0f2c1638397041a22ac18383b8841b0a2450883bd05c606bc1064397878e2e9a163c22b057a0bec179832d06463e0c106c289142210bc011802d077a3c340d48113017201a44f980e9905a24c2008c0e904360af41e38023002215c43398960802308ac15e8431005e0044197871480230af4115833301d2086c345913f041a19dc21883cd08520f2432a83970c4a44641c480110e5e0bcc187832d1f2a25ec4e283c70796075437685db1162227c3ec88e5058e026c32789b10df612ea327c09f0e3e24621cbc0e904361a2c89f822b057a10c41e683c7004610a4016838d0e761cbc1dc839705e60cb47ca900b017e27144bd8917136207545104571805e008c93742e994320a22115c5711339089611582e90449074e4ae81d103a625da324ca2513ae1eac4e0457185120af41e383a119750e5e01780230bde07ea074c2bd0512287c51486b301d21c3432786f1078e25443288649072e3e0c39d89d5135227243d183e9137a13744da439787423012074c6b3145203a450f820d05120f341e48a33141a398c1cb865322e215644e6831b0f5626f47358571127626d4065888109ce26c2506c6b3141a0a22519c6b3051228345148a1f0cee0f1c1e5870f0e7628bc455437986420de2359c6b3133928a63598a1f051225445148a18946327643ce89d68c9f0f1c1e483a11bf103a64a88a1f08620f34017842918420954074870d0c9e28a482887411c5903a6359899d143e0a240748a0c8c8f1e844ea40e9886200bc12a8ebf041a0a241e683cb1f223b5476391a70ab2191c78486fb12f627344d887ab137a45fc735857111c624ec4da8ec501d128a6218864f0d191ace15e8431005e254419587148c8f10c421486b30c8e1a3207cc0f9180d289e3d28998944b1e9c3d489be943f08341e38cd4925b10c40178715802218cc1dc45cb8052172a319c38704a90cce17b8e9a841b189c10682bd079a0f244e48f030c420bdc1818a2708821c541dc899c841b0ccc3198a310419179e0f5823c841b189c49683330c661c8c30582bd0cee0f1c4e289cd133a0cac1068a2f0bcd08361448431078e10a434889d103d61e64948823d13aa0c0c105820c925b10c421491b7143d179e34585e71cd91c8e49689cc8c67189c513832f13390cce313828914661c3476d8a25144e0ccc3918a290c5a27144a8868b0c6627444d487a909e626f2316c62d12a128ce38a8a318c52273238ac71513990cce1998a268e2b0e6c313867705120f1c1e587150f4228644e289d50d161c3c39d8e6d23fa28be2618c0e945b1c3c39d8f8294570f1c1e4841281cb0c4c0724a21813e35c2072c09f01c919ce03586731a7e096469c4a0f847e090c17d91fc9287104c4a142bd854a0b4450782bd04e239b450f85e78852179a50fc3c9079a18741e38c0d1832307430689c8943b27344e4892d8c62254215eca0f051210c41e38429079246dc5158a21182e28b484e892d143a0af45088a190d86078c1c68a1e945b283c21483cd07920bdc3108e8a857b10c41e683c71f061cec15e8690945710a421891b7079a0f1c1e48edb144a289c17b83330e4618847c18a290d5e1cec15e4a29879a0f1c1e592990c0a41fa513c4311df61cac379868c944b0bcc364872a9443) (ReplayFast.packedGroup 6 0x100465f41fb8072420a090c1e713f600bc01181fb194e10c434689fb198e27ec218868d03ce04840118c230b96151a090c02f004607ec218868d024117e60f389fb1456093466242bd8cf232fa090c2bd024237a22e5c95103aa25ea2a3c9fb138e25dc3ae82d919823a6463345458862008c0148429005a0f2438286bb0d5d0b1e4a882b31339079e2e589d103ce0b1c4bd835506d709244c543259e0619ea163c1e713a207a61b5896083cf07a42e5820b13f60c9416381e686a70f341e3835283cf10c41e682bd03da1c040f341e9886207a434686910a8a0c9487845458b9610c40f4869113a21514124854683d3181c2a281e913a2172c4fd8023064a151c124806b0bf225641b089568a8f151c50146078b96082c4fd81e9047515160f485450b9517e64628d3d159d07a621881e903d61a444fd80030c0d07a64e880b30d5a1acc218868d0b96082c4fd86a303d217e2359c70d0e1e1f1a351c02f004607f419286a28d5b10c434685cb041627ec1e3832b0006306c351cc35078e00a4214807500063c9c700920f1c391a164e6867b939218a44e24679937a119c4d44673879a0f242e242ad92d20ab44ce4315862a20a438e465787960f2406d84d08ca31ba436e897c8c9f193c0cb81991331193e486819b122519260018cba843302cc10c89da8c8f0f2496c462d831e26a215dc2bb2011181e1e38cd6857b0af44b0436b86d625ea2fcc99d06c225ea2edc3b52075168634b917885df0c74177820312ca25ac0cc87348aef0a941688029085201dc03a8293253a4a3c0ac8f2f02b9151e1b0834f12dd031e0cb80c70ff514de4e880b30e4a0d7a296c3c70792063c4a144eb840a08a21afc3c70792063c20989a8861300ec1af42fd82820c220fbc1f705f907be1c681ee821b0a6c08644d7888a17e224ac365160d0fd61cd889c86f318d41bc43e9864221f21e8c1a125150eee13a849483c31f040f043a98de224a202ec45b00b90e5e1138c0481671d340594389804241321b6c0350a6d0d9e2838d8e82d701fc0b5435f84ca465a199c03f1cf90ca621f918a8613111446a42fd8096449a174ca9b0cad0b262238a1a823f111408f4085830e0212148c4570a59091618492e282af0f0c0ab4191848a3f1a059c21913aa069c059838d077606440d3832312f60dac50b896083a7398c4e44191834e02cc1de41758322318a090c1d3129624fc0eb893c81c7080c1028966816704844ce80e3043210bc05984e9035a15540d6802d004606bc05d8069085e06a4089882d075624cc4918f9106aa2492059c0e3043202cc17e838d070e07bc4c886f706aa2602059c0b301c60cbc1dc40b3852208644ea83a901c60cbc0118029005a0b242a3879302ea02cc7674175885e10a40ba86ac859310c42ed82b713ea0a46144821913aa00bc0168f911daa0e4c148867920be1d5c3aa8cfa81c70a2417482c9142200b421781ad0226038c4988f9106b6262a164c1a914210b1e0f4823a852b0e1c397421985121de410c80e283df10c42178307070e07ba10cc7790512069c163829509d20b3410c429585120b1c27489b100220f244bd84dd09e613dc4da89a9122e03f41898edd052a2722163c9d10f3626f214ac3e906dd08663868431085e008c01684f70dee3e0c3a58387208e08620d3c99d024327441448121034e13a414a8011046b03f411a429585120f341e586f30d463b1c1a7898a846b13cc4d441a785120e6c50c411780223bf407ec9c507a226c2075c9b1014225ea008c289034e0044351836c81bb135c4ce401181d61bc406e82350236004421783c7004600b43b78741022e01a407e869d024e348a07ecd5f0256346206ec0dd01d608d408d8023005a0a5206ec01101ba1dcc07586f7046a046c2178023005a0eac19480bb09ee154206ec289034e1a8c0d380dd0512268c4d0879b01fa266214ad2410181069e06e8295034e268407582350236004414483c7058e2aa214ac0eb046a046c008842f078e008c378873b145a1db416682fd07ea2b6c2ce8be70aa213c416441a7852a069a164c97b013a245a163c42f0aa613a42aa429586ce08d20d3c235034e0d7c4bf41a7851203f4090c9d10f5226f207ec0eb046a046c14a40eb86da08d407e812106da069c16480eb058e0b3437e8a2c81d708d408d8023005a03ac19941a786da0a24323823501fa04861a6898c81fb08d408d80dd00220a24011802d0242069c1b680fd0e820e5c6a080c1058e0d7c4be41a78aee3e3a090c0dd05120f341e58ec70242069c324899f144e26820d3c2350236004421786fb0aa21dca090c23502363e44217802d022e13ac08940fd94621e9c3d089da81d700441cb823501ba0a243b982cd0dfa28b4016811b085e045c01183891346260c3cf89990a9202ec4cc811b1d460f1c07586851a56048469140eb878e069c49b80fd01d50e2616686fd145a1e841a689908667030425582350236008c01680c10df6037400882890eda0ccc39d857707122662163c289078e0f2c3d587a1058e1bec25d854913790b1e163823502360a2421783c70aa2181c1d1835f069a35a44c0896f0b423b52303c11b085e00b43038e6b02263e441a6896f01422612303c9b3014226021cbc6fd1e3d08d606e8289072e28641cb836d046a24c4144854b0bd726f43d589cc8aef)) (q (ReplayFast.packedGroup 6 0x19c071841d124e24ac0cd82a681c715fc49840b9932e15744d140ad81c62552033c431005e174c4fd80af00ce1f0410683bc80cf27ec01180ad00d202bc1e38067076e0ef407482f30b7e14fc08882a7000604c2033c067136200a4214811501d602bc05680f9004600b405c81b320fa05bc7d88421095605cc1668429005201dc05786090d96366207cc023005a3e8a075c3c7079602bc37d84bb015e1bec4fd8023015a01a421883cd0852084c07580110772000c17d8f9481d7084c21783cd078e0f2c3b0885f0db2000c07c40e985f60c1c1db40cf8256320a05dc6f1145902b6057842f004600b405d80eb054a03a40088227015a152c0f0820b140e033c0ae904722e602fc1f9874125a205fc2d840ad815a26f2074c0ad01d202ba075c0ad017602bc1de80e98f8226f2067c431085e0f342148307070e0e2c7ca92d0815b033c0568440819f02bc058c02908521d044068074815b02bc03380ad136202c406740ad8176188450b80af017603a40b580ad079a0f2c30d83b705f60bcc2df82810be61b643a0876102c2026c09040ad815e019c05640e9817602bc03380eb01363a6487980e91d4a3ec409080ac82d710c4017832b101e200431940ad815a2752090c917131606640708c9919361fd42c7858304fd03ae05780cf01d3019c4d840ad8f6e02b2067c6fb013d02ee0d08174815b26c44ea873b114d027e1e383cb0a9a12ea033c0af024203a404f82cd0dfa3bcc5168067250602b475381a1085e10a42bd89bd13aa245c49d831d0ac20e1462b816b19d902b604f80af247e008c90b8029013e02bc0339283064603a421489bd122e066403a847b17320a9c1e887bf0aed019e057809f1de612040118429005a02ec0678066813f008c240802d013e0304074820900d204840578029126203ac4de81950a6a06a46c280ad1ada2fa45f589ef075e22a204fc121015e07bc0d781a912f6027c48b81ab065a20840ba41af83de03a4014842912f626f40d789170332027c63181a100e907be05781210902008c016809b017e06a40d7c6b702e906a61e683c70f2e1efc4bd89cd0dde0c540e581d103aa07bc4e24175885200a403a40e9890202bc2178023005a1f0407481ad0a9607841058a0702ba365c2b840e9890202bc011802d01d23bcc10180bb060a019a074c02300d2120401680c1035e008c01680c1085e05d40d481130b5603a20bac023005a0304498891701d605d20d7c0af0f8206bc77041d192f607444b0420b815e1f040d6854b03c2281c0b042078cfa20ac11242039de61f04011802d208e3a1c0d780ba83df1be428441a7879a0f2c50e822b0e22069437c8ecc834b0f341e485450c39048609089510f2e10c401782bb065624b2090c121034a2542071c0e30ac224d20d2c2890902069c214802900ea44e40d2865722e9069e0d3832b005210a423d83b683cf26e44df89750dbe0c520d3c0290852069a090c029085204844a881a7857201da090c0af05121efc3db812107660eb429683c9079a151430e8289078e10a40d3868503ce07bc4ea89cd1392271437088e31166081c4b4820b205e000c60c41ef85fe090a0f3c0af0cee079c49085be83cf0c2c6058c33047a020474f8be2834f02bc1e683c707961be42ff86050ebe17542df830b141d0486014842908f60edc195852c81c715642ae8657128d02ce0418c94815f04840d380e313f602bc3e7872514560af2057c121034e0f1c1e480af0f8e1c94279862c815f038c4fd8121034e16bc29f80b321e6026c01185a9015e3e440f381e9a09a331a0f3c1a70f2e33043ae89a11236263c0cb837b11d902ce09081a70b4616a42d780e313f60f1c2e58cbb1926330466190eb18cd02be09081a701c602cc0f389fb00460c9c0f485af0a7e01a403580af21e23cf20f4c1a7085e0f1c1e487cf0e4a13e4278818f0cf2269c7bb89ab134a14cc70441d383e20d4a090c0b30646038c4fd83cd079604840e989d10b9626a451587250b5e1f140f4870121e23b1c4b08359131507a60f380b3024227ec19181d301c6172c4d48a2b07921c942d787c5079a00a421486551cc601da0e9cf1304310486059832301c60b340f389fb079a0f241db830303de15cc38086f70c4a19542fc40e383ce25444e882af055625844b482491316038c1ad893081c7079c16389fb01660c8c01484291c6e01d2059c0b313a225ec1aa80e3055607a44c5824912d1038e0f389508167079c4a88537139a172c090835f0c4e14dc1e683c9063e02cc14489d10ca2491c47188eb1e1e20741768229040608141b080e30f76074c17740e3840a181c090835f0a6e079c174864501c625e40e8895f04920d544c44361879a0f243e389c90c8a398c4b142ed8b9627441c684eb06c20d7c313831f0a6e04842e580b313a2194492388eb103a08a4275838d11c63c3c14481e70f7613d4174c2ed04020f244d685a105d10d8627a897306c2264a275c35f0c4e14dc09085cb01662744328924711d6207418f890f0c8a13ac48a438d86be14dc09085cb0166274432882890f9e1f14387838d122e189c92388eb103a0c7c4fd83c7072e10a419682290402033c18640b38c4e1e5c059897f13561b8c32289cb040a3b92303c9d103ce254429b865106be273405987970c4e1c6a2e5c9fb078e0f247654547997a) (ReplayFast.packedGroup 6 0x89c35d82a5058e03e42f38684813f189c1e683c90d921be419281a680d701f4313802f002201ac2798647135101f6017828900ce02bc1e683c7133a027c4e687a113aa01f437c8a2d05a20b1c07c81eb0a1101f6033899d015e01ac0178289013e27343d089d51cd624ec39d807d12f60c4400880ad136203f44d484db136a032c44085591daa142a056c02f00d60f8c057409f805e004403584e9046a02bc03584f7122e00bc27489b10de21c3403e897b0022019c1e683c707963bf41638951044e081c36c81cb03a21a2c7b2407d805e0044144806b00ce02bc1e482cd0dfa28b44ce89d50f42273427484f709ba13cc48b89b5135203f408b8edd12a2272410282c7018d00be057806b0f7a00bc05a86fd0176027c06e80b106361e5c05b837f00fa0e9c05680b88177182c1e683c70c4e1c8c34281ed0c0901f642288e701ba01f4058409f816a03740578067013d02de03580af0f6a275205ac06b015e1ed44ea80dd016e03e405a8120816f02dc05d897a817302e44c540bb81ba0dfc058831b015e1e5c4c580b9246a0e9a05cc193031a24c48d2893a816f037405ac34912f502c603580af0f7a2732017c06b015e1ef44e680dd00d602bc3da8797079a0f2418d89c913aa06941bf8627016225ec87488e311d623bc787881d109202d401782cf05fe262c3128739248900be057806b12f61ed40d286270e22037421883cd079610a436c86f906ba25841a4898b0242092435a8673005d02d606e80af0e82142a058c0af00d61ed40d2862701ba27541bf871106361e5c03383cd07960f2416686fd0db21cb43a0898b0e42238c4778f0f109218ac05686971cc20ab2056c3a7069a065c4989283122d00be01780230e22037403580af0f6a1e5c0338431079a0f1c21483c90d6a0b0c0748625072e063410085bf1846095403491a5126a24e40ea8222813f0b1c74480f880fb0c6c3cb872080d7037403583a105a202ea035c06b015e0f341e582890ece1d8428a86d900ce3ccc144406b80ce02bc011807d00d201ac06082cd0dfa4a0c04f8e89145a193c05a82890162038c44380b7015a24744d9895506320acc1d388ed108a026c47383ab1c1a2762056c0b101820b3405786fd145a008c03e806b00d202d414480e3110e02dc0e9928300ce193c74480ad122625244c389b9056602e43e185b4815b02bc011807d00d601a406086fd016a0a2405880e30eea1cb41668a2d110e02dc0e9928300ce193c744809f01d60c6407380ad130a26bc4a28497017103ae485890905660c5c1d388431e1e48bc91889070ab2157432b891081cf02bc011807d00d601a406086fd016a0a2405880e30eea1cb41668a2d110e02dc94180670c9e3a2418c80ad1c1a039c15980b911da03ac4c640e7816a0a2405780c1004601f40358e8912a61c9429640b986320f2c1e482b3074e23b4422884301361fe478782e50756039c91882f913fe26da058c0b5015e030416686fd145a008c03e80692506019c327806b1d12027c4cc80b1121a26544a089a313060c7405c88fd11ce1fe470680e1133e03ae04d83aa8183019c060899c81731ce41c08779245e1c1c05c8936816302bc011807d016201a2060c9bd015e03043cb87a30f56275472089cc8183066c057828901c6030439d877501d6142c011807d00d601a421883391f22092409090f3028e3dfc1378d6705b236ea074c3a706fa0dfc4b640c18512038c07480c081c7145407140e9815e1d0428740c18512019c7c4407d80ce267403e80c1054a0b4405d828900ce038c0578f890e82262c03e80c1054a0b4405d828900ce038c0578f890e8226f40cd80b70f9a0d341a48115126103060ba80af00fa1cec014839901823d0c3ca40c1815e01f415282d1145a1bf405d828901c61cec30480c101d205fc0ae40e9804600b40cf81711a4d0306011802d018224c4452817110590376033899c8177019c05780dd017603a2071c067015e3ccc2df407d80ce267403e898b015e02c4071412180ce0dac156407d80ce02d41448f33015e0d24075807d0a2a16fa075c0af0dfa25ea03ec349015e03ac05a828900ce1dd439d87cd00fa0b1c584897a80fb02d41448067015e038c3ba873b0f9a0d241bd807d030e04564bd92830756245c04d88ec81d7019c05a82891e6602bc21883c7005e03e41cb85bf022a1bf4075411592c20d744bd40b786fe0dec4c8409f816e027a056c37f11c623bc78788490e0e0e9c15980ac81d7221c12940b580ce02d4074c5eb133902d63cb8067015e1bc43fe80dc80fb03a403e8067015e02d451680dc816b0f1c1cb801317f230b41d28a0a80fb03a405783cd079601f416780b480fb01f407540f98562258203ec3c7072e004c03e40eb80ce0a24799842f01c64b4407489bd02ba03ec05783cd079628b436c872d133a262c4ea837b067e20dc47d87070ab2157432b89b4816b1d0405a86d88173156432b80b881d3038c03380af0db61be437886fd054e03ac07487970eca058404d80f9033626e44ba81e70396075c140895a81f3266c4b883150396075c140895881d7019c4cf819b137d03a60338289054e03a41d1899881d3019c3d5899c81c7019c07181bb0c9e0a9a071c42f005a038c089816f01c600b4057842f20d24a841e68023079602d436c86fb0dfa0304452893081c7))) (q (q (ReplayFast.packedGroup 6 0x442213c6c50d9e1dc2211ce9f0221107e0bc911e883b03746e644098b4a408a1fbc3a101ad0fce38787450db211e423b84fe87c73b6c1d8834a812302441f183f31c8a375a1e3cb69078e2daa02ec03d0072311202dc45b00ba0fdc02d409181d602446ed43f38b1a16146ea43e38b2a378c2c48ddc879b385c2c28e18822705bc08943cb833a33d21e4cb6d16d61e7459b405b80b643d418643c78f322db206bcb1b16160d545a0403181ae00c21dbca5714aa1e6452941bb83663ce40dd40af873202ba1d6c0391c0d0bfe17f8c58874f070c13a81fc872f0e5c6a981411a350e5e0a1813d1b090c6660183191aa50c166a983051aa90aee21e82ba871b2db45b487a1166d0d2e1a58825092a2c341a88b1c86970e6c1a5882481d73f54075438b84ee44221c4c59125610e166338c9321ba31f2128c05904a104ee09d814118c509462e384db07f9052e65d8407198903f612880fc80df01040a5806e8637164498f410d8872043207ed2dd063603f466e40d981b20caa1c1ce8324450e0628d851921ae12ca18dd2dd06350bfe0408cc484630bfc293823086ff12f42b4437d828232e218dc37d063603f41b9c08119790c6e3328677098603f41b98ce306360dee03f80dc86e70dcc313837a86fb03f4628432b88d601d20efc0370362077c2408f60854f0b6409e832a81fb46d415383e701fa0dcc1bdc5bd22d90dae132835286c3118c7a282a3205e08a48188c248653122c01e832886bf141c0a0845e86b72ed45d28081171507761d081dc86030c0462c43538ba207ee22181fa8667087c12c82d906650d260408c4e81fb0d2414c82a505a203f4090434da4463a0c0864349a36a0a9e128811182220a9c29f808318a50d16633808118890d0e14f88ad1ed63e447bc432b940202a2193c08301b90c9613b8219028e01b218fc14107421d5c7bd889503b90c7622392528637118c8db9054863304bc692431785ce1c0c3b58554822f053c036406984ee01a40108116862b16ac866847101e612ac3b48f40862305bc063430b828647fa11dc487091e20ea107c20f0475040619c8100860f008403443058b0a3562180c21f1895089e3f68813044d0bfe86c81a685e70bcc67742fb8406167c6e042f3997e087c65642efa3c61a3437d81d10ee10266018847d013100460a980f3009612d45a985ab23963f240088af285db050c63742c79fca0b1c8548477090a40b2174c6a7025a0792172c12d0d4d0b3e3b08f76859b46040418c4c8597418c2739038858f149c7f242bd8a1a1e2215dc43708723512105c66904150ae62089062850b0a143be86a48567435c1ee42b188c63d0c482802700ae05bc0bb86cc855f16bc89942ad810e049c054425584e20952144c01d07c909fe08d812f0282311c79d8c4484df46346804255a4ca45b4147802700ee01cc940816f2115029e16c813d014d094e14c80fd20a909263fb88ac848703dc077807a847b03cc2558f9a846b050c65c4233a0361d62118d01b07b908ae2688fe6845316bc2318f450546451c8f242278076050412c82d91402096416c8ff4844b070c08b422384ee19ac1c48b94843309dc33583890ae908363ae8ff30e61082e29081a681a71b1c25480d2840b16a410242098c1e13848b0420787fe4432102c769157e183a101c39f0746332a100c51708c2069a0f7c76b1e4107ae19182e0802b0054252411f8eba011494283e1090217047ce811e83cf099c18041e38eba3d5a0f0c66b04ee1a3a0eec25905b21d5c1bb419984d20662008c0110d61036600880d883af00445cb41d5802210220dfc011037d074e00886a883a300448c141af8022440a0d4c0111e51069e00884348063004401841a584ba197c202860d0332173410f88b50c7d03ae6f18de081bb03ac57d80dc81d703ac1534199887639ba0cbc27d21b601b4010814f0cd647d20cac75d04ce3d6a0c9c50708bd060610d800682eb4b6c8e387611bfe154200cc019084649b40ee4171891614f20b5c2610eba23a20aecf5f04a503ae47c8afb01d5043628385830a8103ae0ae8e9504e6011408680eb1926328c64b8c9102d6326c24d8c9f047e188c306821f158d05ae1e18e9504e63244756811b04ae011421d931d0eba22ec45f88c126121fbc40a8f4b18f243bc631803b05b20ddc1598a011fe905861ff818082bb03ac33b8003192903ae0758045209a3282075c0eb04ee19ac1c4904d192e3254036842704a60104200811b053a318c0ae8c9b029e40aa0aec011086e4104245885310a23a0443981b520f6118464e4131807e19b2090c29908c601e47a18027238619c412a80551cb205ec1a182c30e8e05fc5e481e2822f19ac2ba41158022124a07ec7111ff503e625391e281d7000c6e340e982863e9a073c75d08761a0c20a88bc81c7140c05b850081bb0b2c65140cb8d5639ea063c1452495030679a8bee817719ac12a40b98866107a05bc6ff08e902d63ae86d2816304a42d940ab868a42ea053c0ab000a029a057c0111cca347c3c840ad806a1a74032409f9a16087c65b407d87060a1a035c05920921174141823307f9019e1278ebb20ed00be38984fa805b0be461340298462355c0058d4a804713d405f401180ce2674057807d00d6273404f8627005e00441448067004600a401683c90f42275451682f305fe) (ReplayFast.packedGroup 6 0x1e5c07e83a1054a0ef40d68b4284df025c07e8ca2831b152c34840d7817a025c062c2a5022102f604b879701fa031405e8111031a035c07e8cc881af1dec1de820316861e4c77f8aab1dee0d5c17a868d21e2035a0c6c0fd1b8609dc3cb8357031902f647c80bc8483117482488df06560a4c8ed82f901b6184416291d70c960902067cb43056e412462840bd812e02f406781f380023f84628418d8b121dec16d8b6c81af0e8c06b40cf81fa3172062c0bd0b12025c3cb80fd0b62033c06281f3031a33220fac3bd04062cda0f9c5890f2e03f46e181110ef62db40d6c27706ad03162c48797018a06342c489bb089e317413e90db00da010408d8cfd06ba31d2062c5890f2e0374062877b06962db2067c5890f2e033c6df8e030ef6080c1b240cf8b121e5c0678cd9031b1dec5b683650f260e640c68aa4819f1e5c6e48d2b0ef609f41ab8b6c818b23e469b40bd812e018c05e80cf022210f407e809d00fe000400980dd0972016422e80c513e20ffc2038c9f23ae171c46f904908f6036c26487171cb206fc85a40c588ba01643bd844f0b120312067c09700fe3252062c86f06fe356c43482830c1623d48d783fc817b162404b879701fa16c405e877b16da0d9477f8ef7164a0d3c5b540bd812e03f404ec07f1945025e04b8ced012e02741e280bc813b031404b809d0882315a062c09719da03141e280970179031604b8ced012e03f4062832518ad03160408cd3018a06b406782551c2506b612a8da4819f1d5c2c792cf0e6e09947408cb110ea12642038cc3257209ba062c2551c2902f662b809d8102025c12a8cc2812f1e5c07e81ad013a07d407e8797090e1dec0d68097017a027406283a10886369c0958225019e37ac5498b4302a607cc6be409d817a121c0d682a5012e1dec3cb80fd02920f1445787c907262a4c1d08b43052a0e1c1dc8b19065a0b8c4f5809d1a350b8e09e8c6c818b06b43cb80fd018a07d611280cf017a121c3bd8097035a0e841128b4303ea01a45498d25024e124a0fac15502a634ec68d81f385b207ac58c40c583e602f424381ad012e1dec3cb80fd0072097c1268225018a033e3c98eff26421e3477b82f505c503161d084570ef61e5c5a180cf04be061c0328a930fca054c0d581a111a227ac55780c503ea0bd41708c6d08f232b20fac2a510360ee43978acd065e2c641558b810dc61a94318878683e7025c66740bd817a0c940fa40bd835a025c1d083cd090e0a943bd879701fa07cc1e28d53060a141c90f87571202223465c853b02360e5c240831101e602f41c98295168507ce3bd81f3064a354a0f9c585243e24044468cb906323a9c0f943cd835a025c1e6825f1ae633aa171c6c305c60fda1e6c487035a025c3bd8e17079a487c11a888d1201124e4258d1a8883055403441ad812e095465f41a382ee23d204bc4870ef603f42c48097034616ac0d6437f88ba01642c484570ef621dc4378d5b11a221a43058fbb07fa10941bf41a38f2e03f40d187931dfe2aac91c817707c723cc03941ad8f2e0e841b241a38346025c243877b0b1210dc5b681ad030e02041f18ea71d3e11042008b5509ea13cc27384db082627ac5c08b5b16c2189c190871907d1110666f8c6b063e32aa1f1c5891d82315490f8889036906b622b805908ba09440d680770c1611a414183ff0d4a237c1fc88cd02c612f444d856e8347025c0408325189d025e243879701fa025c24a8437007e068c22083e3215511060d184870b121dec3cb80fd212e4c8477b923903da0b0c77e85ab0d0d068e04b8495007e10dc3cb80fd04aa068c1f1c793247205dc47a854713e221c455e81ec8347095424a848703460c94626434ba47241220d6cd5b0c16094204bc0fd012e0d2c65387971896423c13e835703590d2e04b8e9f04aa31320f6c7931dee48e40bb8b0500f1025e0f68097092509361ab8b00812f09545d282750842498411284410e82025c7b741ed892a124c12a81ed04ae35cc66041ed890e1e5c07e81a30f263bfc990878d1dee48e418181770d861b3c8508695069623d430f83e3198a07b4209824c834716243bd8b6d198208d40a18e81152621d40d185470931125612a8cba892709546534487890e12120b8c13f1ee23a0c0b84487890e03f4192848f81023172243c0fd04aa332211dc03f05b2021c11d80a886cb2db49908b3686bb141c21a41ad8b1232dc3bd8b6d160206b45a1835d06ca2e0a242c0fd19e511f616c86e71ce2001a23cc2d916310d7658082c506ba2d0a23bc03704ca344a23ac36916310d761ae8f09163111ce81c86eb0e7a402a235cb6d154a159c5ae4465964a0d4458a438d871a240c3d587a3170106ee0a985ab08e203cc16e81ba88b72a3c3cf8a928577391c2c28e4c83eb07d45ea82bb1a85110633582750d2110ce3c9878d05ea1b0c395441f898e107a1c4c52b07110c2e12f830a82e310fc0b842e980c60ba2176c13d05d90a1622b8284844b09d411241e3888a078a074c44501d104869878120816300f4058441f88c2107a1d6c44307590a2e22c828a846b111c11a42bd888a0af2167c51b059d0ac67f082b0816f1c4c05b415d88660572128c45d04a110d621f8472831700f40c5436f8d2e18ba08ec70b023907fe0ff8464816b111405a431386260dba218c447104510be03a842982de)) (q (ReplayFast.packedGroup 6 0x383c7288e470576141c05e80cf1aae035c344868b05de478c74b842707e213b472d8b6881af3a5401440cf8e9a03f415d8e470052097c1648af51b121a2c81640bd8eae2daa033c0a1005240f405e81030ef6033c06b858d04e200a481e80d70ed603f43cb8ef700ce0ea448f9129247e2c641b4835108b62cc480982931a5d035e07e809c819f040c3bd8029207a02f4152812501ae039438780ce81af00a407e80d68207028424240cf894e033a05ec02901421e5c07e81030ef602f477b8109060a161461781f71be209c41328b00821303f4081877b013902f6081877b005202843cb80fd017a0c142c28c2f03ee37c41328188817b00a407e82710179040e05080290f2e03f46ab8e470576040c1ab80bd00ce0ea448f80fd021209946fa40678f2e019c1c6410980521e5c2394103888e03f413d84771be902f634a85f70f2e0d5c05e83b1078d03963cb8b830f521e945a181971701033e8f492ac814300a43cb80fd019e039477b8103026a04240c6877b024644f43b5854b0a920d14549903916b602841738b18826b00a408180fd0f2e039477b80cf039d040e06780e5034206fc3cb802901ca068408480cf05fe1dec07e8ef7059608fc5668103170218c431b863b16fa2ddc5aa840b2405040e3bd8797026a040c1f3920323f106fe0148109037d068607e879701ca3bdc0678589005207b40228e951d5a1a2c1f28e9709da0e341de81a109aa11aa0f6c0fd0b1202743bd80cf03190426084868b1d29042602283e509ce3a5a072c0cf0cee130c014879701fa039403785310212073e2c48b6d0ef611bc0c640e5819e16240e7877b01ca464c01440e5822203f404e85ab01fa027401487970596039411f81ed26422e0c56687571cfd07b617f879701fa21e43c9923903da0c0c824886503ea0dbc3068b3d0f4e2dea0fac37318a1039621980e51705073e067858900521e5c07e81cf077a044405e80450b62434c06e80831991073e0678325037f03f40c6c48f1991035e3cb8b6b013a02f43cc819716d1033e2c480290f2e03f412a80cf00de035c5b6877b037d035e92a85b0819f09542c480290f2e03f40e7877b013a16c416580cf1dee152c54980d7247e063206bc0fd0f2e3bdc0c483631685033e0148797059603f406787932642035a067c0290f2e2e0c072887907ea49e413e82b72092000406e807f019d073e12a802901fa06fe81e8068832f1bd41d885f72559063658c8369031309c412640e5879e3b6c27b84e909ba2c644f58b5b16c21ba4072409d8f2e2db49908ef7013904d62198edb09ee13a426e8b1913d62d6c1898b60824700a42f6879701fa109c3ac841109a613a4329865b23ae1712084c5ed0eb21044274901d0e22194a081c4e909e60f7206bd2391d6902f63cb83c9013b10cc343406f95563bdc2984069813a3172033ced1058900a63cb8097005201bc03680671bae382c1d28069077a02f40a78a511d3204cc6c340bd84ee089457582591be501a66eb80910179019e036806f0052025c3cb806701ae0ef41018069029e4bac5288133010635ea034c06d01ae1e5c04b806f00ce165403481f481af019c2ca806f012e1e5c05ec5b103e901a63358277031a01a2037c06d032e00a404b879701fa02442d8806d00ce33b413e8797017a01bc1d18b3701ae2dac3ab8cf681af2bd477984650e823bb484e40bd87b609f46698d05137633dc05e8123026a359205ec451257e10d4638406d805233b40148c5700fe019e04b8c9d0053025c3cb80bd00ce00a403683bd0f2e080c13b879701fa0d5c679877b168501b60148097022100a614680670b1a02f404b879701fa00a413e914d19e61dec22b80011d22436c036801d029e09046c084911b5500a6138828d012e02f403380d70206147407e8cf3021200a422e81a882131e5c07e835700021dec1d1858d026e06240e781bf02fa09445778a23208e152c0848ad916060d5457042518a3a09940d4902108ba37b20dfc1bf153d073e1ab826f167629fc553810907a22ca41a88b16831304dc3cb80fd06ae1dec1d1858d02c63d4c0c482db152506fe1329021021637b20c4c0fd06ae2cec770818913cd040e1388d4f01fa33cc00084570ef60e8c2c6879706ae0c440df8d250a2605942b682e31132476c4018a5715de040c2a58359168906fe3cb800108ae1dec1d183c1054a0b442c680fd00be110c0e78dab037e0944313860322d9073e1ab8165052a0b8c32e91db0d22152c52b41bf97e236ac6d8845d00b2103c1fc81bf0992073a188c0fd06ae2cec8ed8aa702ca042c6d542e386ae27f416dc54b24f10a562898165106906fe5f88db11b5606fc20784de851b019c05e80970f2e16c43cb80fd07461634242877b06c9035e05e8cce80cf02f404b879701fa37643bd80671b820ef417d8b430f263bfc5558ef705ea0fdc210885680cf025c05e80d701fa37643bd8797052a09f48a68357049a35ac33581e10d221be403385ef1b7a09e6173847880cf09f433586910ec6078437c914d00ce4a2414690611ece053c13c8a93062e11d214ac79701fa37643bd8d2f04e20a4e07e824d04ca40846de426f86ae2bda06bc0fd1bb21dec3cb80910b62035c17d836481af03f46ec80011fc2107205ec0bd0106035a0d6caab0f1a1d140d340d784de1dec04b80d7017a) (ReplayFast.packedGroup 6 0x3362060c0bd0006001405980e5017a000c0028dcf0192336c060814084070ffc0da40c1878a31fc0308ba71752141c2c1844f03ee336432f8203199a117402c904911be367c14d81730ef20302101c3c3265d050611f83bf1952050466a41f7878a0d0a0d5c2fd112241020cfc1e31e6e2f2a064c0bd000a02040018c4e817b00140018cce800b06ac05e8005019203e406b40c9835602f40728005033e03240fb83270ac6113c7568d1119f631cc65a811b0b06141c16c80d90be20b9c0f6c5af162903260cf81ab017a03940028f4f03ee0324684804519ca33ec6398cb5080a089c0f641f79d4e0c9a0f6c871036906ae0cf80bd1a22102c9428e970dfe011406741a59d0204320cfc005017a035e0408c5a819346ec68440bd817a001406b80c901f33abc19340c981ae001419380e5000a02f406b80f90ac6011421d844f1d5a3a54753814704ae067c0648cdf190a0f0c075cafb00c2144c67e8b93040e08ba064c43b089e141c07583ff0191067e2c18467195e2edc5dc8c6f082242ec16c86c305ce2c4a07cc0d7017a0014072844f1e9e3ab408d80f90b06141c0cf83ff02d5067e21d80c988d221c44468f11019103e666f8caf19f22bec0d28cfc81b33a5c8f1848107fe117a06bc0f901ae02f40228e952092237c876845d00b2091c06c40f9817a3abc06b40eb9d5a046c0b540d781f20f9c05e8045000a0f3c2b28099033e189c06b840d01d616c474b92850b8e475c5a48f6d09b22da44f28321045a1c820cfc40b032d026602c845d008a0f147538e952092237c1258173048e02640d340f99e9e02f2064cbcb05d6083205ec1110796001407285af0192067c05e841101f106861408846817b03242d7823f0102314417f830118962b040d28583031a315423180bc833f039400280c9081616bc07cc28104c2211a064c04b019203e4081c5f508220f8207cc0f91f9e129c57685c10876113c0408c51188e0f0c13080610a262e4c57d818c81f3020462882ff18aa10143ae827f019706d46a8810c81930324025840b21a2171c06591d681c7102c02583e107be17f406740cb899e159457485af2092085479a808f0e4e3c741d582a111ed023e3e780cb0f990016678808f1e9e0012067cae90aca033a002cc5301c6023c002826119ea2ec40088c6d006a04f491287e51e4616b45d88bb50892129c7e782cf10ce320c57984250cbe2b5c28c8cf3067237ba002c08f01c6039407c8cf518a633ac22e80590206001401a8c6d0286012c20584af01e612fc2be8c830b822f2c45d8e751eea42ba081cc531d3a068467940f981ca038c0478cf519d6141c629805f01f20cd466e83c3265e040c679418987fe0fb2081cbb1176a040c1638da282072ec45da8360811f023c07181031d5e33bc11f82f3031212b425782e7156e067c3ae8acb1d6e06aa0cfcdf105b236120c4c2f3047e478c75b8e311595040e04782f3047e040c1408ab281f311242228d5281c704440c480f8819f117402c91d70b8e18f426984d90b72033c071418988164a1474b8045095a102c574845d00b215948eb85c70c7a13642dc901b019e33d207ccc990222023c0728e9504ae067c07c84a71d3217040f68fa50bd206220f6ce9501f23e5c1798afb19ba33bc9018cf3039f1834563419f9d2a09cc11f819f0b8233bc0d5c1411959067e12b82f3129e253466e8ceb08a6141c2228b9315f633ca0c4ccf5176a2ec42d482451f3e4aa42a788090e9a4c020a0c5cd23a50496022856501ad023e0478563011e039420884b7093632b46758c6d04ba141c3ae814111d1023e047811104260f2c1ad90490b5e03bc35c88410e4a085414e8d7681a7118c7c0408f8222023c16f83ca811f104404784110222039410983cb06b61c942d78125094e47b406983df1f36178400e80f71f3e05d46158f77033e06ac0398e7b17dd04961e5835b042631b408184110312127409282f901ee08aa0c4c35b0426040c7cd80f7024b30ac6298cdd19d633cc283844500be112c3ee8f70820709741318d3a81cb330c0928d0319da039408181091d5e3a5467b825704e60f146438d01047e06246588afb129e17347b98d04837f00d463841a19eb222b414f8d2111b21e0c82c8346832f3a5c94285c70b7218020c4c21f1961048e2598e8f0b8d040e66181250246040c67680811d5e315a091c1231a0503be20780ef099e3f9a091c123024b000c6694123824604940814135979620640034125878a3ab408d841119ee4afc0b5412399da04260408c568207330c072cced0106327206bc45d081a4a1474b805907f6184c8eb80b709b217c430c88411e0e033e0e884d30f8a1d0c1f981a6817b399c7c0406f888e11da033c02900ce495407e87970052019c03785ed014202f42c282bb05721d6477c877b1be212b413c8d84817b03f43cb802900ce01bc8b380bd0e9a03f401480670142391c28380cf04ae17b407e846f1df2355c1648d88819f03f461c8c370bda027434740bd80ce028401485310cd2199c05e8585185a30bc11940bd8052019c29880fd0f2e01bc050916701fa30dc61c809d8cce19a41194067814200a43cb80fd00ce02f4081877b013a3bdc894823f05e62b3204ec0fd0f2e027401480e50f1a1d1446340bd81fa028405e877b013a161467540bd81fa1e5c03380a10052)))) (q (q (q (ReplayFast.packedGroup 6 0x44142288ba505a21fa46cc910107ca0f8424083ff08be163c66580f7147108b60898cbb189a33242288cc3049e31f40968251197a09e41a2812d0a0e160c21c822d045e3312116c12d045909e60898cc9197a160c65d8439221e39e46628ca7051600dc43887df240d09462c1852b2092237c0b190d1068a3df4128424f82223134295816f11be32f465280d1068a141c2c18439045e08b4662422f8eb20ae42408ca7070614f2116c58308a210e4202828b032621c424087df20721b9c65342039d8628e20e2c4610a464a6c17881c50b4a10241c7914723ca0e4a0dfc4610a461fa20c1c44f040505fe20691d70992171c309845d15d210640bf84ad20da415c116417f8cd2407415941218fd21b5429491850e9202ea089cfe111f20b44089824501ba01fc7a180270532118c03c8f45037e09ec0bf818302421b320dfc0fd18b647cc4498f23059a048413c4113845e044c0008068819300dc09680c8822708bc08981bf051e4a6c7df852b05d20f0c21c825503ce1d741278cb7069a3412127c05f1d3a0d9c01b8cb083cf10e46458d0f1a0632d42c1922300de1f8c3ef8d111d0221c439b828b0e9a176c68441bf98ba311c097806107860a3c94d8c5706ce069612a8c5a822708bc089811982de3ecc1e1852b051e1e041268079253601cc215842d004a009c02a8fe50232157c12782ed1dfe095c0d2875d037e341463a85070b060b220dfc05f06ce06fc74e41a585a22f3465a8d0318e60c342c1850700de0b241d78d110e9a16bc71d411382de31741478781049a01e494d80731896316c2158c57004a079c3ae81131182046c0d2422f85a23144117824506f508be6288ce7051a0dea0b0c65f0a1a4c240b0822e851b3efc12a8cab19ca00dc74e411f87fe047a145c405255509f63bd8d6e835729ec4ee8a5d035629da13dcc5700fe327211ec23d063509e662d8c4b18b21d741338638847b164413c8b9908163fc4290823c84f311642c083891e8e0a2c2058ff10f0a08f20ccc03704d2431c0cc426f8b06340a12ec66b1429094622e805923ae0ff4206918501261b540d340ab82de01cc03c8025003a10ac0558118849b0a3c8b6802700e5091612982b0848307444178eb723c508f674b87d12509080e2c188df02c6400c4508807097a21d410191d684673dd400b422d88ba016426784cb065508ae3bd8d9e83c310fc335827703c21a442e0874d23460f62112c797000d032613493090191064e2c18192842b160c28380d8842712d439941698a260f0c01b9233116e2b5c1b687e50fba1f840b4833d0cc2205c3ea88590fde084c842846d054d083616c813d014500362d5814922a6003493d904f09521d8c106413584c20b6410f85cd0269084e30686410c7e42147d081fb8dbe130400780530d7e076416b88328263100c09841ab8c6a08b41bc41a18876039c20a8425241a11a20cac43b089a100478a926a82eb0fe4902803081cb160c1af40e3806e096c03240cd807a0b6446d80a90b821fc442983d6817b18341ea88b910aa213415588d110b21a942ae908481731da44fb80b903f5016e201927d210a0eb4066811c800f0014663800501ca02f4003805b02ea038c74c804521da434c92780dd07fe0e14403887523bd038e0ba80e500b602f400380051996038c21d8e9504ae3ab408d80dd198238440ca8cc508223a5c94285c1090240644498f231c9e065e57d8cc8832b10148ef8871111a47ca0bac005197d038e092840b01c6065a02dc0050c91001e05e800519960394003805b1d5e330202dccbf0b06141c21d82d11d4e0f147568e950eba046c12b85411126222c7918e751c7e016a0a0c3ff11d1016e5d28c6718fa332480181630451001e0728005199602f416881950342001c6038dfd02aa412414d81aa800f065465f82d10b5e001c1098043042a329a003c5af07fe2e940a58cc102aa08f40a08c67194e05d416c82670bae086c7b18007102a22fc7278c2500b633220d0c0e5000a332c05e8195034232fa0d5c8df184a3c9a0d0c5830876113c00183c511be36840b1812f057a222c00b865f034106560ca81ab0086084e7a68cc08357065465f8ecb0a0e160c10981ab203e319a0caccbf1d9606541128dfd1bca05547518c25078a35d417091c51b41089665385af042b099c8bd82150e9a3d6a10accc91982399c0aa8552832b3b2c2838583032a084e6fc83c3078a3684030822f034307dc70141959d96065465340c98fba489205ec005199603940018111197e02f465d8c4d1f9e09ac63e8107019207d2083c51304d6017c21d83c315f6063432f844b06da22ec1a292751c9d03262d6840b1f560682060c035020d02f60888c4d017a32fc1358cbb1982141c3ae858305920b7c1a240bd997e31342278cc105fe141c2c180e9017a222c1ff840510d248540fa40bd8eba050c0654005800a000c66b8003000a030405980bc818303040648003000a039405e8cdb0b5a3ff412b8e9902aa3e1c1e2843b089e07dc6348c7f1952336409382d900c2197c4978a3d140a456a106cbc50db10506392840f0281081e63d92ef196d05d620787250cb2381454d861325b505060ba85e30c26194a060c0050182000c66b40c1800a000c6688003017a001405980c1017a03942c18003019200141e28c7f057a224c7918f990e9e) (ReplayFast.packedGroup 6 0x5e42308ba505a2169c79a91e501e60d1482085df109a31f442c80c310f503fe8028f3509622fb481d40cd8672170493f8ea08193082424080cc815b11740eb88de81171d44330880310d220ec857856b1106022c26240a5808e3afc1d382dd03a901ae3b4825c80631d34866402f9fc20372007c00f005e32ec7a7800f032e003c0178cbb008a07a4228800f194e0324660802f19763abc6498045174a0b4421d865f04ce00c465e83c31d3243b46338c7d2052021c661846109424a148f183ff0b82393c45f8f230fde21dc97c91b08063003c0648cc1005e32ec0228ca704ce01640528e4f117621ac74c8e9521da41240358247006102962e085cd1d2e1034662402f801e04440648cc1005e118c3bb8c7d197601f466180fd198e313405281071979029696e802f801e32ec0648cc1005e02948948cc6814b00bc0078cc90222313421e8cbb174a032466082d10cbe02b466180a5197a129c7e785ab10ce048c63e40a5801e03246608cbb014a00ba056c26b015900be0078cc908a20444626843d197603246608ba3173e329c07f8cc7022a330c0178cbd24aa3f3c4258cc518fa0d14202860d0a26099456b86e7116e05a419d87e50fbe059c10e8221050e234443886a50ac20a2a017c00f0192330408880ff198e00bc65d40ff801e329c6648111189a10f465d80c9198209a407f8cbd015a330c7e7810718f902b62288111087a118415f929b0f5e1ddc3bc8283068a3ed446980ac81ff329c134845d11be1dfc3bb8163198631f445b8fcd18cd03060e18275084206a40ae834120c102ae0e68ff480fb145c94d81d3057d003e47c80c9001e33441688c4f1fc2333403f8c9501560ac403f8c951f7e333403e8cd8815701fc64a8ba920aa33647df807d80fe325403e825519ad01f603f8c95231a334c03e859b18fd01f665482690cbe01fc64a83c3087a0db44258c6880a71624115400f9fd62bec7f0800f01ba01a4000808c801f3f8406480c1001e0954687400f81923f8406080ab257a0b44147859b0206069400880530cba3f5c07f81570b36322c6848c73196a129c2d5811f07ca170421e923306121f7400788592499014e1688fe1019202ac0ab80110b36014c03e80ff894e16ac0b0407d887a0f0c2cd8c8b18e63efc1b682651969014e02f83c3051e4a6c6818c871a022f045df8bbb18e20934932916d0c1a00d4043816302e605dc19c81bd038e03fc1868809100a0c3c468801b0d3e1a84028805300f9055e2cd84a7082216ac08f83de8207095467240c181560b4410a80c118ba3efc65b82690b363234147929b1a0a144c21d92330fba19bc32e884b18ea22dc56b816306720f8a060c215257a197c0ab80c10206197c1e1828f2536166c21d8fbf196231ec135836d00223192081c28f2536166c0cc82070205066621d8c890d4e0662103c43b0425040e21d8c8702063402060c65f07860a3c94d859b08763f4c10b8b9d1962081c06087dd037e319210bc269006e197c10b86a71ce61d343aa85db191d085e32f843b042609a401b805f0cbe10ec5e09233025603043ee87e11ce631c422587ef0e9a1d5404382d90a0a341c05485ad1de1055e32f8215051e4a6c2cd843b257a311c62b80610cde144c437815710b6232410b8c59080a18348c342178b36311c03082150786197c95e843b051e4a6c62b851310da202c33787eb11762e2c7df8c4b01823114043803b024e0b6413390af0152393c0b184810b820a2403942158b3610ec95e8c5119ce320432f821519c63efc0818caa842b166c640828f253633842898bad08763f4c0608cab18d609a445b8ad702c60ce403c87cb00e5040e095819881833cac1ff8102815702ac7f5869705a2315403f89ed1936118c48282a31e8a009c129816f0d9902ae7f58c5500fe326c055825519f502ae66f8c5519fa02ac67c860d080a197c03f8c9b087a017c1e1828f253633dc2ad843d1f7e09ac0608caf18de066465282e8815731541688cfd0cbe337c03f8c9b087a2ee41478fd3253632bc67b80ab190a084e10b9232837f09ac06040118022212a0b0c24d24ca422c800854e824719bc45d411f851e007401092c11fbe10ac21686e50a9d040e21d8e33020617842f88f231f3e21dc9898eb2820738cc0a985e10be23e7c081402f85a200ba089c40b0245040e25a8e330a221552017c4a721a6102c25985ab08fe17942fb84a7005e45bc86b40e78b5a1da410940c995f6044c65d843905a2332406480451d2a095c0738c7d00c214348268cc70cbe040c6618017197a112c45d8e52802f197c2868ead02363a5412b84510872237c3bf8163047a005c06c88bb04d9040e21c8451008a4134663865f00c23ab408d8e9504ae160c10a81610b820f0c7278cbd046622ea073cead02363a5412b8cc908720f1464985912326331c32f811f01cd03260898cc908a232ec21c8c4d00be06fc663865f045a31f42868111049e44e43bf929b003a32f414183c3222a03243068ca702063312127cc4d198e08b463e8cc31992331c096805f049e32f41e18366849f160c286865f00b21174117cd9f0ef6001a116cc4d199204440b788df197a08b466191430d320d12116c65f189a017c21c85830a0e496444580e8837f044c65d8c4d1992044411681bf18fa04b42869139003a05e423080712536)) (q (ReplayFast.packedGroup 6 0x313c2f68c55001a03f404180dd257a1d64208827f09020f840c9801d22720422038c00d001633348c9800d001601cc628400d80e2002c66b800d001e02649704071815a0036261800b001e035c038845d15d21fa41c0807108ba03f402c800b001e0a9435e840b0b8e475c264800d240a10bc090400d80e2102c8eb85c721a21af422e87e90cd603f402c8ae907ce002c2f6841902fe184c31e84d909a600341188df7105a057c0d540738102003a038c00b0692003a002c2a5013211742068e970b8e475c94285e10c8602dc092800503a2134c04881ad078d00362d7800c809b01340ba400d81de023a005c00b001a01b6152800280bb1434997400b81fa01b4005801f00e2017467e407180da031c07e806d0016007c6738401086e3a9c63a80b1078a323200fc18d054a0032005c071003e0344038801f0a3a01b4005800d02920a9442f816f1ede1f240128073071e16ac71c401f80e201b400f805d801a020c8ce80dc803f01c4036800b001a020407e92bd054a07d41e78ec1022a315c62385ab06b610dc046805d0232028c625801f1d7e170416985ef1d1e183405e8413168d028e036800b001a020403882a501fa4af41e78ec1022a315c0308513011a3114043805d170a2e241ad8677098610dc1e082d906660bfc061819d13e21dec1d0858910e221dc437912f0fda225c14886610152028c3d8823b11ca0fa2061c76901910236866884b0ed206ea038c06d018e02340618070818f0374041800c811b0864038c0fd00da19dc26183cf0016003403882a501020d6c7608c550116315c0da8871109e02348208c44811b05bc0638fe5028a0d0421580f0811705bc0e2400b81ba0444005808c80e303f403692bd0cee130c21b83cf078200341528083010204447608b89170a315462380b1019a0184286812f01e601c462b858302062c44065819318be1984331875b090616bc35f87ff01c22792038c2a5022203cc1ad85a508c205e489c929b220a06e403891e5004a00744518151033a02fc2c7852480db02b400682a50222003415280fd031a0034152808b022a237c824845d06b60f3c060806d033903062d6876902e619dc26180fd03520a6c6cc851b1e6a459471d408b801a0a941f38677098602041ad904911be1dfc5c48b8518aa0a0c0b1816f02e6315c62392bf0b06025c0c1834501160ffc20391d70b8e0bfc14d84bd0992182c30980ff1ade1dec0ce408b80c2160c2288437078206d40c980cb225e21c443784890906022a047cae90c321c9479a9037011e068a00fc66b018209d4215929515aa05247b7816d003e01fa06ac66b0b7501fe13a84211d7e42fc1d385b7071e3a12035c26f19f501a68e186cc805f428c0ef400d80d6003447c8afb005e07cc034402f80fe00ba035c00d01aa166c06a800d1f5e01aa08bc12b0d4d01ae006800f079e0b440358095022e3f847604117812a3efc625826722f6091462e406b801e003406a8117023e316c091806b18bd048e1e7806c823f047c7df8437078209547f0828f196a322c6818c73256e09949198513116e1f7456b8163254a0ce4039865d11e5047e7df884a82334b0c62381271889035606a88f90019035608f800d001e048c0a5800f001a46341e78f050232316c62b8ec118a2160c0ca878101a90466006816f120a3c140078095023233920a5c00f001a047c1688123052e0f040a58c5b188e315c030809706ce2bec62e414b801e003408f82d102460a5c04a8db902960914687414b801e003404a86971f7e3f840f38ce48247315404a8cfa823f0954006411785a20a5c0064107876a44c41578f3305820cc40db41038eae032a066cc5513f2311204bc12f03c900360078003001a025c0668c7d01a309dc08b40cd812e003400780cd19263a6463380d107fe151c8d58cc3089e162c85b84bd23ad034604b800d1d32033464980fb001e10dc0688cc3070a201c43a911281a3003c0018115012d03360068097001e3ff400182770019025e00780970005030e0a39090812f00340078097015a151a04bc0c318ce025c661800f001a330419290eb1925030e1c5800c812f003400780b918fa413404b801d07fe1c242a340b988c2148c0d4409799820034007904d003a010487e930718cd0036088800f000631345d2800f079e0b4407e8cc908a2030c08a8cc3012e0ffc2a3814b08ce475c46f845d097a00340b180c118fa412c4258c66812f030c08a800f079e02e404b8cca8173030c08a8cc3189a1da42d6927b18fa43341a2869d01723314289800f007210dc1b58ca70cd609d421080cd0d2502e62d6800f05a2081405c85ef04ca329a061c0fd199231340078cc10186330c2c1850701a2332c3bd810307fe151c2e391d72092182c25e82831add040e66080fd19921264438888d0469034607e8cc91982030c5d2800f079e0b4406883ff0a8e052c2e390490e4a03bc2d786191e6a023a068ccc101fa33240618cc30a0e160c626800f020603441948344820716bc079810318fa05148a04103801e00e421b812d036a032c438874d0fbe213c03283d504ae170434a40c388a2003c6268039086e0f3c3bf913902f232f4765804f0186332c24c91f710e221bc633884f10b20f4c1f685a501e6120425e81b909fa48842bc40c3a272015c027800f079e1dfc7658cbd220a) (ReplayFast.packedGroup 6 0x2ae28e81a8815341e4173870323c5029e046800a814719ac73b409984ca0262004c4170011019e2ac80668143071c846409f8a3e107a04cc035054d025e222932e812b122c0c5401983f240fc0fe400980120062048c44711b9023e41c833e802b029c2cb8014811b01c404a8052802b005401b820c810711240df408184d64892002c00505e501f600282fa80f700145d74075800a2ec2039c005176901c60028cf080d700146fd405d800a382202bc00519d9014e0028cce809f00146364043800a33ca01dc005190500ce0028cee803f001466e401b800a33aa00bc00519e9004e0028c988023001465f400f800a2eca006c0051959002e6298005800a002c00780b3001a336404081f7189d00360058005001e00446668081189e02cc1e28c7f00c211341e1800d0876197c0098cd11d323d3490981551ffa31a4019804319a6095c0438ca9254e22ec3f5852f024e0b6466d80a90b5a2bc2009c00d001600140078011199a020462780b3078a31fc030844d078610ec02e4011a5ba002c002801119a6003466c865f002e003c152867700b21174059877718fe144c00940178016001466880170b06334c2c8877f1929005e002800b19a2004496e800d0016001466c865f19a6141c22e8059001e0a9433b822e80231dfc002800b0166003a002c00b001e020457d8011002e315c0028c51089a0f0c006800b001e0a9421d867718ba098400d8c4700c2144c7db8755000d006e005800f0022006c62a800501063f3c06e401b8022005c62b80050016003c152808301ba003433b852b0b06006c62e8463053e238403c833902c605bc6238097057a46447e8401b8022005c62b80050016003c04180dd001a1d743a788c11d0209fc0864017800a0044628844d170e002c00782a506b6020c06e800d22724a6c230801d009e0a0c00b8c55057e3cb403e8779097a31747da88cb094221740c483de802f0014005800f010603741528011253631441ad829f07862e1c006800b001e31743a788bb2612022c6234011800a002c007800d054a19dc07c8017002208946fb4011800a002c007808301ba3c94002800b001e020c06e80f900224a6c1419139009e118466f8bb71772005c233800d008a33f432f8395035e183485d8cf88023005c006800b001e19dc152858f000e002c007800501060374792800d0016003c002808301ba005c2c780110786118494d8677066a3ab408d8e9501f20a9421d82730496069c282875d02d6104411f8241139e2b2c997809e802300446744017801a002c0078677000a020c06e83351d5a051c74a825701f210ec00f83c30036005c67b80eb1909005e002800b001e020c06e8ead028e006c95f8ead02363a5412b800d0eba005a00dc00b001e001404180dd1e4a0014005800f0106037489c804f08c24a6c00f83c3001a19dc19a8ead028e046c74a82571d4e011407c843b049609cc0d3850500a631bc6428cfd195e021c030865f089600ec16c8b9310c61fac40880ab0035014e005800f08c2001404180dd25363a5412581a70a3e141414e8273035e44140bc801f0786003433b83351d5a051c08d8257087603642e085a52256014c5cd80b5171d014e2e0807b1f863a4c4dd8ac11726027a00fc0050016003c04180dd1d5a051c08d8e9504ae03e40068cdf19021d74286801782820682008cbad175644e40bc846100aa015c1018078800b4b74008800518ae237c005800f054a04440b78c470a26117402c800d0cee317432f801380a6001a002d2dd00090046005800f01061dfc62492dd0efe004c74a930d18f241240068ca3002e326c1258200800b002c00782a5001a19dc002845d00b2011435e840b07be0f84868800723ae171c31e84ad09a6033c747886502ea06b447a82f7078a48b41c640058822126c022800d0016003c33b86150aca0012006c00b001e004466b808118b63a54139800b001e004400f8d09001a339404180dd0102316c7538c73054a32d457d823f23760b64687860d156e170c563401f8022002c007808118b6335c2b18011001a002c007808301ba335c0408c5b1d4e31cc1e28c8b010e03e467d850d08723ab408d8045179a130c65a803b05b2007c942848101521fcc3f587ef107a39d444781dd20063b9c29e85431a22058c19c858100d61d3429c90ba803f0044005841119ad0046006800b001e020c06e83250016003c0408c4f0022003404180dd2072418c27782cb201a45041dd401180e2002c00782a50986003404180dd00e60204627808d00220d146258c59043e03f400f860d047e0b6403a920320f22ad203ac00b001e0204152800d010603740398c4f022a315c047835b094e0f9400e8074811f002c00780a1033901d608a9161085601dc0608074811b002c007808100e6495462740738016003c0408c4b054a3154039823f0016003c038808118b2087c00680fd003e18340469203158d0236005800f04b201c40408c59043e10141528c4f001a03f400f808301ba4af4816834500760b64046801d2272315c0da887110de204c42c91c103b10236005800f043e10140408c4f07ca089c240885b01ca493489d810880e7002c0078081054a313c2f68c550872312c006808301ba01cc1ff846707c20f7400e8049095a44e41a282e718ae0b6418f81ed033901ce005800f0102))) (q (q (ReplayFast.packedGroup 6 0x2b9a01fc46101fa01cc03a84cb00b246ac92f83fd07fe00cc3058b7f00fe0034002803f0c9900d633580fd22da09c40508000802b03f400380530036005402282550069012624184890fb501161e0843f009e00441c5800b0072017c07e80430a0e003c03d814304be35cc03280170fba1f843f182912186214474086610222061c07985af008e120c24480450fb61fd447180e113c209d401e4047807210fc039807523de0f642a183ff0b821d3403f800d0ba200cc392903b0ca6196c1d9820e808b013c079818701fa010c330800f00f6120424184890a661f6c3fa88e301c200f475f82750842011c14e89e3097e444201ec0f3007a08fc00289de807b03cc00b86270e4a1b844f440158036001c02980fd002a00f4005804500920ffc4fc80a48093006c003805301fa005401e800b008a3f840088559008601cc03a91d70b8e12f4267860b0092005c82485af053a0a6c6cc8f350e4e40da024c5070b0a09f41548170808b0954008801f027e017c029848b01fa010c21f83c1001e01ec12f8d731ee206c495980170fca1f743f087e30fce17041ff818f08061c9440b90c30fde3a04044865b063a086c04c84a2807b044401acfe10001005674f800700a600f400d848b0136005401d83c5002604ec2c381e0802b006c0038053001a23e400882770cd6122c04d80fb0bb203a411186d105b209647fc8ad2800f018c0088049009e005401d8087003604a40038071008a015c03980752326002c22380350032003412d80e3116e1f843f1816302ca1fbc740801300de005c2d780d880df111c1be4063808a015c024804f002a00ec00d800700e240f409480fd0086115c283807524ca09c47f0824d067200040b18ea101ca200c00b889901ad0056003807101fa0054064824d02de000200ac00700e2006c02280492326013c02b80632326044400891930016111c09f807300ea03f40218019001a038c3f288170fc21fbc12d8035003e23443ea87dd10b2017c1e182910fce022492c86610106005406f806f002e0b643f18e81107a141c0b780770b5e06e429e91e5073612042158e3502020f7a041c00d0022003c03d83ff082200cc002860d0c8242147d0863f050a07ea03bc13f088e017c00880fb01fa010c2838073001e01ec03a801f0786496404482910cba198400c800d04ca0b6403b854301321d34298800480ef14cc246837506ee0e740474007808a015c00d8049009e001c00580350a0e02c42c280170b0e004c04187dd027e017c222807300ea024401d806302de007c11480768123017c73a8fff1d42058c19c88df11ae007c03bc44b0085018e46f8fe10851001e756811b0cee015c03184d711f2001a031c67711263c8c47c8afb01820042024c0450036015c02488f90016017c22380cb00c6007c03b8ca501e63efc01d800d246601bc3ee80171cea49641da82df0b5e0ac40dc804302c6197c7e885cf00e101de28380130002161c07e918100e2024400640639fc2012625780570a0e004404b80fd00e2012400580bd23c6004c2e08587033d012604b805701b6032c00880fd00e2018c2228463095e01cc03a829f0092038c0068111185601dc01280f480930a7c77c80cb002203f40388263095e01243f287dd0fc620f473a8e8101de230c19c91f30eba0dd400982d5194a03cc01d9025017d03be019801101fa01c41318063001a08fc00285cd05022ac206dc0cb0022025c07e807104c6111402b85c101b6166432e801701de1f947918bca81df0a7c008806300e601d4071800d02223d642ee8c2b01e607c439383b3066d036e00880fd00e2098c22280570d02230474084d7000d032e09c82e5194a004a04bd0d100ae010c22b84af0a0e007c1e1809700e2111432f80cb0b82478c77c800b000e00cc02f85850ef61d4c06d40cb888a115c00885070196017c1318b928197004428380bd0026161c0654097803e010c25790a51cf2443c4788033047e001444281ce808b01cc03a801b08c22bec02186bd01de0114257849f012e01c410888f0812f004435e801f08aa0f0c078803b00c2143404b40f1a4b63294088404580ea2bec35e80ef0086006c0278045001603c434c807081e3013c03a8afb0d7a03bc022800b006a006c09f84470022118403980190fd20034282852304b6038c01d87e10fc6021c56b87ef1d0203c43ac8481233103c6230801b15f6010c35e807501de013c022800b0fd2148c0398019027e007c019823f000a18340af81ff141103be14b8000808b0114027846100e601d400d8011232603bc33a803281df01c474a8273026a0032075c3bd146d03a683c929f01a9036e3e9883111fe232406d40e58b5e057c08340dd8cbe3eea06dc69f0c521eb206cc15f05b23c5c0d940a18142009c0e490ca81af141c8d040d183de4202067c029002d033622185d104ca11f2058c1430161032e3a78f3703c50216042804281931174932810b021e1fa2000c0430002007a063cae908ba09c4932810b0b6e0e440c282f901b644448eb87b916fe1a52058c0b10101030e13b815b060e0572060c0710e9e010a05ecea7001502de46f801e814b3c1401d4019a07217ec0258275038601fc00c405187de0fac028811c80ff011c052805500fd02d65728ae28167173413382d90301024604880b19d0603a2056c51d034d) (ReplayFast.packedGroup 6 0x2c00080570892004c04680171f9e0ed401d8afb0086197c14780010026005400590490582007c12b83c306da3af402740178002004c03a800f002e118c1299209120a0a647a280af0835005e00b801500160004009844900be003c02b80430cbe115c3bd8021003e11748248f05035a0a0c01d89d321720372010c0170086003c02b865f0002004c00a800b089201cc1e1801d032200ec11b88bb0209007600085ab0025006e2538052801f003c01040198042001c00c801b001a19ac13a90748033006c006807500e6003c00b80190051006e0138053002a002c011801104b603f4000801300ea01cc003801d039600ac33f80170742009416a802d009e28140f5929f027a006c527402d802a002c22180010026001c457803b022e48cc3f2883d00620dda012c0430002004c0078057002e1dec00a800b000e0094238804e804b04f416c802480570054005802700a6110c011801104b60004009800f006e001c03a8073003a046c0a4815300ca00ec02787e105b21fbc15684810412033a013c00724aa0072012ca3f264228da011c00104aa004a00ec1cb003a001c01980210046014c012859b115e0014066804e804b008c0298021006603f4003801d04ca072c00a811706a60ffc0c7831508ba016402640238042003c02b80070046005c2d580668047008400381cb01ce013c16c866b04aa411411f800520f22ada00ec00b002b005447c8010802b001c00a80531d5e008200ac01500d9003e00780250e1e008c7928461004e001c28b906d0e861e3c943801d0a2e118483680750046027c25390c901a23eb41f240278056009c8c6805c804f4634013806a80570a940038053004f04540014025857e001a011c075004e05e42d3912b08c2009401381790b4e44ac2308023004e00ac2d3850301ee13340bc912b1b324a6a015c02702f2169c895846109ca4792013c1790b4e44ac23091e502f2169c2bc878b08c244ac121402589b24792011c4e323c900860008012803712045e84015800209dc0098ffd000d000600a80530002003400d80111d221b5c042401b830e005402982a5000600040068e9f0189005603a80730002003400a80071f4a012c25383e50bd23e7c06940158002003400a8e9101090056000800d030e3d3c0884001830e001c00d8075004a005407e8b670002117405580c6802b001c01181870042005401d4021800e006c011800b026e01c4012808508c60a6407d802124123d0c7a28079004e01a2010c03701021f9440b84630532099403980751c96014c2eb8e8b02f6092430b918f073200ac0de8021005d00960128023800e3a6400dc1cb004600e400d80a900a603a4001401b807200441cf82590046013c16c8133000e061c00d803b007a09dc08a8ad100ae00b40b281c1153900f60e5800300a6126c11f8005156d006e0a7851d146e006c1de80030b52360c029403991f2008e0038187004600940058265009e0b640998007039600e4509803d146e0e8c00b85a9033628ea01ec007030e0adc82480150686000201cc04f026648a494f82e105ce0c8c50282f50d86155c2ce85a9002e1e441d183b6804b061c088402382b2005600a81370015005603a80730222008c07e800108ba412400a80ad00a602740894023801600dc132807300ea01c404280810532118c7a28f430fca01e443f8025003a205c41e817d0046013c255814d0471008e7a18055053201cc03a82d9107e005c5e48e2f058602cc019401b86e201f407540158a3a117482480ad002a43840d480850005005604985c707fe00cc1b5800a801f14ac003c00700a6003c00188f9014e004c57d8084801f006c0038053002a008c01f804f1d4e002c01c8057228600ec096850d00c201d414b8011030e03f4021843f078201cc007807b04be01943f287dd0fc2209c41e885910a201041ff91ef0862170403f800d0ba21724019925f003e11543e98663009201443fa88e30d36038401e801707421d5c78082b4807b1e5c01e4041887e3a9c0058057228600ec096803900ea0a5c00885a501da097c03287dd10b2143403080fd00860f0403d91ab003e11543e986630cc2010402d8032808310fc753800b0072004412f80650fc63a043f0885101e601cc03a8045001a010400b8f9b0902011a022c5ef00fd01063ab83a104b6038c3f287e3107a3a04185854306ee0ce424082d50a0647843948d99017500fe00a805701fa01d40118073007e022c01d403f802a015c23080fb007e082c051403f802a015c01180fb013605e42d2807300ea441494d8d9901ee057c0d94023802a015c230801b000e014c0118013007e0104088809b018606a2020c0150172015a01fc0fd000246ac1ff9041109a214c73a87f11d020254986803a806b058c05b4023809e005402b8035004609dc0884023802a015c01a8423001a03f4021800700a6006c21f801500ae00d42db803f003e004424f846100e601d409880330046082c455402381fa005402b80350022001c029801b087e16dc01f801f008604c4019849f00261184039807502223a8c06a80230416076c453839f077a096405a402381fa005402b80350022001c029801b087e16dc01f801f008604c4019866b093e004c230807300ea496c0208ea301aa082c0ed8ec9114e005c1cf83bd1dbe096401585930046)) (q (ReplayFast.packedGroup 2 0x15c00d865f003a455401d8003009e0db445b83c30069000e00e800f00ae115c00c80710cbe001c00b800300a60054005801104c61124000801300be01d4039801b0e6623c40a986c11d661cfc2e0915b001a14647e180050011007600e80068037005c00c80070006006a00bc01900e2001c0078019002a) (ReplayFast.packedGroup 0 0x457d80428003001c00b8019002a002c008807104c611240008013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30151 : (runProg 6 (evenMask 217) (s30151,get4 s30151 0) p30151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h4 h8 h30 h56 h68 h71 h85 h94 h102 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s30151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z5074,Z936,Z936⟩,⟨Z1819,(R Z6370 u104 104),Z1819,Z1819⟩,⟨Z2589,Z7649,Z2589,Z2589⟩⟩,⟨⟨(R u8 Z369 8),Z3716,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1147 u94 94),Z5178,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2117,(R (R Z6770 u4 4) u68 68),Z2117,Z2117⟩,(R Z2776 u56 56)⟩,⟨⟨Z640,Z3888,Z640,Z640⟩,⟨(R u91 Z1385 91),(R (R Z5505 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2274 108),(R (R Z6874 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z768 71),Z4468,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1566 27),(R (R Z5870 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R Z7257 u104 104),Z2435,Z2435⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5100,Z1004,Z1004⟩,⟨(R u37 Z1881 37),(R Z6572 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2644,Z7755,Z2644,Z2644⟩⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,⟨(R u71 Z1193 71),(R (R Z5254 u56 56) u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2148,(R (R Z6790 u4 4) u68 68),Z2148,Z2148⟩,(R Z2829 u56 56)⟩,⟨⟨(R u30 Z674 30),Z4136,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1404 27),(R (R Z5676 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z6917,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3077 u44 44)⟩,⟨⟨Z806,Z4548,Z806,Z806⟩,⟨(R u30 Z1621 30),(R (R Z5982 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2465,Z7333,Z2465,Z2465⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u68 68),Z5128,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1911 37),Z6680,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2672 u56 56),Z7794,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z510,Z3814,Z510,Z510⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5399 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2188,(R (R Z6823 u4 4) u68 68),Z2188,Z2188⟩,(R u121 Z2930 121)⟩,⟨⟨(R u30 Z690 30),Z4272,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u85 Z1487 85),(R (R Z5748 u56 56) u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2353,Z6979,Z2353,Z2353⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6012 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2541,(R Z7426 u104 104),Z2541,Z2541⟩,Z3306⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3658,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1110 30),(R (R Z5153 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z6748 u4 4) u68 68),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u37 Z2712 37)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3854,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1354 u94 94),Z5453,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2257 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z723 u94 94),(R (R Z4356 u56 56) u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1513 30),(R (R Z5834 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2392,(R Z7180 u104 104),Z2392,Z2392⟩,Z3187⟩,⟨⟨Z909,Z4959,Z909,Z909⟩,⟨(R Z1761 u102 102),Z6080,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2570,Z7478,Z2570,Z2570⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),Z5083,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z6464 u104 104),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2593,(R Z7661 u104 104),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z415 1),Z3741,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1173 u7 7),Z5182,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2134,(R (R Z6775 u4 4) u68 68),Z2134,Z2134⟩,Z2788⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),(R (R Z6878 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u8 Z782 8),Z4496,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1584 91),(R (R Z5955 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,(R Z7270 u104 104),Z2443,Z2443⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u4 4),Z5107,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1894 101),Z6592,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2649,Z7763,Z2649,Z2649⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R u8 Z1204 8),(R (R Z5299 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2155 108),(R (R Z6796 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2847⟩,⟨⟨Z678,Z4156,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5692,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z6928,Z2325,Z2325⟩,(R u108 Z3098 108)⟩,⟨⟨Z813,(R (R Z4576 u56 56) u120 120),Z813,Z813⟩,⟨Z1640,(R (R Z5992 u4 4) u68 68),Z1640,Z1640⟩,⟨(R u108 Z2473 108),Z7356,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1070 85),(R (R Z5134 u56 56) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1915 37),(R (R Z6716 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2682,(R Z7807 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z528 27),Z3820,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5412 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z6827 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z701,Z4288,Z701,Z701⟩,⟨(R u30 Z1501 30),(R (R Z5770 u56 56) u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2367,Z7000,Z2367,Z2367⟩,(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4696 u56 56) u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6018 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2551,Z7451,Z2551,Z2551⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3666,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1114,Z5159,Z1114,Z1114⟩,⟨(R Z2032 u56 56),(R (R Z6754 u4 4) u68 68),(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R u101 Z2734 101)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3861,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z5458,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2261 108),(R (R Z6855 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z740,(R (R Z4408 u56 56) u120 120),Z740,Z740⟩,⟨(R u30 Z1517 30),(R (R Z5847 u56 56) u120 120),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2403,Z7192,Z2403,Z2403⟩,Z3198⟩,⟨⟨Z920,(R (R Z5051 u56 56) u120 120),Z920,Z920⟩,⟨Z1773,Z6210,Z1773,Z1773⟩,⟨Z2577,Z7509,Z2577,Z2577⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z977 91),Z5088,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1858 108),(R Z6540 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2616,(R Z7666 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z437 65),Z3746,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1178 85),(R (R Z5188 u56 56) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2138 u44 44),(R (R Z6779 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),Z5612,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),(R (R Z6882 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u8 Z788 8),Z4512,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1591 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,Z7282,Z2450,Z2450⟩,Z3260⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1022,Z5112,Z1022,Z1022⟩,⟨(R u101 Z1899 101),(R Z6614 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2656,(R Z7773 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z498,Z3783,Z498,Z498⟩,⟨(R u8 Z1215 8),Z5321,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2159 108),(R (R Z6801 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z2854 u120 120)⟩,⟨⟨Z682,(R (R Z4176 u56 56) u120 120),Z682,Z682⟩,⟨(R u91 Z1428 91),(R (R Z5704 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2339,Z6940,Z2339,Z2339⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z824 u72 72),(R (R Z4608 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1650,Z1650⟩,⟨(R Z2485 u104 104),(R Z7373 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5144 u56 56) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R (R Z6722 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2693,(R Z7813 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z546 91),Z3824,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5432,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R (R Z6842 u4 4) u68 68),Z2222,Z2222⟩,(R u121 Z2940 121)⟩,⟨⟨Z708,(R (R Z4300 u56 56) u120 120),Z708,Z708⟩,⟨(R u30 Z1505 30),(R (R Z5779 u56 56) u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2377 u102 102),Z7006,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u30 Z3168 30)⟩,⟨⟨Z894,(R (R Z4716 u56 56) u120 120),Z894,Z894⟩,⟨Z1726,(R (R Z6024 u4 4) u68 68),Z1726,Z1726⟩,⟨Z2557,Z7457,Z2557,Z2557⟩,Z3317⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3690,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u85 Z1125 85),Z5165,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2076 57),(R (R Z6759 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z603,Z3866,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5468,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z754,Z4428,Z754,Z754⟩,⟨(R u30 Z1521 30),(R (R Z5853 u56 56) u120 120),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2414,Z7205,Z2414,Z2414⟩,(R Z3207 u94 94)⟩,⟨⟨Z927,Z5064,Z927,Z927⟩,⟨Z1797,(R Z6264 u104 104),Z1797,Z1797⟩,⟨Z2581,(R Z7540 u104 104),Z2581,Z2581⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3496,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z5096,Z985,Z985⟩,⟨(R u37 Z1875 37),Z6556,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2630,(R Z7743 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,⟨(R u71 Z1184 71),Z5192,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2143 u44 44),(R (R (R Z6785 u4 4) u68 68) u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z2817⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z5649 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),Z6907,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u8 Z795 8),Z4528,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1598 91),(R (R Z5972 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u44 44),Z7301,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,Z5117,Z1033,Z1033⟩,⟨(R u37 Z1907 37),(R Z6624 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2663,Z7785,Z2663,Z2663⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨Z1232,(R (R Z5359 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2163,(R (R Z6805 u4 4) u68 68),Z2163,Z2163⟩,Z2858⟩,⟨⟨Z686,Z4232,Z686,Z686⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨Z2348,Z6949,Z2348,Z2348⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z828 u72 72),Z4652,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1654 u94 94),(R (R Z6008 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2516 121),Z7385,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1106 30),Z5148,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1995 101),(R (R Z6727 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u91 Z555 91),Z3835,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1324 30),Z5442,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2253 108),(R (R Z6846 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z718 u94 94),Z4328,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1509 30),(R (R Z5812 u56 56) u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2382,(R Z7015 u104 104),Z2382,Z2382⟩,(R u30 Z3176 30)⟩,⟨⟨Z904,Z4728,Z904,Z904⟩,⟨Z1737,Z6056,Z1737,Z1737⟩,⟨Z2563,(R Z7466 u104 104),Z2563,Z2563⟩,Z3339⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3706,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨Z1133,(R (R Z5174 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u121 Z2102 121),(R (R Z6764 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2758⟩,⟨⟨(R Z612 u68 68),Z3881,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1381 91),(R (R Z5499 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R (R Z6870 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z759 71),Z4452,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1553,(R (R Z5863 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2431,Z7232,Z2431,Z2431⟩,Z3211⟩,⟨⟨Z932,(R (R Z5069 u56 56) u120 120),Z932,Z932⟩,⟨Z1813,(R Z6318 u104 104),Z1813,Z1813⟩,⟨Z2585,Z7643,Z2585,Z2585⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),Z5076,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,(R Z6372 u104 104),Z1821,Z1821⟩,⟨Z2590,Z7650,Z2590,Z2590⟩⟩,⟨⟨(R u8 Z373 8),Z3718,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1148,(R (R Z5179 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2122,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2122,Z2122⟩,(R Z2777 u56 56)⟩,⟨⟨Z642,Z3890,Z642,Z642⟩,⟨(R u91 Z1387 91),Z5508,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2275 108),(R (R Z6875 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z770 71),Z4472,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1571 27),(R (R Z5871 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,Z7260,Z2437,Z2437⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3539,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1011,Z5101,Z1011,Z1011⟩,⟨(R u37 Z1883 37),Z6578,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2645,Z7756,Z2645,Z2645⟩⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,⟨(R u71 Z1194 71),Z5256,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2150,(R (R Z6791 u4 4) u68 68),Z2150,Z2150⟩,(R Z2830 u56 56)⟩,⟨⟨Z675,Z4140,Z675,Z675⟩,⟨(R u91 Z1421 91),(R (R Z5683 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z6922,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z807,Z4552,Z807,Z807⟩,⟨(R u30 Z1622 30),(R (R Z5983 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u108 Z2467 108),(R Z7335 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u68 68),Z5129,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1912 37),Z6692,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2675,Z7795,Z2675,Z2675⟩⟩,⟨⟨Z511,Z3816,Z511,Z511⟩,⟨(R (R Z1252 u72 72) u120 120),Z5401,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2193 u44 44),(R (R Z6824 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u30 Z691 30),Z4276,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u85 Z1488 85),(R (R Z5749 u56 56) u120 120),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2354,(R Z6993 u104 104),Z2354,Z2354⟩,(R u121 Z3142 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4672,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6014 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2545,Z7432,Z2545,Z2545⟩,Z3309⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1111,Z5154,Z1111,Z1111⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6749 u4 4) u68 68),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z588 u44 44),Z3858,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1355 u94 94),Z5454,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2258 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨(R u30 Z1514 30),(R (R Z5839 u56 56) u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2394,Z7182,Z2394,Z2394⟩,Z3192⟩,⟨⟨Z911,Z4964,Z911,Z911⟩,⟨Z1762,Z6088,Z1762,Z1762⟩,⟨Z2571,Z7482,Z2571,Z2571⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3449,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R (R Z5084 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),Z6480,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2594,(R Z7662 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z417 1),Z3742,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1175 85),(R (R Z5183 u56 56) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2135,(R (R Z6776 u4 4) u68 68),Z2135,Z2135⟩,Z2797⟩,⟨⟨Z654,Z4076,Z654,Z654⟩,⟨(R u91 Z1391 91),(R (R Z5604 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),(R (R Z6879 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z784,(R (R Z4500 u56 56) u120 120),Z784,Z784⟩,⟨(R u91 Z1585 91),(R (R Z5956 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,(R Z7271 u104 104),Z2444,Z2444⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1015 u4 4),Z5108,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1895 101),Z6594,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2650,Z7767,Z2650,Z2650⟩⟩,⟨⟨Z485,Z3774,Z485,Z485⟩,⟨(R u8 Z1207 8),(R (R Z5303 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2156 108),(R (R Z6797 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2850⟩,⟨⟨(R u30 Z679 30),Z4164,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1425 91),(R (R Z5698 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6936,Z2329,Z2329⟩,Z3100⟩,⟨⟨Z815,Z4584,Z815,Z815⟩,⟨Z1641,(R (R Z5994 u4 4) u68 68),Z1641,Z1641⟩,⟨(R u108 Z2474 108),(R Z7362 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1072 85),Z5135,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1958,(R (R Z6717 u4 4) u68 68),Z1958,Z1958⟩,⟨Z2683,(R Z7809 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z531 27),Z3821,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5413 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2201 108),(R (R Z6828 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z702,Z4292,Z702,Z702⟩,⟨(R u30 Z1502 30),Z5774,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2371,(R Z7001 u104 104),Z2371,Z2371⟩,Z3155⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6019 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2553,Z7452,Z2553,Z2553⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3668,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1115 30),(R (R Z5161 u56 56) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2064,(R (R Z6755 u4 4) u68 68),Z2064,Z2064⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z592,Z3862,Z592,Z592⟩,⟨(R u27 Z1365 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2262 108),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z749 u7 7),Z4412,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u30 Z1518 30),(R (R Z5848 u56 56) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2404,(R Z7194 u104 104),Z2404,Z2404⟩,Z3201⟩,⟨⟨Z922,(R (R Z5053 u56 56) u120 120),Z922,Z922⟩,⟨Z1786,Z6212,Z1786,Z1786⟩,⟨Z2578,(R Z7523 u104 104),Z2578,Z2578⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z979 91),Z5089,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6548,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2623,Z7673,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z441 65),Z3747,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u71 Z1180 71),(R (R Z5189 u56 56) u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2139 u44 44),(R (R Z6781 u4 4) u68 68),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R Z2804 u102 102)⟩,⟨⟨(R Z666 u69 69),Z4096,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z5613 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R (R Z6883 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u8 Z791 8),Z4516,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1592 91),(R (R Z5969 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z7286,Z2451,Z2451⟩,Z3262⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z1026,Z5113,Z1026,Z1026⟩,⟨(R u101 Z1901 101),(R Z6616 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2657,(R Z7774 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z499,Z3784,Z499,Z499⟩,⟨(R u8 Z1218 8),(R (R Z5323 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2160,(R (R Z6802 u4 4) u68 68),Z2160,Z2160⟩,(R Z2855 u120 120)⟩,⟨⟨(R u30 Z683 30),Z4188,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1429 91),Z5705,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z6941,Z2341,Z2341⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z825 u72 72),Z4620,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1651,Z1651⟩,⟨(R u57 Z2490 57),(R Z7375 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5145,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2694 u120 120),(R Z7815 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3825,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5434,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),(R (R Z6843 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z710,Z4304,Z710,Z710⟩,⟨(R u30 Z1506 30),(R (R Z5783 u56 56) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2379 u102 102),(R Z7010 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3172⟩,⟨⟨Z896,(R (R Z4719 u56 56) u120 120),Z896,Z896⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨Z2558,Z7458,Z2558,Z2558⟩,Z3321⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3691,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u85 Z1127 85),(R (R Z5168 u56 56) u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2086,(R (R Z6761 u4 4) u68 68),Z2086,Z2086⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u108 Z604 108),Z3868,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),(R (R Z5469 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z755 71),Z4432,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u30 Z1524 30),(R (R Z5857 u56 56) u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2418,(R Z7207 u104 104),Z2418,Z2418⟩,(R Z3208 u94 94)⟩,⟨⟨Z929,Z5065,Z929,Z929⟩,⟨Z1799,Z6304,Z1799,Z1799⟩,⟨Z2582,(R Z7541 u104 104),Z2582,Z2582⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z5097,Z989,Z989⟩,⟨(R u37 Z1876 37),Z6560,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2639,(R Z7744 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5205,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u108 Z2144 108),(R (R Z6787 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2819⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R u27 Z1401 27),(R (R Z5659 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),(R Z6909 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3074⟩,⟨⟨(R u8 Z797 8),Z4532,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1606,(R (R Z5974 u4 4) u68 68),Z1606,Z1606⟩,⟨(R Z2461 u44 44),Z7303,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u68 68),Z5120,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1908 37),Z6660,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2667,Z7786,Z2667,Z2667⟩⟩,⟨⟨Z507,Z3810,Z507,Z507⟩,⟨Z1238,Z5361,Z1238,Z1238⟩,⟨Z2168,(R (R Z6819 u4 4) u68 68),Z2168,Z2168⟩,(R u57 Z2916 57)⟩,⟨⟨(R u30 Z687 30),(R (R Z4240 u56 56) u120 120),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1450 30),Z5737,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2350,(R Z6951 u104 104),Z2350,Z2350⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z829 u72 72),(R (R Z4657 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1655 u94 94),(R (R Z6009 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2525 121),Z7399,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z5149,Z1107,Z1107⟩,⟨(R u101 Z1996 101),(R (R Z6728 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u91 Z557 91),Z3839,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,Z5443,Z1331,Z1331⟩,⟨(R u108 Z2254 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z2946⟩,⟨⟨(R Z720 u94 94),Z4344,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1510 30),(R (R Z5813 u56 56) u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2385,Z7023,Z2385,Z2385⟩,(R u30 Z3177 30)⟩,⟨⟨Z905,Z4732,Z905,Z905⟩,⟨Z1752,Z6064,Z1752,Z1752⟩,⟨Z2564,(R Z7467 u104 104),Z2564,Z2564⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3707,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1134,Z5175,Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2771⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5502,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),(R (R Z6871 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z761 71),(R (R Z4456 u56 56) u120 120),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1554 27),(R (R Z5864 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2432,Z7233,Z2432,Z2432⟩,Z3219⟩,⟨⟨Z933,Z5071,Z933,Z933⟩,⟨Z1814,(R Z6320 u104 104),Z1814,Z1814⟩,⟨Z2586,(R Z7644 u104 104),Z2586,Z2586⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5081,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1824,Z6454,Z1824,Z1824⟩,⟨Z2591,(R Z7652 u104 104),Z2591,Z2591⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨Z1157,Z5180,Z1157,Z1157⟩,⟨Z2124,(R (R Z6773 u4 4) u68 68),Z2124,Z2124⟩,Z2778⟩,⟨⟨Z643,Z3891,Z643,Z643⟩,⟨(R u91 Z1388 91),Z5545,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6876 u4 4) u68 68),Z2276,Z2276⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z773,Z4480,Z773,Z773⟩,⟨(R u27 Z1572 27),(R (R Z5953 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,(R Z7266 u104 104),Z2438,Z2438⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1012 u4 4),Z5103,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1885 37),Z6580,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,Z7758,Z2646,Z2646⟩⟩,⟨⟨Z481,Z3760,Z481,Z481⟩,⟨Z1201,(R (R Z5294 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2152,(R (R Z6792 u4 4) u68 68),Z2152,Z2152⟩,(R Z2831 u56 56)⟩,⟨⟨Z676,Z4144,Z676,Z676⟩,⟨(R u91 Z1422 91),(R (R Z5689 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z6924 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3095 108)⟩,⟨⟨Z809,Z4556,Z809,Z809⟩,⟨Z1626,(R (R Z5984 u4 4) u68 68),Z1626,Z1626⟩,⟨(R u108 Z2468 108),Z7338,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u68 68),Z5131,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1913 37),(R (R Z6714 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2676,(R Z7803 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u27 Z518 27),Z3817,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5404 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2194 u44 44),(R (R Z6825 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z698,Z4280,Z698,Z698⟩,⟨(R u85 Z1493 85),Z5752,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2355,Z6995,Z2355,Z2355⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z866 65),(R (R Z4680 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6016 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2547,Z7449,Z2547,Z2547⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z272,Z3663,Z272,Z272⟩,⟨(R u30 Z1112 30),Z5155,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u8 Z2020 8),(R (R Z6750 u4 4) u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R u101 Z2729 101)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3859,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1356 u94 94),Z5455,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2259 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨(R u30 Z1515 30),Z5841,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2395,Z7183,Z2395,Z2395⟩,Z3195⟩,⟨⟨Z914,(R (R Z5038 u56 56) u120 120),Z914,Z914⟩,⟨(R Z1763 u102 102),Z6096,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2573,Z7502,Z2573,Z2573⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z5085,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,Z6536,Z1847,Z1847⟩,⟨Z2600,(R Z7663 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z429,Z3743,Z429,Z429⟩,⟨(R u85 Z1176 85),Z5184,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2136,(R (R Z6777 u4 4) u68 68),Z2136,Z2136⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨Z656,Z4080,Z656,Z656⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R (R Z6880 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u8 Z785 8),Z4504,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,Z7278,Z2445,Z2445⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z5109,Z1016,Z1016⟩,⟨(R u101 Z1896 101),(R Z6606 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2651,(R Z7770 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z488,Z3776,Z488,Z488⟩,⟨(R u8 Z1209 8),(R (R Z5308 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2157 108),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2852⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨(R u91 Z1426 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2335,Z6937,Z2335,Z2335⟩,Z3105⟩,⟨⟨Z819,Z4588,Z819,Z819⟩,⟨Z1642,(R (R Z5996 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2477,Z7365,Z2477,Z2477⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3632,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5137,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1959 37),(R (R Z6719 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2687,(R Z7810 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u27 Z532 27),Z3822,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5414 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z704,(R (R Z4297 u56 56) u120 120),Z704,Z704⟩,⟨(R u30 Z1503 30),(R (R Z5775 u56 56) u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2374,Z7003,Z2374,Z2374⟩,Z3158⟩,⟨⟨Z887,(R (R Z4712 u56 56) u120 120),Z887,Z887⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6020 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2554,(R Z7453 u104 104),Z2554,Z2554⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3670,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1122 85),Z5162,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2067 57),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u108 Z595 108),Z3863,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1371 27),Z5462,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2263 108),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z751,Z4420,Z751,Z751⟩,⟨(R u30 Z1519 30),(R (R Z5849 u56 56) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2406,Z7196,Z2406,Z2406⟩,Z3205⟩,⟨⟨Z924,Z5059,Z924,Z924⟩,⟨Z1787,Z6228,Z1787,Z1787⟩,⟨Z2579,(R Z7531 u104 104),Z2579,Z2579⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5092,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1873 37),Z6552,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2626,Z7680,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,Z5190,Z1181,Z1181⟩,⟨(R Z2140 u44 44),(R (R Z6783 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨(R Z668 u69 69),Z4104,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2299,Z6901,Z2299,Z2299⟩,Z3052⟩,⟨⟨(R u8 Z792 8),Z4520,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1596 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,Z7297,Z2455,Z2455⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,Z5114,Z1028,Z1028⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6618 u104 104),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2661,Z7782,Z2661,Z2661⟩⟩,⟨⟨Z501,Z3794,Z501,Z501⟩,⟨(R Z1223 u56 56),Z5347,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2161,(R (R Z6803 u4 4) u68 68),Z2161,Z2161⟩,(R Z2856 u120 120)⟩,⟨⟨Z684,Z4192,Z684,Z684⟩,⟨(R u91 Z1430 91),Z5711,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z6942,Z2342,Z2342⟩,(R u57 Z3112 57)⟩,⟨⟨Z826,(R (R Z4636 u56 56) u120 120),Z826,Z826⟩,⟨Z1652,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1652,Z1652⟩,⟨(R u57 Z2493 57),(R Z7376 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3639,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5146,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R (R Z6725 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2695 u120 120),Z7836,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3830,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R u108 Z2251 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z712,Z4312,Z712,Z712⟩,⟨(R u30 Z1507 30),(R (R Z5785 u56 56) u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2380 u102 102),(R Z7011 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u30 Z3173 30)⟩,⟨⟨Z898,(R (R Z4720 u56 56) u120 120),Z898,Z898⟩,⟨Z1735,Z6040,Z1735,Z1735⟩,⟨Z2559,(R Z7462 u104 104),Z2559,Z2559⟩,Z3326⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3692,(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u85 Z1128 85),Z5171,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),(R (R Z6762 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u108 Z607 108),Z3875,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),(R (R Z5490 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z757,Z4444,Z757,Z757⟩,⟨(R u30 Z1525 30),(R (R Z5858 u56 56) u120 120),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2429,Z7228,Z2429,Z2429⟩,(R Z3209 u94 94)⟩,⟨⟨Z930,Z5066,Z930,Z930⟩,⟨Z1801,Z6312,Z1801,Z1801⟩,⟨Z2583,(R Z7544 u104 104),Z2583,Z2583⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R (R Z5098 u56 56) u120 120),Z993,Z993⟩,⟨(R u37 Z1879 37),Z6564,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2641,(R Z7745 u104 104),Z2641,Z2641⟩⟩,⟨⟨Z471,Z3755,Z471,Z471⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5209,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z2145 108),(R (R Z6788 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2824⟩,⟨⟨Z672,Z4120,Z672,Z672⟩,⟨(R u27 Z1402 27),Z5661,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),Z6911,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3075 u44 44)⟩,⟨⟨Z800,(R (R Z4540 u56 56) u120 120),Z800,Z800⟩,⟨(R u30 Z1608 30),(R (R Z5976 u4 4) u68 68),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u108 Z2462 108),Z7304,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,(R (R Z5123 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u37 Z1909 37),Z6664,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2668 u56 56),Z7788,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z508,Z3811,Z508,Z508⟩,⟨(R Z1249 u120 120),Z5376,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2170,(R (R Z6820 u4 4) u68 68),Z2170,Z2170⟩,(R u57 Z2917 57)⟩,⟨⟨(R u30 Z688 30),Z4256,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1457 30),(R (R Z5743 u56 56) u120 120),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2351,Z6956,Z2351,Z2351⟩,(R u121 Z3136 121)⟩,⟨⟨Z830,(R (R Z4660 u56 56) u120 120),Z830,Z830⟩,⟨(R Z1656 u94 94),(R (R Z6010 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2529 121),(R Z7403 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5150,Z1108,Z1108⟩,⟨(R u101 (R u71 Z1997 71) 101),(R (R Z6729 u4 4) u68 68),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2700⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,⟨Z1347,(R (R Z5450 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 Z2255 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z721 u94 94),Z4348,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1511 30),(R (R Z5819 u56 56) u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2388,Z7030,Z2388,Z2388⟩,(R u30 Z3178 30)⟩,⟨⟨Z906,Z4914,Z906,Z906⟩,⟨(R Z1759 u102 102),(R Z6070 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2567,Z7474,Z2567,Z2567⟩,Z3372⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3708,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1137,Z5176,Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R (R Z6767 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2774 u56 56)⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨(R u91 Z1383 91),(R (R Z5503 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z764 71),Z4460,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1558 27),(R (R Z5865 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2433,(R Z7249 u104 104),Z2433,Z2433⟩,Z3231⟩,⟨⟨Z934,Z5072,Z934,Z934⟩,⟨Z1817,Z6328,Z1817,Z1817⟩,⟨Z2587,Z7646,Z2587,Z2587⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z5082,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1830,Z6456,Z1830,Z1830⟩,⟨Z2592,Z7656,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z411 1),Z3724,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5181,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z2126,(R (R Z6774 u4 4) u68 68),Z2126,Z2126⟩,(R Z2779 u56 56)⟩,⟨⟨Z644,Z4056,Z644,Z644⟩,⟨(R u91 Z1389 91),Z5587,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),(R (R Z6877 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z777,Z4488,Z777,Z777⟩,⟨(R u91 Z1580 91),(R (R Z5954 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,(R Z7267 u104 104),Z2439,Z2439⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1013 u4 4),Z5106,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1888 37),Z6590,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2647,Z7762,Z2647,Z2647⟩⟩,⟨⟨Z482,Z3762,Z482,Z482⟩,⟨Z1202,Z5297,Z1202,Z1202⟩,⟨(R u108 Z2154 108),(R (R Z6794 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2845⟩,⟨⟨(R u30 Z677 30),Z4148,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1423 91),Z5691,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6926,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u108 Z3097 108)⟩,⟨⟨Z810,Z4564,Z810,Z810⟩,⟨Z1631,(R (R Z5990 u4 4) u68 68),Z1631,Z1631⟩,⟨Z2471,(R Z7354 u104 104),Z2471,Z2471⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1069 85),Z5132,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1914 37),(R (R Z6715 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2677,(R Z7806 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u27 Z522 27),Z3818,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5408 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z6826 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z699,Z4284,Z699,Z699⟩,⟨(R Z1496 u94 94),Z5769,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2361,Z6997,Z2361,Z2361⟩,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4688,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6017 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2548,Z7450,Z2548,Z2548⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3665,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u30 Z1113 30),Z5156,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u8 Z2029 8),(R (R Z6752 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u101 Z2732 101)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3860,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1358 u94 94),Z5457,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2260 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z737,Z4404,Z737,Z737⟩,⟨(R u30 Z1516 30),(R (R Z5843 u56 56) u120 120),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2401,Z7190,Z2401,Z2401⟩,Z3196⟩,⟨⟨Z918,Z5041,Z918,Z918⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨Z2574,(R Z7504 u104 104),Z2574,Z2574⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z5086,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1852 108),(R Z6538 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2606,(R Z7665 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z434 65),Z3745,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R (R Z5187 u56 56) u120 120),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2137,(R (R Z6778 u4 4) u68 68),Z2137,Z2137⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨Z660,Z4084,Z660,Z660⟩,⟨Z1394,Z5611,Z1394,Z1394⟩,⟨(R u37 Z2287 37),(R (R Z6881 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u8 Z786 8),Z4508,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,Z7279,Z2449,Z2449⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,(R (R Z5111 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R Z6608 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2655,(R Z7771 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z497,Z3780,Z497,Z497⟩,⟨(R u8 Z1213 8),(R (R Z5309 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2158 108),(R (R Z6800 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u30 Z681 30),(R (R Z4175 u56 56) u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1427 91),(R (R Z5703 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,(R Z6938 u104 104),Z2336,Z2336⟩,(R u57 Z3106 57)⟩,⟨⟨Z822,Z4600,Z822,Z822⟩,⟨Z1649,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1649,Z1649⟩,⟨(R u108 Z2480 108),(R Z7371 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5139,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1960 37),(R (R Z6721 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2688,(R Z7811 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z544 91),Z3823,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5431,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z706,(R (R Z4299 u56 56) u120 120),Z706,Z706⟩,⟨(R u30 Z1504 30),Z5776,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2376 u102 102),Z7004,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u30 Z3167 30)⟩,⟨⟨Z892,(R (R Z4713 u56 56) u120 120),Z892,Z892⟩,⟨Z1712,(R (R Z6022 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2556,Z7455,Z2556,Z2556⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3689,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1124 85),Z5163,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2070 57),(R (R Z6758 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u108 Z598 108),Z3864,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1374 27),Z5463,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2264 108),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z752 71),Z4424,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u30 Z1520 30),Z5850,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2407,Z7198,Z2407,Z2407⟩,(R Z3206 u94 94)⟩,⟨⟨Z926,Z5061,Z926,Z926⟩,⟨Z1788,(R Z6262 u104 104),Z1788,Z1788⟩,⟨Z2580,Z7536,Z2580,Z2580⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z5093,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1874 37),Z6554,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2627,(R Z7742 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u65 Z450 65),Z3750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u71 Z1182 71),Z5191,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2141 u44 44),(R (R Z6784 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z2806⟩,⟨⟨(R Z669 u69 69),(R (R Z4108 u56 56) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),Z5637,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),Z6902,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3063⟩,⟨⟨(R u8 Z794 8),Z4524,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1597 91),(R (R Z5971 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2458 u44 44),(R Z7299 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5116,Z1030,Z1030⟩,⟨(R u37 Z1906 37),(R Z6622 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2662,Z7784,Z2662,Z2662⟩⟩,⟨⟨Z504,Z3795,Z504,Z504⟩,⟨Z1229,(R (R Z5348 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2162,(R (R Z6804 u4 4) u68 68),Z2162,Z2162⟩,(R Z2857 u120 120)⟩,⟨⟨(R u30 Z685 30),Z4212,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1446,(R (R Z5734 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2345,Z6944,Z2345,Z2345⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z827 u72 72),Z4640,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1653 u94 94),(R (R Z6006 u4 4) u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2511,Z7384,Z2511,Z2511⟩,Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨(R u37 Z1972 37),(R (R Z6726 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2696 u120 120),Z7837,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3833,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨(R u108 Z2252 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z715,Z4320,Z715,Z715⟩,⟨(R u30 Z1508 30),(R (R Z5803 u56 56) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2381 u102 102),(R Z7014 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u30 Z3174 30)⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨Z1736,Z6044,Z1736,Z1736⟩,⟨Z2560,(R Z7463 u104 104),Z2560,Z2560⟩,Z3337⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3694,(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨(R u85 Z1131 85),Z5172,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2096 121),(R (R Z6763 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2753⟩,⟨⟨(R u108 Z610 108),Z3880,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z5493,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u71 Z758 71),Z4448,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u30 Z1526 30),(R (R Z5859 u56 56) u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2430,(R Z7230 u104 104),Z2430,Z2430⟩,(R Z3210 u94 94)⟩,⟨⟨Z931,Z5067,Z931,Z931⟩,⟨Z1812,Z6316,Z1812,Z1812⟩,⟨Z2584,Z7562,Z2584,Z2584⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z5099,Z1002,Z1002⟩,⟨(R u37 Z1880 37),(R Z6570 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2642,(R Z7747 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5221,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z2147 108),(R (R Z6789 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z2827 u56 56)⟩,⟨⟨Z673,Z4128,Z673,Z673⟩,⟨(R u27 Z1403 27),(R (R Z5668 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6913,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3076 u44 44)⟩,⟨⟨Z804,Z4544,Z804,Z804⟩,⟨(R u30 Z1620 30),(R (R Z5981 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2464,(R Z7312 u104 104),Z2464,Z2464⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u68 68),Z5126,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1910 37),Z6668,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2670 u56 56),Z7789,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z509,Z3813,Z509,Z509⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5378 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2181,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2181,Z2181⟩,(R u57 Z2929 57)⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨(R Z1473 u21 21),(R (R Z5747 u56 56) u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2352,Z6972,Z2352,Z2352⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z840 1),Z4664,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1658 u94 94),(R (R Z6011 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2537,Z7424,Z2537,Z2537⟩,Z3303⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3649,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1109 30),Z5151,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1998 101),(R (R Z6730 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u37 Z2703 37)⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,⟨Z1353,Z5452,Z1353,Z1353⟩,⟨(R u108 Z2256 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z722 u94 94),Z4352,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1512 30),(R (R Z5824 u56 56) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2389,Z7178,Z2389,Z2389⟩,Z3186⟩,⟨⟨Z908,(R (R Z4948 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1760 u102 102),(R Z6072 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2568,Z7475,Z2568,Z2568⟩,Z3373⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3713,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1140,Z5177,Z1140,Z1140⟩,⟨Z2112,(R (R Z6769 u4 4) u68 68),Z2112,Z2112⟩,(R Z2775 u56 56)⟩,⟨⟨Z639,Z3887,Z639,Z639⟩,⟨(R u91 Z1384 91),(R (R Z5504 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2273 108),(R (R Z6873 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z765 71),Z4464,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1560 27),(R (R Z5869 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z7252,Z2434,Z2434⟩,Z3233⟩,⟨⟨Z935,Z5073,Z935,Z935⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,⟨Z2588,Z7648,Z2588,Z2588⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30151 ok30151)
