import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 954848892573876252) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821735768159698950) (lf 7231916387398939181068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129722712165)) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 62126769446959) (lf 6420178592157042720796) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 7231970434992514236436) (lf 121510330671253) (lf 121510330671253)) (lf 8389566549)) (node (node (lf 7822230218758660702340) (lf 1008913529518686238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 783718701655769128) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1933420) (lf 1826911) (lf 1826911)) (lf 141304224719037)) (node (node (lf 103914386137229) (lf 1144021520219095098) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 1135030259722092640) (lf 4362592287) (lf 4362592287)) (node (lf 13208364209366475784230) (lf 9445777908613570691140) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 1157564758855778496))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 963864887921655852) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012103) (lf 130851279847436) (lf 15638012103) (lf 15638012103)) (lf 138554371817644)) (node (node (lf 9961593097067773902854) (lf 107215269789760) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390276241) (lf 9150359765465805717532) (lf 97318390276241) (lf 97318390276241)) (node (lf 122060220809414) (lf 9445723839029763080212) (lf 122060220809414) (lf 122060220809414)) (lf 2039929)) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1035920280788975656) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 103365904662576) (lf 140202699612319) (lf 140202699612319)) (lf 14093889002893577404510)) (node (node (lf 122606218043535) (lf 109964249923656) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 8117197971152999383048) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 127558247841886) (lf 66528037642343) (lf 66528037642343)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3408231) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 1135012668878323776) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 1163278) (lf 6375989319) (lf 6375989319)) (lf 139654017663150)) (node (node (lf 9731940489) (lf 878307490654584856) (lf 9731940489) (lf 9731940489)) (node (lf 12685058197) (lf 9297996768450533867548) (lf 12685058197) (lf 12685058197)) (node (lf 14967070931) (lf 129752707727386) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 50029859676187) (lf 1135014320024813612) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810925) (lf 7379562416274619760686) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 140749300564016) (lf 15504023779) (lf 15504023779)) (lf 70927023841377)) (node (node (lf 15369412741) (lf 1135024766928781398) (lf 15369412741) (lf 15369412741)) (node (lf 141300197695665) (lf 8117450172732132589576) (lf 141300197695665) (lf 141300197695665)) (lf 108807751488355205487591464) (lf 3391779))) (node (node (node (lf 9740205152083657170950) (lf 3391859) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403519221927) (lf 1135043455203901560) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 8707908115977032499214) (lf 14295916691) (lf 14295916691)) (lf 1007733)) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 130854501072956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492541)) (node (node (lf 33537051025429) (lf 954870335466537012) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557073053) (lf 9372062987713613070400) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789637) (lf 140750105870396) (lf 15369789637) (lf 15369789637)) (lf 70926620958785)) (node (node (lf 15503515783) (lf 136352529055856) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910847266882) (lf 9445399575458545303564) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1925227) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1116978479159509020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575462789314) (lf 103363488743436) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727060930605)) (node (node (lf 1206980094170578948) (lf 3383707) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446953) (lf 9150296715071022415900) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 107762072190996) (lf 990909030104334484) (lf 990909030104334484)) (lf 7852433461)) (node (node (lf 5838675991) (lf 1116999920575774750) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 7379562412976084877352) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 127558113624156) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527069)) (node (node (lf 846763051944411276) (lf 1008913531800387648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 122059079008326) (lf 131407143526599) (lf 131407143526599)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 1135001673762045996) (lf 12685025453) (lf 12685025453)) (node (lf 13490495625) (lf 8707854071681992327180) (lf 13490495625) (lf 13490495625)) (lf 69826572574823)) (node (node (lf 96216999387271) (lf 123158389719136) (lf 96216999387271) (lf 96216999387271)) (node (lf 864788446912544936) (lf 8264925057125391384604) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 999917328870719638) (lf 1261594) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988130267192)) (node (node (lf 10330428896601853558792) (lf 1135014319756378152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 1144006672785473576) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621446814) (lf 8560172052492199690288) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985967)) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 103363220307976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500754985) (lf 129757942218856) (lf 66527500754985) (lf 66527500754985)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 1135023663994601556) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 129751902421006) (lf 6375989263) (lf 6375989263)) (lf 62129856946225)) (node (node (lf 1812111379) (lf 1026927927625547800) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 9150449837458353291292) (lf 516153) (lf 516153)) (node (lf 16846119067) (lf 1441840) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 102815008792731) (lf 878307492130979886) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187765) (lf 9298059838636526469184) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8560289146082511536176) (lf 1876069) (lf 1876069)) (lf 70927023808577)) (node (node (lf 125356406538372) (lf 1117015865977405536) (lf 125356406538372) (lf 125356406538372)) (node (lf 1153027620231151792) (lf 122054918258696) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 136904835915977) (lf 3424553))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819226767) (lf 7084360455804573614104) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 8559982885914686996500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007267)) (node (node (lf 99516339626131) (lf 107212853608476) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 122058944790596) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658288700)) (node (node (lf 51131384569883) (lf 1035935128759353396) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 1026930673720262728) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 8707755023276515573828) (lf 134705812644037) (lf 134705812644037)) (lf 141304359002305)) (node (node (lf 57727649128457) (lf 1144050657881211000) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 8117261023746805940236) (lf 125908377215173) (lf 125908377215173)) (lf 7449960547) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 15772115119) (lf 774711504548495400) (lf 15772115119) (lf 15772115119)) (node (lf 1646665) (lf 8191237151226128269324) (lf 1646665) (lf 1646665)) (lf 13429788193594314407980)) (node (node (lf 95118293082253) (lf 13087145995) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124835161333661736) (lf 7822176177757792567324) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1098999269653250196) (lf 108861583835156) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712114357)) (node (node (lf 10268893319) (lf 878297596123529256) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364863002) (lf 8412616109902717845544) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 123710025195735) (lf 127558247841886) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345131228)) (node (node (lf 990895282651824268) (lf 1116999922857476160) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575611) (lf 1117019159479058534) (lf 12953575611) (lf 12953575611)) (node (lf 1044962122311188646) (lf 140750776959046) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178761))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 1417357) (lf 954862086713409588) (lf 1417357) (lf 1417357)) (node (lf 745551) (lf 9445732841830971326476) (lf 745551) (lf 745551)) (lf 110621361578709332567834670)) (node (node (lf 95668115996815) (lf 136352529252472) (lf 95668115996815) (lf 95668115996815)) (node (lf 1482805) (lf 9150368772665060474908) (lf 1482805) (lf 1482805)) (node (lf 6376087635) (lf 96767358402586) (lf 6376087635) (lf 6376087635)) (lf 141303956185273)) (node (node (lf 828746454143238280) (lf 878304193461829676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064438813) (lf 864785693971841068) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088922204) (lf 108863462883376) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1153061709118554334)) (node (node (lf 159435763007523) (lf 116561319690324) (lf 159435763007523) (lf 159435763007523)) (node (lf 11806492703664705568816) (lf 127552476479496) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129454227497) (lf 8781695135152958406748) (lf 62129454227497) (lf 62129454227497)) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 1144037460319125600) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034024080) (lf 8117450176030667472910) (lf 15034024080) (lf 15034024080)) (lf 70926084186217)) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 1396149973103722518) (lf 954848890426392604) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718605853) (lf 129754184122416) (lf 68725718605853) (lf 68725718605853)) (lf 17114816747)) (node (node (lf 120409073901723) (lf 1026927929101942830) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665309) (lf 9298167925027583557696) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328745918533) (lf 8560172059089269456956) (lf 64328745918533) (lf 64328745918533)) (lf 70926889590897)) (node (node (lf 3154452519) (lf 125357412712548) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 8781713103371979554824) (lf 565315) (lf 565315)) (lf 136904835899561) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 9298023787849274884120) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 107762072190996) (lf 64327672045637) (lf 64327672045637)) (lf 1859795)) (node (node (lf 99516339658901) (lf 878294296917508126) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 1116978477548830748) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 140750642741316) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768237)) (node (node (lf 51131384569869) (lf 1144021519816441908) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697964) (lf 1117002666804641864) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443613413) (lf 129755526299716) (lf 16443613413) (lf 16443613413)) (lf 141304224751841)) (node (node (lf 11879653543) (lf 954846693550620696) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 107761535320076) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16846266603) (lf 3391803)))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 15704998060) (lf 1116985076229275688) (lf 15704998060) (lf 15704998060)) (node (lf 57729259970569) (lf 120955675049996) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639725)) (node (node (lf 94568470151309) (lf 107213927612460) (lf 94568470151309) (lf 94568470151309)) (node (lf 106114751783081) (lf 756690506821730332) (lf 106114751783081) (lf 106114751783081)) (node (lf 1540278906820018198) (lf 129752305074196) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16443547861)) (node (node (lf 10671546503) (lf 900827139132686376) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 954855487496159272) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 140753058660456) (lf 123710025162911) (lf 123710025162911)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 1144052852273938544) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243941) (lf 122060555403356) (lf 62129454243941) (lf 62129454243941)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 954868683783176256) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 84671925010446) (lf 1794243) (lf 1794243)) (lf 140203773485231)) (node (node (lf 97316511015049) (lf 878294296514854936) (lf 97316511015049) (lf 97316511015049)) (node (lf 1387172460663054356) (lf 7084387479601361141788) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14967087323) (lf 8117450182627737239578) (lf 14967087323) (lf 14967087323)) (lf 136905574121656)) (node (node (lf 101165338640520) (lf 1008913530458210348) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 1008900882047959084) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 122057602613296) (lf 17248821471) (lf 17248821471)) (lf 1148555359906676926)) (node (node (lf 15369412777) (lf 1008923977362178134) (lf 15369412777) (lf 15369412777)) (node (lf 141300197744817) (lf 96766150443016) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642313) (lf 8781713156148537688168) (lf 66528037642313) (lf 66528037642313)) (lf 3277083))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1117019161089736806) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 127552879132686) (lf 5839167571) (lf 5839167571)) (lf 13577380161132323242088)) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 8412724189696705167388) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 1540156) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 981886983818403986) (lf 1135014320159031342) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 1116998268758130752) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474425541) (lf 122058407919676) (lf 128108474425541) (lf 128108474425541)) (lf 70926889525313)) (node (node (lf 11745435815) (lf 126456924340326) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 81373255860236) (lf 1728707) (lf 1728707)) (lf 1117020816129425576) (lf 3375413))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 1143997876692451352) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 127553281785876) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109)) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329564) (lf 130855172161606) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 1026927929907249210) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808193998979228) (lf 9372062992111659581512) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 8707854102468317904964) (lf 1892455) (lf 1892455)) (lf 1157564759124410592)) (node (node (lf 12416589993) (lf 783712106733486108) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 122055186694156) (lf 56630687899719) (lf 56630687899719)) (lf 1958123) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 15637749897) (lf 1008892088102420508) (lf 15637749897) (lf 15637749897)) (node (lf 127008023060679) (lf 96766418878476) (lf 127008023060679) (lf 127008023060679)) (lf 68726792478821)) (node (node (lf 122891) (lf 3441021) (lf 122891) (lf 122891)) (node (lf 35737416605737) (lf 7895918118056491204636) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 103364025614356) (lf 134705007206549) (lf 134705007206549)) (lf 8389566517)) (node (node (lf 7822230220957683957892) (lf 1026927928028200990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 7084360464600666636328) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1949806) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653533)) (node (node (lf 121506572181645) (lf 900827140743299136) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 1144037459111051360) (lf 8523358271) (lf 8523358271)) (node (lf 128108608643271) (lf 8781713136357328388164) (lf 128108608643271) (lf 128108608643271)) (lf 1157563659344150720))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 1008900884195442732) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 140746884644876) (lf 13490512009) (lf 13490512009)) (lf 1135037413930598572)) (node (node (lf 9961593105863866925062) (lf 109964250185800) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751766673) (lf 7084333436405832597532) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060220809366) (lf 8560289130689348747284) (lf 122060220809366) (lf 122060220809366)) (lf 1693423836756607080)) (node (node (lf 13745439023113) (lf 1035935127954047016) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 9150620980841263448104) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621479638) (lf 7305793455477668479024) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093889002893577404478)) (node (node (lf 122608365592719) (lf 1117002671837872200) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 78074452492296) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243913) (lf 129757271130206) (lf 62129454243913) (lf 62129454243913)) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3424615) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 1144019868133081152) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 120955809267726) (lf 7449731143) (lf 7449731143)) (lf 139654017630382)) (node (node (lf 11879456909) (lf 900827138058944536) (lf 11879456909) (lf 11879456909)) (node (lf 16443220149) (lf 7822284264148849655836) (lf 16443220149) (lf 16443220149)) (node (lf 16846151899) (lf 8707908122574102265882) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 85232590831888008332066826) (lf 1144021519279570988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810909) (lf 900815590502498350) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772459235) (lf 8560280138883256778800) (lf 15772459235) (lf 15772459235)) (lf 70927023841345)) (node (node (lf 98967590600836) (lf 1144031966183538774) (lf 98967590600836) (lf 98967590600836)) (node (lf 869299194305118384) (lf 8191237149027105013768) (lf 869299194305118384) (lf 869299194305118384)) (lf 136904835916005) (lf 3457315))) (node (node (node (lf 9740205152083657170948) (lf 3473779) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458762415) (lf 1144050654458658936) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 84672327663636) (lf 14698602707) (lf 14698602707)) (lf 1007715)) (node (node (lf 46732801187861) (lf 1008913529384468508) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 108864805060676) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889361469)) (node (node (lf 51129237069845) (lf 963877534721294388) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472877) (lf 9372081002112122585152) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081112293) (lf 8560280145480326545468) (lf 134706081112293) (lf 134706081112293)) (lf 70926084087873)) (node (node (lf 1035923583082487942) (lf 138551552344176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953868501719538221060) (lf 84671790792716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7449976939) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 12550791341) (lf 1134992877669023772) (lf 12550791341) (lf 12550791341)) (node (lf 963880284776317062) (lf 8117414146134136815628) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792429613)) (node (node (lf 1206988890263601156) (lf 3441023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 9371657643955939688476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 8117450179329202356244) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980582645)) (node (node (lf 5838725143) (lf 1135014319085289502) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 864783494948585512) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 129757136912476) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527037)) (node (node (lf 990878240020267148) (lf 1026927930309902400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 1035953266137808996) (lf 4228243487) (lf 4228243487)) (node (lf 131407143297191) (lf 127556637229126) (lf 131407143297191) (lf 131407143297191)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3162463) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 1144008873016803372) (lf 11879686285) (lf 11879686285)) (node (lf 128106595131529) (lf 9445723834631716569100) (lf 128106595131529) (lf 128106595131529)) (lf 62129856897071)) (node (node (lf 96217938927759) (lf 125357412974692) (lf 96217938927759) (lf 96217938927759)) (node (lf 797232803100295312) (lf 8412499009715336232988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1794139) (lf 120956614574106) (lf 1794139) (lf 1794139)) (lf 1693423836756508728)) (node (node (lf 1261038683667218440) (lf 1144021519011135528) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504365) (lf 9298275998224501112872) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530088606) (lf 8707746005082144538672) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358985951)) (node (node (lf 999903581552459918) (lf 1008922877850550356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96718788228421268288241712) (lf 107761266884616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273269289) (lf 130857453863016) (lf 57731273269289) (lf 57731273269289)) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 1144030863249358932) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 130851414065166) (lf 7449731087) (lf 7449731087)) (lf 70926084202601)) (node (node (lf 1812127763) (lf 107212585173016) (lf 1812127763) (lf 1812127763)) (node (lf 466983) (lf 9298023790048298139676) (lf 466983) (lf 466983)) (node (lf 9224371956933029675162) (lf 120958090969136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 120409073885339) (lf 900827139535339566) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187757) (lf 9371846814931498893376) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731139264581) (lf 8781695110963702595632) (lf 57731139264581) (lf 57731139264581)) (lf 70927023743073)) (node (node (lf 125356406571140) (lf 1135030264486920288) (lf 125356406571140) (lf 125356406571140)) (node (lf 1153027620231119024) (lf 127552476479496) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136904835915945) (lf 3457321))) (node (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583343) (lf 9150395792063801491480) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9445426601454356086804) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 117108525670547) (lf 1116999920441557020) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 9371972895929856196636) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 127556503011396) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672121417788)) (node (node (lf 33537050976269) (lf 107214464221236) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 9150611991234194735176) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443580645) (lf 120959433146436) (lf 16443580645) (lf 16443580645)) (lf 141304358969569)) (node (node (lf 10920940896786848227366) (lf 1144052856904466556) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117111478853765) (lf 9445426597056309575692) (lf 117111478853765) (lf 117111478853765)) (lf 8255299691) (lf 3506487)))) (node (node (node (node (lf 106662426886276) (lf 3227975) (lf 106662426886276) (lf 106662426886276)) (node (lf 12483674284) (lf 1026913083681701928) (lf 12483674284) (lf 12483674284)) (node (lf 57729259987013) (lf 8560172032700990390284) (lf 57729259987013) (lf 57729259987013)) (lf 13429788191944845590572)) (node (node (lf 774704907479523460) (lf 107212853870620) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318524526761) (lf 8264898035527627112476) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 120956211920916) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 14429659287) (lf 878300894658461736) (lf 14429659287) (lf 14429659287)) (node (lf 12819341499) (lf 8486403086197690269736) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862875) (lf 129757271130206) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1144040757645934694) (lf 12953575599) (lf 12953575599)) (node (lf 1071984270166769830) (lf 8560289158177139441734) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 1941677) (lf 1135006071808557108) (lf 1941677) (lf 1941677)) (node (lf 647179) (lf 9445777877827245113356) (lf 647179) (lf 647179)) (lf 110620845065368920025317422)) (node (node (lf 95668115988614) (lf 138551552508028) (lf 95668115988614) (lf 95668115988614)) (node (lf 1387141674337476628) (lf 9297942725255005323292) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8255168603) (lf 7231970438291049119770) (lf 8255168603) (lf 8255168603)) (lf 140754200461544)) (node (node (lf 84122707067016) (lf 878307491996762156) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337444088922204) (lf 8117459201921619902512) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1153061709118554302)) (node (node (lf 12148121769) (lf 1117009268907638868) (lf 12148121769) (lf 12148121769)) (node (lf 11806492703664571351088) (lf 129751499767816) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 66527500738633) (lf 8781713149551467921500) (lf 66527500738633) (lf 66527500738633)) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 125353990160484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1638544) (lf 8117459183229922230286) (lf 1638544) (lf 1638544)) (lf 62129722695729)) (node (node (lf 10403111059) (lf 878294296783290396) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 9150539909450900865052) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 130853695766576) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 837756402579759250) (lf 1035935128356700206) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021045) (lf 9371954901322555981888) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 9445615774628938547260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70926889590881)) (node (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 7231763265011608305676) (lf 581699) (lf 581699)) (lf 128108474212521) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 9371810764144247308312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 108861583835156) (lf 51132995510293) (lf 51132995510293)) (lf 137455329886418)) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 1134992876326748188) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 1622086) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768221)) (node (node (lf 10478164998020038606868) (lf 878307492936286266) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808194401697948) (lf 1135017065582559304) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676933) (lf 130855037943876) (lf 15906676933) (lf 15906676933)) (lf 141304224751809)) (node (node (lf 11342766217) (lf 711654512695427100) (lf 11342766217) (lf 11342766217)) (node (lf 1026937276495052932) (lf 108861046964236) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941739) (lf 3440955)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 15704998062) (lf 1134999474738790440) (lf 15704998062) (lf 15704998062)) (node (lf 13490512069) (lf 122055186694156) (lf 13490512069) (lf 13490512069)) (lf 139104127590573)) (node (node (lf 94568470126724) (lf 107214061830190) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524493969) (lf 9150341751067296202780) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976631495) (lf 130851816718356) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829)) (node (node (lf 14429708439) (lf 954870334661230632) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 8486529186987256873000) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862815) (lf 130857722298476) (lf 140202833862815) (lf 140202833862815)) (lf 9445872510601273245884)) (node (node (lf 87421577519247) (lf 1008916280780783688) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 127558113624156) (lf 66527500755045) (lf 66527500755045)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (node (lf 12685025453) (lf 1008911879311720512) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 8117261024846317568014) (lf 1925315) (lf 1925315)) (lf 140203773452463)) (node (node (lf 9731956873) (lf 878296495538143256) (lf 9731956873) (lf 9731956873)) (node (lf 12685090997) (lf 8264979100320919928860) (lf 12685090997) (lf 12685090997)) (node (lf 14832853203) (lf 108861986488346) (lf 14832853203) (lf 14832853203)) (lf 140754200363192)) (node (node (lf 101165338624136) (lf 1026927928967725100) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723839311925) (lf 1116987273641852972) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 127555160834096) (lf 17248821469) (lf 17248821469)) (lf 2105473)) (node (node (lf 15369314437) (lf 1026938375871692886) (lf 15369314437) (lf 15369314437)) (node (lf 106115557171377) (lf 7231970428395444469768) (lf 106115557171377) (lf 106115557171377)) (lf 66528037642281) (lf 3326235))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 136349106503792) (lf 11879702671) (lf 11879702671)) (node (lf 6107603027) (lf 8560280120191559106574) (lf 6107603027) (lf 6107603027)) (lf 111225898279995991999184944)) (node (node (lf 46730922074131) (lf 878307490923020316) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564823) (lf 8486511165991677591580) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 120958896275516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 981886983952621714) (lf 878304193998700596) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138605) (lf 1135012667536048192) (lf 106115557138605) (lf 106115557138605)) (node (lf 15638241507) (lf 127555966140476) (lf 15638241507) (lf 15638241507)) (lf 70926889394241)) (node (node (lf 15503532199) (lf 1117019164512288870) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (lf 1049465172316979368) (lf 3391797))) (node (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688749) (lf 9298275989428408090648) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785941) (lf 129752305074196) (lf 121510330785941) (lf 121510330785941)) (lf 8121131093)) (node (node (lf 6641530511650192507012) (lf 900827138461597726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520860) (lf 1802332) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067049149)) (node (node (lf 103914386186381) (lf 107214866874426) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 9372081006510169096264) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 8560289157077627813956) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410560)) (node (node (lf 11879653513) (lf 810733704497758236) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 127552744914956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1925347) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 1026906486611935260) (lf 128104984289417) (lf 128104984289417)) (node (lf 127007083520135) (lf 8117360102938608271372) (lf 127007083520135) (lf 127007083520135)) (lf 68727060930661)) (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 8264852999531353325596) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704470204565) (lf 8117414150532183326740) (lf 134704470204565) (lf 134704470204565)) (lf 7852564565)) (node (node (lf 7822230220957885309060) (lf 1035935127282958366) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 810740299420041256) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 2097280) (lf 53332690001951) (lf 53332690001951)) (lf 141304224653501)) (node (node (lf 121508719730837) (lf 954870336271843392) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341807) (lf 9298276029010826690656) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 9445795923012080205892) (lf 131407277777095) (lf 131407277777095)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 94567664582700) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595147913) (lf 8191345237617185357836) (lf 128106595147913) (lf 128106595147913)) (lf 138554371768492)) (node (node (lf 9961593105864873598986) (lf 116561319952468) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751733905) (lf 7822203199355556839452) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211594469526) (lf 103364428267546) (lf 118211594469526) (lf 118211594469526)) (lf 13872528070710125199416)) (node (node (lf 31337759285257) (lf 107213658914856) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 1116985074618597416) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008928926708973726) (lf 107763951239216) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 14093889002893577273406)) (node (node (lf 855771350710796430) (lf 1135017070347386952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 81372987424776) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 130856782774366) (lf 62129454243881) (lf 62129454243881)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 1035937875122503752) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 122055320911886) (lf 5302181903) (lf 5302181903)) (lf 62129856946281)) (node (node (lf 11879456905) (lf 954870333587488792) (lf 11879456905) (lf 11879456905)) (node (lf 16443154581) (lf 8265006121918684200988) (lf 16443154581) (lf 16443154581)) (node (lf 14967070875) (lf 107763951239216) (lf 14967070875) (lf 14967070875)) (lf 8523833435)) (node (node (lf 85232590957989897477251082) (lf 878300895061114926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919622172) (lf 7822284277342989189172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 8707854091473201627184) (lf 15772475619) (lf 15772475619)) (lf 70927023808625)) (node (node (lf 125356406571176) (lf 1026943873429831776) (lf 125356406571176) (lf 125356406571176)) (node (lf 9445602264933595545776) (lf 108860778528776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608659657) (lf 3375401))) (node (node (node (lf 84122371432583) (lf 3506547) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 1144052853481914492) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 7231817312605183361044) (lf 14430134419) (lf 14430134419)) (lf 1666398940121808978)) (node (node (lf 86321931657363) (lf 1026927927893983260) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 1026906484464451612) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 1605700) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093)) (node (node (lf 33537051025421) (lf 1008913530995081268) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 1008916275210747976) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132933) (lf 108864805060676) (lf 130307766132933) (lf 130307766132933)) (lf 141304359002361)) (node (node (lf 1384489) (lf 139651063988336) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 7231817308207136849932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315742819) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 15772016813) (lf 1144000076923781148) (lf 15772016813) (lf 15772016813)) (node (lf 1035937878814244998) (lf 107761535320076) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13429788193594314408036)) (node (node (lf 1206988891270258698) (lf 3473791) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11216124826914795126824) (lf 6420223628153316507676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1098995421161226388) (lf 8560172037099036901396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712114405)) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 1414197357364871227) (lf 9298023796645367906344) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 105785658228184424664186910) (lf 130856648556636) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 139104664395965)) (node (node (lf 990895282651873428) (lf 1035935129564659776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 9150621013826612281444) (lf 8523341871) (lf 8523341871)) (node (lf 1071984270166999238) (lf 129755660517446) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 837768496401563700) (lf 15906250925) (lf 15906250925)) (node (lf 15638012041) (lf 8560289126291302236172) (lf 15638012041) (lf 15638012041)) (lf 69826572574767)) (node (node (lf 86871083442310) (lf 126456924602470) (lf 86871083442310) (lf 86871083442310)) (node (lf 864788446912512144) (lf 8486285986010308657180) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6376104027) (lf 127553684439066) (lf 6376104027) (lf 6376104027)) (lf 141303956283625)) (node (node (lf 84122774184073) (lf 878297596391964716) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504349) (lf 9372062974519473537064) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 8781532981377116962864) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 999903581552427150) (lf 1026937276360065108) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806492703664705601592) (lf 108860778528776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 130857722298476) (lf 66528037642341) (lf 66528037642341)) (lf 3326223))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1117015862554853472) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 96766553096206) (lf 15101141137) (lf 15101141137)) (lf 62129856913457)) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 10134659219) (lf 10134659219)) (node (lf 516135) (lf 8265096193911231774748) (lf 516135) (lf 516135)) (node (lf 1810525) (lf 122057602613296) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 102815008776339) (lf 954870335063883822) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187741) (lf 1008911877164236864) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 107764756545596) (lf 59930162520133) (lf 59930162520133)) (lf 70927023743041)) (node (node (lf 1368103) (lf 1144037463741677664) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 129751499767816) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 128108608430249) (lf 3522857))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452239) (lf 7822284261949826400280) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 96766955749396) (lf 51132995625029) (lf 51132995625029)) (lf 2056419)) (node (node (lf 117110136283283) (lf 1135014318951071772) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 1035913683719208988) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 129755526299716) (lf 139103053766813) (lf 139103053766813)) (lf 114852565098911132447113276)) (node (node (lf 51129237020685) (lf 1116999922052169780) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 1035937872975020104) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 122058944790596) (lf 15638241477) (lf 15638241477)) (lf 141304358969537)) (node (node (lf 10920940896786378440712) (lf 702645114417414168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026937276696404162) (lf 96766418878476) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040960235) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 15704899756) (lf 1035920282936459304) (lf 15704899756) (lf 15704899756)) (node (lf 40136939708425) (lf 9445615748240659480588) (lf 40136939708425) (lf 40136939708425)) (lf 13429788193594314358828)) (node (node (lf 85771571798148) (lf 107212988088350) (lf 85771571798148) (lf 85771571798148)) (node (lf 106114751783085) (lf 8412471988117571960860) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 122055723565076) (lf 52232641470535) (lf 52232641470535)) (lf 16980549845)) (node (node (lf 10671546515) (lf 878304193193394216) (lf 10671546515) (lf 10671546515)) (node (lf 12685107355) (lf 900812291967615016) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195679) (lf 130856782774366) (lf 123710025195679) (lf 123710025195679)) (lf 9445872513900345000124)) (node (node (lf 52228882915351) (lf 1144021520621748288) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575583) (lf 1135043453861691504) (lf 12953575583) (lf 12953575583)) (node (lf 1071983720075411622) (lf 8781695123058330501190) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 12684992653) (lf 864793392700719162) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 81373390077966) (lf 876635) (lf 876635)) (lf 110621361578709332567638062)) (node (node (lf 97316511015053) (lf 139651064135806) (lf 97316511015053) (lf 97316511015053)) (node (lf 1387172460931514421) (lf 9371729701549977747484) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6376087579) (lf 103364428267546) (lf 6376087579) (lf 6376087579)) (lf 1153058410180968632)) (node (node (lf 101165338640532) (lf 900827139401121836) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570860061) (lf 9371810775139363586092) (lf 68723570860061) (lf 68723570860061)) (node (lf 193522637217886) (lf 8560181059691454447664) (lf 193522637217886) (lf 193522637217886)) (lf 1153061709118423230)) (node (node (lf 11611218053) (lf 1135023667417153620) (lf 11611218053) (lf 11611218053)) (node (lf 106115691421873) (lf 140746616209416) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738601) (lf 8707908159957497610334) (lf 66527500738601) (lf 66527500738601)) (lf 3162395))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 1117018061578109028) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1835152) (lf 120955809267726) (lf 1835152) (lf 1835152)) (lf 70926084186161)) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 8265105201110486532124) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 107764756545596) (lf 53332555767837) (lf 53332555767837)) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 107214061568046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399599773) (lf 1026926275673751616) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418583777378) (lf 108864268189756) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590849)) (node (node (lf 6912532515) (lf 1135032463510175844) (lf 6912532515) (lf 6912532515)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (lf 136904835670185) (lf 3211569))) (node (node (node (lf 6198790635083801870468) (lf 3506553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1450033) (lf 1116976278525575192) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 1212436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157)) (node (node (lf 99516071190661) (lf 878300893987373086) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 1144000075715706908) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 122059079008326) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768189)) (node (node (lf 86322065875085) (lf 900827140340645946) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808194401632412) (lf 1144024264971518024) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443547845) (lf 140750642741316) (lf 16443547845) (lf 16443547845)) (lf 141304224555201)) (node (node (lf 15637749927) (lf 756690508969213980) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 1146892) (lf 1630279) (lf 1630279)) (lf 16040943843) (lf 3309885)))) (node (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 810742500590780460) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 127552744914956) (lf 128106595147973) (lf 128106595147973)) (lf 138554371817700)) (node (node (lf 1171471) (lf 107214464483380) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 9297915703657241051164) (lf 106114751783057) (lf 106114751783057)) (node (lf 118211661586583) (lf 8560280123490093989908) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757)) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 16845856923) (lf 1026913081534218280) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612375) (lf 140753327095916) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 105014032031887) (lf 1026930679290298440) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 7231754255613330292744) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498697) (lf 129757136912476) (lf 57731273498697) (lf 57731273498697)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3539301) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 105562780860480) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 103363622961166) (lf 1925339) (lf 1925339)) (lf 139654017663206)) (node (node (lf 11879456911) (lf 878300893584719896) (lf 11879456911) (lf 11879456911)) (node (lf 12416622741) (lf 837755300114546716) (lf 12416622741) (lf 12416622741)) (node (lf 16846135515) (lf 122056126218266) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 1269787) (lf 107213927350316) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 1144008871808729132) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668572) (lf 129754184122416) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 12148121733) (lf 1035945575126450262) (lf 12148121733) (lf 12148121733)) (node (lf 141300197728441) (lf 103363220307976) (lf 141300197728441) (lf 141300197728441)) (lf 62129453998121) (lf 3490077))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 138548129792112) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8707854072781503954958) (lf 14430150867) (lf 14430150867)) (lf 13577380161132323209264)) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 1008892085954936860) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 127555966140476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889607277)) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 1144019866925006912) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681093) (lf 129754989428796) (lf 130307497681093) (lf 130307497681093)) (lf 70926621089889)) (node (node (lf 11745419399) (lf 1135033563021803622) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (lf 1117020816129196200) (lf 3424565))) (node (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622121) (lf 9372062965723380514840) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 130851816718356) (lf 117112149942421) (lf 117112149942421)) (lf 8121131061)) (node (node (lf 7822122132367603810436) (lf 954870333990141982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622837) (lf 774711502401011752) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 1818718) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224719085)) (node (node (lf 121506572230797) (lf 1116999922454822970) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 1035944470044786772) (lf 4362592315) (lf 4362592315)) (node (lf 13208364209916567371814) (lf 8707908145663846449220) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 9482770506747171569856)) (node (node (lf 15637815465) (lf 837755302262030364) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 129751768203276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056427) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 85771571560476) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 7231970430594467725324) (lf 127008023044231) (lf 127008023044231)) (lf 62129722662957)) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 711654510547943452) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364932) (lf 8560136008302017871892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564533)) (node (node (lf 2080579607) (lf 107212987826206) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 837761897184313384) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 122060555403356) (lf 69825498701855) (lf 69825498701855)) (lf 141304224522429)) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 128108608413863) (lf 120959567364166) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 1450157) (lf 1116987275252531244) (lf 1450157) (lf 1450157)) (node (lf 15638012101) (lf 8560280119092047478796) (lf 15638012101) (lf 15638012101)) (lf 1957999)) (node (node (lf 87420906365063) (lf 117660831580246) (lf 87420906365063) (lf 87420906365063)) (node (lf 7084346957107568115856) (lf 7895990175650529263644) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122060220711062) (lf 107762474844186) (lf 122060220711062) (lf 122060220711062)) (lf 1693423836756607032)) (node (node (lf 1261038683667218452) (lf 1116999921246863400) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026781) (lf 1134999473396514856) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621479582) (lf 8117450194722365145136) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 14093889002892771967038)) (node (node (lf 999886538786652302) (lf 1144024269602144328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 70922862567473) (lf 84671522357256) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755017) (lf 140752387571806) (lf 66527500755017) (lf 66527500755017)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 1008922874427998292) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 127552879132686) (lf 7449862223) (lf 7449862223)) (lf 70926084202605)) (node (node (lf 792713258540826760) (lf 1008913529116033048) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098981675520925844) (lf 864776897878818844) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698569883) (lf 108863462883376) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 85232590957988797898440714) (lf 878304193596047406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899516968988) (lf 900825486107148352) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1053968771944571074) (lf 8781641067768174051376) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 70927023808609)) (node (node (lf 125355869667460) (lf 123158389456992) (lf 125355869667460) (lf 125355869667460)) (node (lf 1153027620231151800) (lf 120955406614536) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108608659625) (lf 3408169))) (node (node (node (lf 92919001325703) (lf 3539315) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452263) (lf 7084252369413516525592) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8117261028144852451348) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 99516071190675) (lf 1035935127148740636) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 120959433146436) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419772)) (node (node (lf 51129237069837) (lf 1026927929504596020) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 8486529204579442917448) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906709733) (lf 8117459212916736180292) (lf 15906709733) (lf 15906709733)) (lf 141304359002337)) (node (node (lf 31339370061833) (lf 1135043458626453624) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 84671790792716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8255283307) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 15772115117) (lf 900806796556959774) (lf 15772115117) (lf 15772115117)) (node (lf 1035945575395639430) (lf 8117450174931155845132) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429734148749317144620)) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124835161333678124) (lf 7084306414808068325404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002017000365523092) (lf 8707745989688981749780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114389)) (node (node (lf 10671562903) (lf 878296496611885096) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091610) (lf 9371810772940340330536) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 105785658228184424664121374) (lf 140752253354076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104127525053)) (node (node (lf 990895282651873420) (lf 107215269527616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 1117018059967430756) (lf 8523341855) (lf 8523341855)) (node (lf 1071984270166999206) (lf 130855172161606) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1548461) (lf 864790094165835828) (lf 1548461) (lf 1548461)) (node (lf 1044945627757707400) (lf 8707863078881247084556) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438291503)) (node (node (lf 95667176464518) (lf 13087408240) (lf 95667176464518) (lf 95667176464518)) (node (lf 864788446778294416) (lf 783712104586002460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241869851) (lf 130852219371546) (lf 6241869851) (lf 6241869851)) (lf 136905641238713)) (node (node (lf 101715094446217) (lf 878300894926897196) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860085) (lf 9372080988917983051816) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 9445615768031868780592) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543)) (node (node (lf 8191210140077751713934) (lf 1035944475614822484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601584) (lf 1114120) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 62129454227529) (lf 8707908158857985982556) (lf 62129454227529) (lf 62129454227529)) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 1135030261064368224) (lf 26941189316623) (lf 26941189316623)) (node (lf 1835208) (lf 8117414147233648443406) (lf 1835208) (lf 1835208)) (lf 70926084202545)) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 8412670146501176623132) (lf 319511) (lf 319511)) (node (lf 68725718605909) (lf 127555160834096) (lf 68725718605909) (lf 68725718605909)) (lf 16980598971)) (node (node (lf 120407194820755) (lf 1008913530592428078) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472891) (lf 9150593972437638709312) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971973) (lf 8117450201319434911804) (lf 59930430971973) (lf 59930430971973)) (lf 70927023611969)) (node (node (lf 2751782947) (lf 1035953271707844708) (lf 2751782947) (lf 2751782947)) (node (lf 1597507) (lf 8707908112678497615880) (lf 1597507) (lf 1597507)) (lf 136904835899593) (lf 3359023))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 864774698855563288) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 103364025614356) (lf 46734814781461) (lf 46734814781461)) (lf 2056403)) (node (node (lf 86321931657349) (lf 1144021518205829148) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 9150620974244193681436) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 130855037943876) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792886373586534460)) (node (node (lf 51131384569877) (lf 1135014320561684532) (lf 51131384569877) (lf 51131384569877)) (node (lf 7084401006900703232156) (lf 9150620998433449492552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 127556503011396) (lf 134706081079493) (lf 134706081079493)) (lf 141304358772929)) (node (node (lf 89464347826477860678582280) (lf 774702708455473176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954873085387358340) (lf 103363488743436) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726115) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 92368641327144) (lf 128655344124076) (lf 128655344124076)) (node (lf 57729259986953) (lf 108861046964236) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639781)) (node (node (lf 94567664820356) (lf 107213659177000) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318524526737) (lf 8486258964412544385052) (lf 97318524526737) (lf 97318524526737)) (node (lf 1540282755446358038) (lf 127553281785876) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980549813)) (node (node (lf 14429642899) (lf 878307491728326696) (lf 14429642899) (lf 14429642899)) (node (lf 16845873339) (lf 9150485872852442087464) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862871) (lf 130857453863016) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513899808129212)) (node (node (lf 52228882915343) (lf 954873085252239432) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 1144050653250650224) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 8781713137456840015942) (lf 1908841) (lf 1908841)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 1135009370343440442) (lf 15906349229) (lf 15906349229)) (node (lf 12175328519692063621130) (lf 8117234003248553295886) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 131407411994799)) (node (node (lf 9731956877) (lf 878287699444989976) (lf 9731956877) (lf 9731956877)) (node (lf 11363716799950966136852) (lf 7084360458003596869660) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8255135771) (lf 107762474844186) (lf 8255135771) (lf 8255135771)) (lf 140754200461496)) (node (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977645) (lf 900814490990870572) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 120958090969136) (lf 15101321437) (lf 15101321437)) (lf 1153061708313116862)) (node (node (lf 15369347241) (lf 1144030866671910996) (lf 15369347241) (lf 15369347241)) (node (lf 141300197744829) (lf 7231916385199915925512) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731139051561) (lf 8781695136252470034526) (lf 57731139051561) (lf 57731139051561)) (lf 3195163))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702695) (lf 126453501788262) (lf 11879702695) (lf 11879702695)) (node (lf 15034024080) (lf 122055320911886) (lf 15034024080) (lf 15034024080)) (lf 70926084153393)) (node (node (lf 945840594210685075) (lf 878300893853155356) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515671) (lf 9371909845535072895004) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 108864268189756) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 1116999921649516590) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021037) (lf 1035933474928508992) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132963) (lf 120958896275516) (lf 130307766132963) (lf 130307766132963)) (lf 70926889525345)) (node (node (lf 6912598055) (lf 1144039662764933220) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 8117206980551277395980) (lf 1630403) (lf 1630403)) (lf 1117020816129425608) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189365801) (lf 1134990677303492632) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 120956211920916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389599349)) (node (node (lf 117110136316053) (lf 878304192522305566) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 9298275991627431346204) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520916) (lf 127556637229126) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 954870335869190202) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298010295745849426076) (lf 9298276015816687157320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229124) (lf 8191345268403510935620) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141303956119745)) (node (node (lf 128104447402121) (lf 774704907478728732) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 120955675049996) (lf 47834058006599) (lf 47834058006599)) (lf 16846282987) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 864785696119324716) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 129751768203276) (lf 110514274869385) (lf 110514274869385)) (lf 130307833233580)) (node (node (lf 9961448981879698046982) (lf 107214867136570) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751766697) (lf 9371702679952213475356) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 8707854076080038838292) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040562678857908)) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261210) (lf 9150611973642008690728) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245099679) (lf 140753461313646) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 122606218076303) (lf 1035937878545055816) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 76974940848136) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 130856648556636) (lf 57731273498665) (lf 57731273498665)) (lf 3260685))) (node (node (node (lf 4764803079) (lf 3359079) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 1116998270368809024) (lf 103915728511117) (lf 103915728511117)) (node (lf 15705260226) (lf 107761669537806) (lf 15705260226) (lf 15705260226)) (lf 131407344877742)) (node (node (lf 97316510998665) (lf 878304192119652376) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187381) (lf 9150422815860589019164) (lf 16443187381) (lf 16443187381)) (node (lf 14832853147) (lf 127553684439066) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 32437673631771) (lf 1116999921515298860) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 9372062976718496792620) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 130853695766576) (lf 6913040483) (lf 6913040483)) (lf 70927023841393)) (node (node (lf 15369412781) (lf 117660831318102) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728433) (lf 107761266884616) (lf 141300197728433) (lf 141300197728433)) (lf 66527500509225) (lf 3440927))) (node (node (node (lf 9740205152082650513412) (lf 3359091) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 139647641436272) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 8560289127390813863950) (lf 14698586323) (lf 14698586323)) (lf 13577380161132188991536)) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465954029718) (lf 9150593952646429409308) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441861148) (lf 129754989428796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889492573)) (node (node (lf 15944730714125) (lf 900827139937992756) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472885) (lf 9298276011418640646208) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676963) (lf 130854501072956) (lf 15906676963) (lf 15906676963)) (lf 70926621089857)) (node (node (lf 15503581351) (lf 1144040762276560998) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 8559955859918876213260) (lf 55531042054213) (lf 55531042054213)) (lf 1117020815994978472) (lf 3473717))) (node (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62125695688745) (lf 9372080980121890029592) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206597) (lf 96766955749396) (lf 134705007206597) (lf 134705007206597)) (lf 8389566565)) (node (node (lf 7822230220957885309074) (lf 963877533244899358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526441) (lf 7379481348182792060968) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 1900648) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224719069)) (node (node (lf 121508719730843) (lf 1135014320964337722) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 1117015860944175200) (lf 4362592303) (lf 4362592303)) (node (lf 13208337187768711561254) (lf 8781695121958818873412) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 1157564759124213952)) (node (node (lf 12416524425) (lf 864776900026302492) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821732469624815622) (lf 130851279847436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p28526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3da61cd831e9ecf09b40594be39ece05c40b48be29ecf2fdc0b28caa9ecb0e7c1cd8ef89ec7290c51d8747147d3d8616b83c29ebf17f43394f5d874e0d127adc2310431210e43888429eb3001c0e14f5788ba19ca7aac1ff025e01d27a9c1e91bf5218643086649ea300ac0ba8f4f819e040a425c21d1e091f56425887b0fa93d3623d8f4b9e7619ca7a4c01f0a9e1e1a7a3c10f1db53bde51e844d168d018e0cf8ef680c3018c00080609e8b109c2274f4385b60f0a7a0c47f08f23cc279fc10f1ba53cf643788308f6b1ed443c88029e770f6c2fd843e9e6b17f479a4f39808a02ec0564f3787b6004a79ac5fb0ce53cce1368f0a9e6317dc2fa86729e5f0bdc1e14f2d83920af416f4f2b805a0252794c011087d3c9e09080fc9e4b1b3c10d4f238e5a1902786c02d1e193c861ed86729e3f17e411882149e3b0c041e14eb58a5e137a219c2ff078910c621984311d693c6e00481589e3310f410d4f17816e38ee1188e3a9e0f00b47834f15816e38ea789c53908a93c4602280bb015d1e8e3fb87a29e1f09b477c4f0d8462026a3eac7d5051d3bee1368efa9e1717e43204f098bf210fa783c23103853c161368f038bf20852780c6950e253bfe1ea802f0ada0fc277ec0cf0e353bee1858ef98bf2086a77bc0cf098a055277ac01701153bce0d183a101653bc604487990f3621e443d87b50f26050c001805e8d5f1abc3394eef802e017a776c31502ad3bae07e835d02011ee642987b88deb1bd438086729dd3097410a4ee781163b966ee8610877b0ef416f4e1d802e07a470e4ee38b0a10742064ee184da02ba3ebc82d0fad3aa600f8ea89dbf081c097807a9dbb00cc24083ee9db701e403b830502693b660e98dba909f20b44274ed7860a04e276ac43d0a493b4e08b84a29cd30e747344ed18d7e1cfc31687229d9f03c4766c2fb058d3b2e02e87a58f4a21e43c8481b903610da747c39707891e564348794910f3a3c4434ec990f6212a763ce6b056d3b161848df89d87140c69c4ec1827e0c3a75fc2d705a6069275ec7f91d7722244434eb9896a065c0a14eb785b60f2a75ac0c902853ace753808a9d631e9c402c87b10093abe0a18de10f313aa675480889d5b17542484eab88ba1292754c3e31d4f1e8c3fb880c9d4b204c43487a88fff1ffc40088848fbb21c43ee4ea381c20ada3f7c8890fdd3a860b38c649d3f076c2c845578aae19ca74ec1ab056d3a6e183885a9d33174435a4e97872a0f2a73dc2e91cf538ce1d0863e9bd719ec24b86a910433a3c41047bf83d60b446f587c4833306641688e330f7d321e0b88c868fc70d6c0e3478d8f1a1f8a74ac6c90e612076440881c9d27058c6534e9186be0bdc34b82c69d1f22244354e8585e63a123e5c85d0f953a3628d81a69d171ff4437c87110dd3a2634987149d0f1e2c43a4e8583de3a0e3548e818f9621744394e7f85ee0b1a73ec2f30cfa39ee35482b503571f6c43641a7834e0b6c0d54e798cda1c4273bc6970e2939d63c687fe9ce70e5c1e54e718a8215da422c85d108939be3468e6d05aa1ad242fc69105fa1ad23c7c78f10be199272dce5b0f5d39b62a085909cd71fec3edc8810fb539a636a87348fcb1e3c3f282d09ccf1ff43e4c8710f9120fe444883e9ccb049c1688deb0f5d216e34586b48f63217442d412b85e207bc09587cb10ba1ec21d4c7f90751398e5ec8e6182ce31da3d9c16317c91e2e3c587b29cbf1b543394e5d870a1b0c1864e5b9112208272cc6c90e65395e2f982149cab1174246471b897e055238bc71b0cce1c5a581c2ef05d22c0a729c1131ca311742514e4f8d1a38aa1e6c37f07620b446f587f88277199c337848a826704ec16b813287930f3416983c89c9b0c1c34786b89c972d4c5c1875f170d39265ac8b950e862e5a723c0cf02a9391634c85769c871dbc720c3970e6938fe1828208908f00ac04a43c187820ee416f47898f12211a71ec2491c7700b404b484d909a201e43488069c7300ac0c180949c6f0c0c35d4e35805e0fc2719c8710fcd10361eb840c9c6300bc04b4491860e1aea244c4890cd61242717c6670cde121a3e8c85d0fa138b639685390c8210f42914e2b860e1ae2714c0f70919389e18486ba9c4b0c2435c4e2383be38862a0858e9c3f1a343594e1d8116386e1468e198f3621ec3ea4dfb882e37ea70bc3d10a9e006c1f2478781161e743c3880707c938562a7860e9c270bdc1e34e118f3e383e42988269c1b17cc21f4e0b8bda10fa704c2390c3d381e26086729c0b17b430f4e038086380612880a29bff131421f408b8102022a6fec0c31bed37ee01f805e9bf31a2c35b40a38106028a6fbc22b012d37d612d80ae9be7081403c4df186020f2a407c879101d37be324860e9bdb0b443ec8deb91121f926f4c1fb00f1379e02180a281df0e8c36480ee9bcb1e646f1c8790f49378643c87b49bbf1edc43d87a69bbb213c41687a0906720d44194ddb86fa0c94186449788b2125a077c51b0ece1cd2072c0e501de004a6ecc1db05bd375e1ce86d5063d37560dd80129ba70c0409c4dd18c76373e0ef85949b9b18ac0eb82549b97372c5c885b11645372e2cc859f164937262cc859d16e1371e0ed858e9b8b166429f85549b8702440c84dc185c60cdc15a4dbf8226128a6dec2e306460eaa6ddc53f0af929ae17182ed14d5) (q (ReplayFast.packedGroup 6 0x1b2c33950858daa0e7439947eb90661faa841c39b02b1401e0109006a10320ac373455d8aba15bc339507f8bfa10fa83ec5690f553d1e7a38076817f02fc6fb4def8bc612ac3f342078bc637ba05cc045017107de0fb8206a0f712e47065079888e1f9a12fc0ad04be02ba83bd039011d41d61ef898aa0e7052410d503588f640d27b7c2651edd41c60d081a305bd097e1cf825e9beb119425240b9817237d2837c179019e0562836c4b909ed41ae3c9879b1d7141a6068849b08d1419e16981a89f1f013402782de9dbf110c76f419d833a3e3a832c81f0fd5418e81a843ea0c304bc7d147d18fa2095282fc3d71c15417602a82de886310c4050505b8142379404447098e12120c27e4dff8bda37fa82cc2fb0271415e01c805ca0ab007c2a79053a0720222828c5f91bfd413e10a821903b241361cc8272a09716142ed5049849200b404d50479d4e3b8a814c691205141160cb8866a08715947dc5037a06e379a820c449032e029281fc0cf002540f607d869d01f940ee04590399d4e0f9281bc7a70f36022a81ac5f1206717bc33950318192057c42e502f8386071c2b882c6a05b0ff412685790c7d40ae2248e60a01f1124807502985fa1ada813c0d108d140962b98f7c9f533ea4163410587fa3a946f340ff820a002407f50238466071a810c4bd097e0c7a80fc24d0be608b410a501d8c2e10fa80dc4c70ce540661368fb69eff210440c85548def1c2437b8f8d1efe19ca80bc23d03fa3ea2809d0131aa5405611e861ea0273e0477a501182da11cc434500f832e0282806c5f3045a3f9a805c2330c3d402611c8096a00f11cc1f1500588c614742514e31848638c2801c799011d400601a857307e53ffe3c187810d921ce27fec39d0daa1ce22abc5630aad3fee3268e1c9ff3155441c87e89fef21143e14fc788963f1a7d7c1e90832017c7d783e29feb20347f9c7a301113fc62b3861e9fdf0e6418f4fed90221e6c0444feb8d2a1c527f4c80f0f213f9e2b2861e9f9300b47e44fe58e5a148a7f1c0c902c6050a7f0c6d71ed13f7e16f8fdd822a04640094fdb9bc602827ecc6df0caa18527ebc60309c108ae1158ee89fab16142044fd3900612bc3f34fd1849a028a7e7c6df0caa18427e6c41507c53f2e7d18074812708c40494fc98456024a7e3c0391c013f1621e863c9f8720b442047f18fe21fea7e0c25b0161051625781449f7f11f43394fbd82da00740474fbb8b12151a7a4c5610aea19ca771c47307cd3b7e2bd83fc9d73005c0444eaf806612041f94ea98072028273dc2231de9398601c80a29c531ffc3744dc980a202ca6dec2511bcd000e0cb885d00060282444c5e304a218d2440c585081921fe0288ee290f70144056487980721e646f180a290e3012c1eb8854836306c43f447bf802e1efa434c0811d511e1e00f878690cf0074757486587a23d22431c67d1cf521860128ede90bb021475c483b82be398241ac69d1c510f8e1e883e287cf0f441f343e187a20f821f2c3d107c910061e98400828f02140a34145810a05121ffc3d307fd0ff61e983fc9003166c6e44143810a050a052c0830149027e041809e8143020c05043fb87a60fea3fbc37d1b7902260408088811b0204046408f8102023a3e6c8010f991f0643887c08f771fdc3dd47ad8fee1eb221bc87b086d208e41a8822903f20d440f47bd906a1ef20d8c85d036120e642e883a905b2204430478591021e12415c88110fd206644088388fe322043f847cf91121f3a3fac82d0fe9204e43488128fcf21e43f3400590f2001240bc8791055199643386648fd7219433247e990c6199221bc819086d1f9e40b843685a31fac16847c38fd20b423e0c7e705a106c63e181b08f0b1f040d840058f0a00127cfc3d10832153c00d8f9e9bcf11140418de69f7300a41f84ed1871a3b42769c4651da53a661838e989cdf170c7374b0385e62c0a70bc4191c2d103e1eb840e88130f5c2044a6b85de29aa234c3d908d137063438dc088170f5c205454787b6151a1f6c3d507d90fce1ea83f287e30f541f84fab87aa3eaa76ec3d51db93ede1198e569c9f17447274e3587aa38d27dac46b09f13ece0288df49d5f02040af80c91d5e023a7d8c22704293ebe40287929f5b089c0e34fab806a11fc2ba83f29f1b12f47c64855804e004a12fc25f05bd15a641688548ab315642b486729f5300c40e34fa78d9e08627d1c0471f453e9601381fb038d3e8e02482de9f43178c31a47bf9dde017417887be9f3f0f947cec84d0c1d1e5e011809480ff1fdc3cb407d80fa001c03f4f9b8d261c4a774c5f91dd13e6629d84549f2f1b9426f4f95807e3bba7c9c20105bd09be027826f015d3e4634987189f1f066c16f4f8d897619ca103c20705bd1fb616888010fd93e2e7878dd71e651ede43d87b69f1308c47824f878bf6086a7c2c5df0bba15042ca43ef87aa0fba7bbc4c5033e3dda7c1cbef19b6059c652406183d201827c0c7930f3721ec3cd4f7f87b210fa7bec3d5006a0fc26a9c0171ea5353e6a786df1aa53dee3208dd70435214e4c489950e8e2642413c82710a620227bcc4b909f13dde0aa8f75801a02b27b9c6d30e693dc637286109c33005c0f4808b1c320a42778c0171de13dbe13482de9edb011401280749ed701342534f4d89f613e436786951e993d861ca8f610359) (ReplayFast.packedGroup 6 0x33ea8f9c165195147c6654815f18e947be3e481eaa3db31040cb8cfca3d71c3c31051e982c62f9a7a3c3d707b2458a454c8a900253a3e181876d1d1d04661cf807700f204647a3812f03b20b7a7f4c0c11fd1479e3478e24a3cb077c1394ea59d4a3b7a8f1cead1c4e01d28f0c3610791477e01382bb03fe070a8eec28d05d60a3a8edc187239947663868672a3a312e48e84eed897e05fc77651d785be3dbc18982128197032c0838142a1ef05dc87b51d5858200c40e151d3857608040e151d18a6e149a8e7cfc704a21f4a8acc44922b11f4e3e9828ca39b00b48e451cb805a46528e4c24501350d161d383448c6b18d405151c7965e016c53f51c5809601e28e1c31b0425470621d8012a37f428c02e51bda07a121c07e51bb800e071a31ac7ab0ad218d28dcc443232146de0138faca36b108c025840ca36715042c64fe98046025a6fdc03f082e37ec7f48edea363386c04643458dc60d128d7c17d0f2d46b60288880a35705dc03151a983e6070a8d3ce110119469612391a38be644028d0c5710abe19ca8cfc6e50bc63b928cec1d30aff14fc2bf519b86c61c5a794c315042d0c6626483191e5144662229118a333108422785171fa93fe62f185eb1ff140b60218de3101e40b40515197818637da8cac235012d464e00f83e29f8714fc2a785e71f8636ea88cc80f1bc6010c88580a1092644628c8c03f07f9463e29b8450a31b088c0454fb582ba3ed28c5c3e309b7209c26d51899016213c30651878236128a8c2c5670c49460e20d83ee9db701dc20581131db53fce26f8ff31051460629c844ea2ff4454047517d8e0a18928bdc3bb03f20aba8bcd115011945de08584968e431afc390517585d21a9a82ec05320b942b60be90aca2e701b418281308007000c3cc517180de04ca219c2a5086545be3cc8165000545b601f841500b9456e0f2915aa2d7110c1fd51699d0607aa5a2c41120a52ade03681c888ef116423b4a69853a0852533cab714ce037c06e8b4494cf29a45334a6d87ae10fa534ca6901c629b28b3c0510815459618083c6a2c7044c252516185b60b4c09c4819903221b2794cf2902b1457e00381c8857306ac15c515d85460f228adc03103912b0e24989fb888a442a4f6c9ed13f603845004ab794ce2adc0708ac2a2b3065c754410d821a035a8abc67b0d4d455627786950e21454e28d915187461cda8a7c40d094944ce7a48b17806a0fca3dcd133162e16845894147819200743dc8146a29b35c46c684151799452e0858deaa29308bc10a51478222043400951459f46004a8a1c01f01153b2e01c8ecb0145450650985bb14a544fe2e781c884d7099c13582dea27b08cc2bb485588722152001cde11bc61124001513b84660862829c01f20a544e608b80128f731ee43cf808e905f3aec41743cd84fa07441e65123845e0de2890d123224144de03881c8a11319f4844513590de2162576c5a915d944ce2dd85a516dd2c8e2d185b90b7a2c8a898c01f1d660f8a897c03900bd44b621e8218a257014c2065129806203ea7d7c01b1f5d1e1e1e88786a24f03240b0904110bb377c42e50978062425c07e51258822113a891d123224a16f42d78b1ea24b448c59285b7171d448e2dc85bf0b662c72890d12122462da42da8b70a24716c42dd8b6aa2432c5458b85ad1621447e3cc808a9fb700e47ed8798a23b067c79c511b8446192430851198326149288bc16d21fe445670884dca2272014803511180860ff2887c43d02a2086a08cc119021e01da886ce0f09c5215e3d188569dcb3b94047510b80860fea884c6e509c13f8e2578fe2a20f17cc10c5105904e13823ddc7bb1051440e00b80391cc20284777805d0716041c13b81d10f7d440618a8218a1ff00740b68088a1fb00fc1fd50fb82ce43e600f80889faf0f4400f847302da02243cc879d0f3e1f9c4038e0f1fae0f9a87bc0cf21eb0c540ac47e98f961fa2879c7370e620b4c878c6670d6d43be2ea8e2aa1db19e435150eb83be163a742c05b0b7e3a12874c6c91c87145c7214e679cce0ec2365c6cb0d9a10fa873c0ab035943961c68722a1c7001c0e550e1884a012c44050df8f021dfc3458e2aa1bb17e47d850db8d921d9c38850d98cfa1aa286bc6c7061d43561c8831ea1a71a0426c86e8a1a30d741e350cf80a202ba866c6bf0e45432e34082ed06763a8a743c67b024e3a1c35350c98d9e0c7c1cc8fb6a18f0e0c1d650c587020eb2861c1491ed143062f68620a17f1b2439a50bd8186026275ac4ad1d6942660418197096a426405050bb897210fa85cc227087a12fc25e82150432096418f50b78db613da85ac7e7109218426fbc02d1bed3b5676a852307461cca859c7cb0fbd420e8418e46a15707ac8558554a16312e429250af887a187a856c4bf09f142ae40c87c6a15310f427c50a78d4a3a2c1d550a58056060c04d4fbf890a3efa851cfdb0f21405e2b39016a067189430f86cb206542862b28e04a13f007404547d39bc61f4a84ec5410819426e26281aca1331eb440d4eb19d620f9284bc0cd05bd42563298f9ea1271b3c18f5091802603a40e5508f80fe017a846c1a1015941fe261907e8abb130c260855ca117010c22280a09e4f006c1f1805d08d63c9a821c42b2085029612880a4817f008c05f4e0188963802844c2e90d49421e27d84f90d2a))) (q (q (ReplayFast.packedGroup 6 0x22482988690f3215442a6846f101e4c0400291b9096e07540d8510988e612b4884532382da1b7c7725321882a3e52955c441255517ae0f48dfa896717ac25987e6a63f16d4572531d83be164a7fcc6ab105f221c39145338e4a20bc2994e1b9c3646322f4c5e91ff14c6e2fe8214a6330bdc16f53178a921e1a98ac44725553f8e06884868d5f19cc2b586ae8f774c4c3dd8fe2a62712bc239816309b94c4615e80fea61f12942954d339a8634cc2bd8d468c2b088437286148d5f0b7c7c986af0bb14c363b48e58a6170de41058372a6133b34163869709fd4c1e1c983c4909b0f944268612a60b178c83c53038d32121a980c5e308861f9a39bc3970e6d44368868808a5ff11cc67d52fd99f61b9466c52fba446170297cc6b10bb1419622c906508ed18462f18610a5ef00b411881c6a5eb18ec2074f7f8a7e3dfc2be52f3905a210476c52e7825e4b9a978c36703914bbe4278614a5db0e541b083c2a5d719c42bb52db867648627b6c1ff03e60b7a7aac0ab25b63d547b652e9821e0b7a973c2bd22513b7e4078edea5cb004c0668f6e829b04b4066811e822b04540a652e3845e4752970c18509f14b7e1178f049edb3db40d452db804e01140d080ab25b53d56013804501563d540ce512d804e07fc89652dd845e4a7a96dcf5505bd4b661388dc89ee308847b84f75833e3dd40ad52d787be138296aced300254b4e7f0821aa16b178c32490b4848b0914160818106ed3e4e0fa8f92a5a312fc27e52cf862a08bc109512d857a070a78dc235062a05ec8968f1b01354b3638f8b5ca597033c0bb9128a5570214955529b898a4a6a964c56b0ce54b1e7698870a58b0e541e1414d873605340d4506f897e41ba631c04500a210ba41dc83b18c632ae0b68caa98c720ec63152c38382004a960c009038d4afe0c8929b031d3846708808ea11b013484652bd895e059c26f52bb887a188212fc04f04bd4ae6028840e98df4ae40b8816d18dd4ae666d816b18ed4ade0478ea707c51ed680387b51fc549969329006a02b17cc80a52b59a1205b463c52b398ea4ac60b58cd8a55f09048f552ad888643f2955c4b50fcd4aa608a810f22514a9e7908012a54b17cc30e52a3897e43da80dc4c920353fbe10c8fef042943260e590c90c454a8621c8012a53f00c416081caa53b002c0e1529b819e056a918c11b05bd0dc61b8814906f12e4e2bd864b0e3e2e4a7b6c12d1ed9127608b849ca33f08948cf43cd85d60f3284cc449213140fe018903ea14f0a248535045896a41120a3c15f028d3a1e17a8e86911319244444df3885a37ca885c44522154866174923096471d4490c47b996461ee2868c2f721a1439e1cf90e6a0230f448084ee380423b8a919c0c524654a661ca9164a4531664914521585d248528d4c027235148261c19208a223111488851ff871247fa8cec59f233944061179100a1930d4c86450d985d2436286bc38921ad3b662cf8ed89f3b3e741f251f786ba47da89dc5f322754a5e2fd85469d331a3474c529594c6290c3aa8a649f533ea40e252678466499a949c4bf14d94a462098ede9bd3012c2118de8a51f1084229528d818a4a2e2168452a513043c0d652878846114a942c39304e54a0e3248632a50317cc310527f8bc6181c31951bda1ee0c54114912c9be703146f9449d822612748de4de9804e37a293ec69b0aed49ee2f69279848e187a794c25d1e5138ce719863ca4ef15042e38dc6a08f007c82390fe9f6b464c7da90f8a4eb0f444344efd82f23bf27dcc41f1f7149ce2148fb8a4e314ec227526f8ee23b12307c6530c1d49b625f817f09f949ae114831304b2084a934c24b012d20a641487a321fd3d3629b8f4c9bd303146f44ea58826414a701c043088a3a947015267804e080c2b381c6a4cb3a9c7de52638cd21a342ca85daa4c30c2435b442b805210ac6f94edb8182008c02584231db5497e11c8fe8a4bb03043cb525b900620346f1807f22054966073801289cf139c21f5257a052177a7f8c23d0be63fc292ac1791e4d12c6258878f10fa1ba2929c22310c93c861ec8f20a4a310640f4908f1c2d493e11890a4a49b05d4031524b8836114a924c68f0d651e468168790a48f109c2b68f7ca48b005c6a98f812319490e1e984ad08821f9a2fbc63f0c860e8c2fb851b0e6938c60618e30a483109c2b283f0a47f12b4270523d8052107c1f74fe182a23f8291dd007024d442e20a910aa4731124050508fa11e203291bc45d094141e62569078a46b105c76f52338852114a918d21503564222917c0cf02a518e631c843ea1bb097486e522d8d861ba2915c67f0d8618143734f838d0e0ada5f1cbe31f053b3634e80f71d9948a60eb862b1b75489e33c85b5244b0bcc352522385ea455a910c2f30b761aaa90fc6131bba023290ec109024d429e17585bb0cfa1d7c853521b8d1e43ba90cc6770b761a9290bc683056d485633e82b4a4271dcc1818df8a42303c40c4520f8ec245d633e9174a41b1a2c359520b87421cda904c743240f1afc3924fdb8922072275ccfdb1d7148163fc8ebb0e45480e415886c8c6b112c31a520189fa152423583e6a3ff1b1c392506b802e00e4835805e9103108444051f98d2247e28fec395078d399e1758e6703d547ee17e82c6a3f30bf435c502d888a40b28fbc69d01f239fa8facca902ce) (ReplayFast.packedGroup 6 0xc8410e8171018a37a415782ab0726093467b8de70f4e34247ff879b100a42e429d8fb4821b06c40868793003e437480a854907ca200c4068de300fe2ec461c8d168f2731640d8d017021b096c1908005003e0f7413a8bb318c24374018810d1b722f3c225803926721e4c0b28171100a330c6d78efd0362064c8514bb384b60c8410e8bb3004a0314102842d1be601f40248047195d2ece0028c4903fa00c4002801f21ba3eb42a483e5100620346f1807f1766346c61cc44b2205150e2a1905290cb16542ec44d18a6e3de212dc21d04b613440628cdd040a10b415582af07263bb2268c25b09a207f46ad44d184b6496c5d4425b84b607ec062802506ea219410e82af076a0eec7d184d11dd921960628025043a08146f982af0776219212dcc391e9a311c7d9825b03ca41ac5d84fb398723eca7e5c3e50a9240527d9c21d0be64abc684910702ce0c546564f4d98723cb60028da89ddf04b47e54c39843a07f48ea4c358e1e188a002c0051869150e2a480da821b089c2a14005843a00140868c3903f6009c06280db03861a6c73f82ae987300140868c39043a17fc1ee854383f6009c06d81c3225a1a6c2bb83db0cda150c7f78215019e09648a24eed804a01e4830807c987304340028205004e30e4062842d1be601f40248047195e087476593170bbd3b2e1848134995f0aac157839307824592652d0290d6e312e34681c8988b089c12c82aa855b0b7c13182ad18870e5c3204c35986a001261ccc39000a009c1028c3da6521e1a61cc005004e081410e80c51be60aac157912d07263e8a131c26104c50436002810d186b4c5c06d4865a4d63e8a268c02509a201d4097812d00d20b7c12b8ee9042a078c2fd858c89a309641da82a686eb108c8e2425b843a4752086c21d000a17fc1ee80c504b60dd40fd802701b649ac8ef81c3058615dc33883db0a863f2c7d18013220204321bac1fb004e03142168df322f601f4023813484c7098c16f425b800a07ec9714141817a096c11380b1015e084c027804d073605040fc82de8283096c999409f88d6400a01bd2710d6e177a002cbaf000a385c406807f013e02f4432821d04b602c40578007006e013c0268eef03ca0a9c0e183952631027e04f85970a9e385c401880d00fe4154432821d044a05746f1880b109e17fc04083dd07a20dd401c8eef03ca30d486e8fb119c2178421e85fb266e112c0a086db01421f9c652819309a2055466d92c11c8a13f261ace17101a01fc01c8eef03ca219410e905510060f448ea808121ba4b3c61a8c7d02be32ba61ac039028232a21bac15d187a43747d892cf1896178421e8c39266e059c98a86db1886311429b84fa813f09342a78e171006203403f905510ca0874112815d1bc6202c4278ecb06ea00e404f8e610326112c86e8ce121ba31f4808815f1a1a3bb4657437590ca089410e905502ba153c61e8c352022057c86e825704b2310c61c8c4b062a12fc99b81590db6034c1ba931906ed3b2e1268ecb00723984777844b03ca475486e8ce09d9730f48ea82c121ba0a6462583790db64cda3f4c315042505066f185e3089602840a087e68f7f10bc22946c58062013479644b7884249c2002c00519fd06c60679254800b06c40fe87870a923eb40188005017a437a002c2751882001463a445b897e3d320d8c225043a17fc22d80bd0d8a337486e825b1f66345c9678fb119ee32b42fd81b1096e31e2362c0bd03fa4d0a22dccff044a07f492d90dd18821b1422d92b28d8b09d400f808904a6340a22dd0dd1a06116c12692cf23e1116e22585e3007209d400f808107a21efc7308ecb0f4e1eac3d48805086e15a43ca83e507c6116c3628eef0aa2153493f82f103a61fa40f5525b8062007c86e8fad25c6152461e8ce107ca112c92d4f0b84ba3c2a25bc3dd00624b7416092e30a9239140f881f920a6475c0ae84b6a1bf089c12d91bb015d3ffe01892e303860af41e34a4d8e3a3d8c3a4874f14991ce67ff90df1c56199c39c53498bc6153c3228f9ca68f1b6c8dc532b8dc24caa8b4c2f322d14d165e484151b114d0e12d82aaa6832f1c20a8d86a67f0b642ca4ea79f7a3a9c771533d9b36104c6c34d8b9b164cf42098bc4a67b2f2c6c5c419082a362a7eac5851faa44ac31e8e33094619bc39a533b88921f9a977c6df265546de1148ee88f0b4bbc3d041cf9c1e1382092c66f0e21036e0fd91b6800b007c04083d100723bd4993878722621e6406d81250a9a037c002906b039e1e143e381ea9fa73f4c803533984a6022282ed05d093e103a99bc5e30c8a1832643cc87193946fe01c91be8f271e4c3d39102a66b05ac0b88ca0a667089c155504b8842412a998c2270431446625c9118a65f1b840b58ee4a65b0af482e532b8c8e1842994c5491f594c9e77a8f8120ad4c961298ef4a077152481d4253889600e43cc879d1bc61e5405080a304a601728cfc171233d3ac626787e68f7f00e400f85e3089618d473086071d61094e083838b04a61efa97cc79b100a3ed2965c56b0ab619ca8dcc01f09ee13ec235815d256d41b616092ca8233011405d8f1102323ce27afc21b1f0e3d7a801c53720d938560af9315200521c68ce92090c6121a61018027084a21c4073807a896f0334081446f9f264be20eac5e30c8a38520d8c03f003e02041e880c902be)) (q (ReplayFast.packedGroup 6 0x41ac80880890f3a1e543cc8de3002e4d7a9e0c5f3046644ec30f86210ae2157c12d86cf1e4219cc9dfc4c7087d40e600d90391de90416021844502094ef63598e1f0d1618726edc0bd08a91fc613c8ddb0fe20eaa9ddc6790b5a1a92393c62d0e8a0e3435288870e4d4ee63688730a76f11cc88b53b5803e05c483b53b383b209ca9d8c0351f62089c98d85fb1e9244cc339869d03954ebe20c8004a75b109c2294f6b90f63dac05651eda3da32a29d5c4f306ca1c5a9d4c67d21124206840886ca74f1b5c7f74dfd805637f2595cb2b0e8a2cba9d2c3d707aa10ba9d1c6710cd2121a9d0c10f273f146c0d44b1f8b4a2c7a58ed39f27422c742cd8b20a74316d42d48b8a8ddf1bbc352539f8b7616842d68b1aa73b1b1c391539b8b963a7a9ccc62924a1129e3138dce880f3b4c0098407023a129a9cbc62d24a31c8c32e90638f622232819c01b24a115761ea855d20c540061248573200211f4242903280bb06c402e4fed802e3fb488853958c8218f40ef8590a1cf1fbc8734ddfa062377c8ac53938a6e113a72ac6951ca93f5e04084ad08923f5a138c271016548ae230845f02b1000e957816700051ffe42188588ddf44d432e46eb8eb20ca41d587ff245509de0e8827703d50ece37586610ddd0be617c82de875f0ecc16483aea72314bc66d4b898e9a2e229c7c31d1ebd3a7633e8e9d21114e361d58e8b21114d963a4874d164939269b38e4926ca2d729c5c2d505ba04e29b3c71d26cd431617690c483ab104c0ea52ab87a64aaa444c44b111106662af8198a107033c84150e787124b3a15fc201057d41a62609068829b011c0a642298bf208a2591c2f3164537d608790e6822f045c6fa4fc38aa23f0a778c0851de142460189090a10f10f484353898da210fa9c3c413195d4e162388f7ea6131a5c0e4455988fa1562082c6410c7a09342bc8104a6030f4c980438b87aa3c220ccc5892611048e1c582f103a2048c0cc528b81824a2a9c1c63d1c663dca9c0c4150f214dfe1188fe8a237178c88d537d882a40b29bdc02f1bf94de6338866909154cde77085f904da003c21f80b11fc23be28d7c4811e5300cc8c14d858842113a38dc4271db9029622580a480c310640304437818246ba069c05301a6102c08d871a845308a479443e18a9e178c1e88ec9100a10dc1f093369b0308bc10c4d2f88e605b488a8fbc9a5334a46be8d850cae34aa694cd811a5219446974d818caa194c6c05377a05203ea5bec64d0af62df29bac6450af6178c2218632a6e70d849b8c34d04314bc697881c6a6df0e84399536d81c232229b5c39904314da69b28e4917374d945cd5367a6d239249b29366a6d31d143a6873f16bd2e6e3ac8b9aa6cb1d7c3a49364a6cf1d1439e8b5aa6cb1d545cc53639a4a34dc2398c7e9feb0a6417f930696671d143a68b328fa7007c7fa83e681471f4c05153618a5a445a9afc1b120ad4d7625f817909f144260b79108a6b713145365359803e0f4404084af26b14b8629b92e0a6b31f9c3cc92aea6af001c02a8e2107e14d56214918e84a71e646f18fc704a54d4e10580b09ee3178c3248f70a6a3067c2934f419e824bfa9a7c70521814d360618452a5eb21ec228851922cd147628e92f4953b006c1f24a1b953a024450d534b802e023a9a1c3030d1a1ddc35b52f3a2ca0f241c9916100de0aaa96dc75525b54b9e15a90b303d94a9e29f92f2825b122406792e71c5e009c7d192a701ee04b47b681c900261a6479052a78912033c717903d254d4ce62b99272a6672bd4578874715b92e1e9999339169e1d345c353398e961d8c5b053338ebe1d743a28b528223043c08880aca64b1cf45205317949a2942984c5ef0a8d4bfe1ea90baa5ab02bc1cf80aca56b4ad45fd52cf8d8e0c32960c28307554ace289843ea55f059c044527f88ca045c06b5239807248e292dc68f0d6d49561cb83910db148d6028840c82871edc0a151d98bda42ea8e2c5a10b7628528e1c5650c39468e382861c946b080c2bb4a2f945e28d41978a40a2f7089c1094f75853a084a565c4c51ee92ae6565832f157145160328138a23303f417d8102a2073f846e450df85aa0b641e350b980a20f5c96a91668e5f1bd43c1877f0d621cbc16f4e519ca213f285bc5450b1d3b7e34d8672857f0afc2b581c483ab4d240ea80011dbe21227d5c2fb26110fce7d5803507e615242b0860d1f1a42da381c7030c49428e01f92348fd308a43f4423f833e4a6a0bdc23f02f642f284dc2f303d5418608984a6899f0d2c0ac43e1899e0f8282acc170826307280bc46309453ffe97f8c749fe3043c0d446fb8df647627e5c15b02aa0d341aa82ae9f6708a410a4f798f722dc45b685a916293cb606f913099bf426c0ac4cc384b2470a3c9ccdf02e2342a086cf2d1986043400f8793043a40542a4905318f205ac0af8cdd234632b27a6c04b0846102a796ccc31e59399616e82d50269330e7f88caf800a3402630c80501be0f8a12dcfa71fdd0436086801f2076405412d4c5994da10ba61ec537223106c617880391cc202840e881b098731a2c38a4bcf845a18825d9c53708a91e4e045879d100e3f2a2a1c43d09f9096e002825b251a36a212dc10d000a007c13a825b18c22f3c99290dd1b71096e0fe8031021a30f20d8c10707163992086c25b036204343c9854303f6) (ReplayFast.packedGroup 6 0x429471c81bd1d9a0ee41bd8a57150a27e43ba813909fa019421c813093f32aec57181b30d8e27e20dec0931d9a0bec2968fab037a38e48a29258940b47bc44549f995c62aa45668adf15ba2a4c33d862d105e16ec912472795f22ac45788a9b04fe4e5a188c9f9141a27cc50389f5140a16b439340938b5e2bbc5c680f516ce024a0cac1d105e6489443587ef1d761f941888195240d2d9e2d79059150a0ab411e806d00ca4f2496192f69627222c43786a295df03c40c645af87720e5454282fb0b5e10f40ab80f102692a2e97b81b322e6025a4f9ca0313e6141c50648878d46221c8ff479795be2b642da8a928b5f0ab4542821a842f0ee41ca82ad150a05745458216878316bc5b34217878201a41e4877502ba0ab45428ecd047a2c4c10b843b0f2e026c0038130842f2a1415682170f2f3b345428069055a0f041e4877516260ee43cb82fb037e3b34542806914ae0f041e487750eee06cc5778b6f01ce04d23cbc2fb1d9a057427e9161026a10e43cb806524b12c4e0ae8be30a86086a1e0c15d07720e541568a851d9a2e349178b1307822f8a590c13f19512c4e0ae8b8d046203d404d40e7858a039c07a92591e6e10e421d8f4716d52bbe89085df16412a2e78c8156949305745898a48878342a410d43b980d20bec1e142ad80d20bec1c983c282630bec92c8013004e04c211ec2fb01ce2da20a9c75315e5036e3a88aee80d301a406d80e701ea08f40a983b9055a09d476682fb171606e454588d311be0f0433d8fa522d2074c4734b8b81b603d41dc82fb16de3eb40fe8073274a4962545cb6f00250f0646a88d31d06237a034c0db058a03d41dc82fb151647e42e785d50d6e17241e08139038e01a414a81e2951708f40a983b905f604e40378a0881b70bec09b82fb058e1a6c06d423d847a0ee4078825f031201bc6fb425f85f62e2a11eca8505f62e3407380f1245e372c05c813882a72e340a9815d150a039c917906f1b9602f411e415382a605741dc82ad05f6097c7e4806f16422a2c098425f82a60ab462241dd82ca329a0dec43909f1054e17d81fd04be1a6c163855b037a05741dc8ecd02a63e3466f82ab07264c640ee92591e4213f437992f282a707f417d825f0d360b1c0a98cdf950a06f47ba415381ce06f40ae8a8505f60aac1c981532631097e0de82fb04be17642a3c6911f51097e0de83b91f4a2e3c15541bd8546057476681bd04be3f245f184fd08720ee417d8b6f24b204d212fc15d1d9a4b4411ec2fb026a057454282fb01ce211c66f825f263106f60ae8a850d2e3a4411e80e7037a41bc0ac84c90e3106f60ae82a31f9206f4776823d037e3a4434b8ecd17c613e485484390d9a3e343898547264e0f02776ce9102ba0ee41568a8505f604e45b78775253248bc6f98c449d07074484d82f30cf63a0a12fd22f04be372a6bcca850425353e2859176951738e415190a487730ee434d82fb058a2a2a656d2130eee13fa622cbfb195a059466e4b919722353c6ae4b918dc61b846bc4b6da6662bbc3ab873f15c52bbe57b875d15c10ee61dc8aee9643337465681691a112bbe590916507262a145778c44964345941c98a8516d90ee617d83b903f604e21dcc2fb07720b1c542905916423bb20a9cfc902a50ab62cb91f90559054e5f1825f02a50ab654282ad16430a74577c2a304251ee65c88f790f72169c2df8b2095db162c2f68a570c812a5e5778aed152e168454c4aed8b762bb2577ca9b15e216945774dcb872a06925b7c06902712dae23486d90ce5295e1cb9318855b295c5b782ab16d606fc8a082ac963b039c79b925907ae164252bc2ad16de3e9458e85bb0b52295a58ed1c5142d0ab65b782ad1f4a372c58e4fa58726077c98c4dcb855a2dbc2cb82fb1b96286452d85a514b1374e4f092c29b97098c7114b919ef21ee45c885ab164906960a981a499bf0e549178be2880b150499384050b210ab6542821316de2dac2cb82fb037e274c8908b1d171a4c9c92c84050b22164c2fa82ac971703c40984b6f83f641625b5ca8516d60a645b6c29f0425200658b842e8b5f20042d78b6f0b5a2db25b5cb6b17162e3e0378dd297172dac2a48b8b052a2c7458f8b8d24b24c9c03484052632015c1ca80b0963f15246e58b1e971b0bec09a4b8ba65200c47d24b6b8a9244825b4c2c70cd6035a5b3cb6716d22e2c2dc8b8c96d3169c2d18b8e96cf2dac5b385a116d116be2d785b31721054e66f8152a79310ec10d4dcb8b6a16b44924b1f924e27842d889d2963b2c746e58b8f163e2e3226bc4d909ae26aa993c1e124b1391e02780ae9637005c9934b1389b2135c5234ad7a13619dc56b4b1196262c442d285bd16cd2c465898b110b462c6a589c5990b6216bc5894ad79d021a8a393c2f30e4d2a1617d83910786089c54282df04ae4c6a542c2fb07220f0c1138fa5058a2b5c5428f2124b23e8c79f4ad785f63b3c078869b1517036c0984a8595160bec1c883c3044e095c7d2931b150a4352545c39126312a161628e4708721b5c2638a8524b219cc0df81e1252d2a1621c843d24b2077410a4a8395062a1456a850b15c52a16283850515ad2a0e5428a830a062a2a9e3ca491406134c5004a499416292426a8a4ea78b100c25253c385e637aa7d2c2fb058e04c434d8fa4a4b303d492c47f186fe1fc29afc01b0892)))) (q (q (q (ReplayFast.packedGroup 6 0x338a3dbc04510a90c760b39041032e1e9c3db814483e7130421f40d5843a17cc650821f04ea035489d857103e60c748d08f21277d07ce66c854920a644ec2f98215073215c42b3831703e600c497181d9188e46847908f6d23be03445799147023a011c08f41f38be647ac41d40d5882217cc04382150ace44ec2af80d521d607cc5b48d4f0832337466f8cf696d3104c20a8bb083e7021c20880d50be6085489d8399049a159c02c8027195a104c66e811922022da41398ca91bce07cc3d392e30f3631e40af90f881ab17cc10a913b073215c480c845321824f0406386f923be009c8d08f211f4609ac06a80129a9f157c89d85670be608548758cad17522eb466fc31714da102466bc463234132b62b3855f0be60854875913b0732009c8da8cd7023209cc8d483530c41329e24d853c994317cc10e861e8e1310f43849034988f44ec18b8fb725ba475416085492342076482980d11c7e05748944c458be644ec2b9803521912e2e00f8b8a974719340f491ce971f4b540d44b8d807240ca2c5c2d304e5015602a858b08192e2e816911e8f4b00e489787a51c012dbe8a381348f2300fc3c8805e96d7109c1f84b699746499c6234b678dca3fca503c083267527d64fa8a07051227fa58ec03125c92c4e1c08ded15d9039e269874101cd2bee1c88775069e0f1a410c67b1a9e20843534af986061ad257bc3030eee496a0abc3c723fa0e440ab4af580622b4a579c39f1fbd2bbe1cf92e895db1a0c19d82b48a8f0bf42a34aeb8d1e4982572c30500da45cc16e92190b2e0822447c50b071e353c9038823111d2b4e34891fa95a3052405581a6823b047489c4acf90721f7a094c10908b2038424c8e5b02512afe1ac9092957b03f408082c1031d2aee05d8454956b108c2274ab38db63fca558c41502192ab62788486955713bc2434aa7882a464240dc5e30896206a552c1fd03892a866f29238953f02f42294a978b4222ba548d1c716f52a269b3936916c52a1e00b8ee690f321e477a4a85883232ba540c0170bd5295e00f9348949312942944a03802e280c0454a379dea37741034a3383a64b9a051c2510896028a501cf81264127f61d3828e911b106c71a47d18b4e274a2b7ca33064628da2aec56f0ab91e5e02480788e4f007c75983e682a70f641ea84fb091d036e0a98adf01b62b720a9c15315ee1d5c578472583821a6c96191c1254216ba0a9c75d02a516be36c8f208a83150c8f5453387260a741e5406ba40601aa1c2c3850619101604d80c687830e5c3b683ca86eb0dd45f842179076085a1dcc6d31c0d0e1e5f28c0f02c62f6a188c02706210dee7498c7086eb339c0b68c70847b177c6ec85d680cb0bec11e8064862307cc0e342c794924f1a156c2ad02ce058c5f042ad9856057c650423d858204d210bcbdd23d23062034c43b0c45019617d806900ca06f616c83c2832b22bc44d827f112d039e35f8507071e14ca049c3871d8101ae19a922c80cf236446f88ef11c623ac33d888680cb024c2cb91f9012616bc0329211047a085c03480e70b2e38fc035806700e606e407a81370b6623ac009413791ca004a07ac8dd0025039e04985af00ca484410b82ad1d9a0bec073869b037a0b1a073c2170b5e0194908809322422a5c2cb82fb01ce0b1c3348591171e04dc013837481cf03d452b8a851d9a0bec5b780e681eb024c2d780652422085c15680691d9a1a5c7488a81037a03d43cb8ecd055a085c2d780652422024c34b8e9100d206f40ca80f581ea165c71f806700e62c741e041959d9a0ab41dc82170b5e019490880930d2e3a440348a81037a44840ca839514ae2e3c1888a08837b03d42cb81b9152e39b42a0858f15da39c41eb8b1d080a0fba0cac0930b5e0194908821707720e541bd82ad14ae3b340de8661032a19ec5688acf0b7606e4548419595122be45588ae715e2141c0df81b90e9618b43928aa11536223413d81d10fa1024e2d780652422085c03482fb01261a5c5408727032a3b344fe8a010cf62822393c7730d6d06560348093150216bc0329211042e0ee41ca8a57150a1c9c0ca89fd85f604e4037844e93e718b48724195940627cc0ca89fc95031dd41e4472780d21c9c39d83c88e4f085c1dc85af00ca484452b8a85055a0dec55f821315f21b1c0d98726837b19e43428ad2832b221c5064093950a295c15683b90b5e024c11e9059171a3b34073804b058a3b340ca821b1ebe10f42344195872a458c83084630a4d024e0de81bf0b5e0194908821707720e541bd82ad14ae01a45428ecd07921cec3bb8ab301262a945408ab515622aac557868503662a34912886b1d76481c86685010a16189c3148aa7155a36fc83086710806177c2c740939d9a0dec0df8ab3032a2bac5678ae515ce3b440498b12832b0dec0df8ab30cfe2a7c5788abd150e2bd40ca81b3153106563618194953f0dec0df8ab30cfe0bec55d8af903662a7c0e882f3244a09fc43987cb03de2ba602c8138957718143168ed1111a1ec432c4ab395822bec5598ae915e62bdc363862d0e46222c43790ec95171814831865a910f1d1c44349f980da04e212fca0b141a1cf450441bd855a35e2098c5cf23f1024e33d868115ed01960328ecf01e2097c34d80271515019604980691d9a0f2465682fb01260ab410b85af047a01a41e4873b171a) (ReplayFast.packedGroup 6 0xd540ad425b81fe3f8c07d41df8ace30720e0c55f0ae215cc2b3913d250106ee251935b0949005657e801482df00e47d740158376104412d8031005a00542b985670db605bc0e08c2717be304c6198473055a386c61641c182de06ec2b985670a9207045a28cea8383096c01885670c2e070464e8cab02d644046b141c182da31a20b7c25b001606ec2a48617082205bc21f85eb20a600c401687b9042d05be0058617087e1ee430b800b087e12ac0b785eb1c36096c0188027002a15cc36d84db03822f047268bc2838315cc018825b0bd6136c349800b0d961c5430b843f0956077c0b78e1b002a1b6c0e086cd1aee322c65c8d271bbe376c62846cd9fe614bc67445eb9c36185c2b9825b006200b400586cd17b63044607843f0bd61ee43d945eb804e15cc0168b9d00622f6c349861704b6077c005843f0d961ee438a8be5160a03246ed85eb17a51b36349825b03be2c1c018802d17d22fac3668cd70e2a2f846128b011bb6085c0c581a715052fae005901c97d3185c00587b9087d2f86018802d17ba05bc0dd8411005a005436d847317f20ab6256852f231505be0dd841104b600c401680150ae6185c36d854917d230545f08c2b08e6386c61884ad1cc6462c156816f17d644046b04be98376096c018802d0ae6185c2a48d750822414c15693351ac230048808be89803411c8808c6a8f731b3478044db99563a8464541df84b6386c29e41bb8376136c2278c010ee2077c3dc4c0189b606ec2b3861703be4ef43dc41df83be3eda13cd0e51cda18f20efc55f0ace43ac0ef82791cd9136e00586171802113c12d8031005a00542b985670c2e1b6c2a48d9b0a5a136c6438d7b191a12b40b68ff2990f14b48238ca3095a3fcc634c167190e440463444db984e2f7c6098c2d095a11cc26d8ee284f3185c13c8a6d0d9a468286bc57b1fd920a641484e09cc744147714e4d8a5e3fca70dc00b0c2e300621f86cb098246825d0c4c323412c668298c1c84b7096c005861709ce113a12dc61b0c2e159c2b980270e1e316425f825a960f1b2400586170c3646840f98afd1cd2441a582c031004e00b42b98567182a304c5ce81c118012c060188027005a159c6158ba1184e30140e0c65703812bf638293c087730b642c88e3284f3001c205846320bd070637c86170c3647ac0dd81e915fa0704016855f0ace1a4c58c8b0506ca2c2c13c8e1b16020e841dc4b0586422c140058a991c9a2c2c1a78af9160e2c9490a87d90fde398c594839707730ee485f4e639cc6435a1dcc00b077210fa726cafd074a09e41b78b010732386c3998639217e130472f4e1b96521acc9b24b1983d206ec30b861b23d60704582857309122c640718a9906b2441a66bc6cd19ad028e8fc8e4d020100063248223014609440008e1aa3ff01b476b5059860a4162714c2eb1c523e423b2c6c90d161d94389472185a60b540558f8d04e614043138720a3f70ba49dd50d38e7a1afc86951df9d1645da637c393053a3c725fbc22f23bd2f6663791fb17b205bc5fb47198d9e1c628fdcc6f17dd47be2629350a3d30d3486151cf88be121a763c395072602c21d7cec7075d42ce6728cc9018602f40868bf4820f041c1c087e49cff0e4c14c83ca84ef1a0c15a90b304ed0d761ae8e7ea38f1814567c2b5159e37127c8c75905120eaa1cdc61b1f2105260a4839b157d471633c86a4a3530bfc14f83c2a30f16b490c517786fe0eaa8b9c5bb243145a617b835b07851ffe31592290ffe19724fcc10f13f1319e25c84fa97d714bc6358fdf17d52fa66338fdf17d13e3e7c780b2a28b0b9c90b48bd81c6037c45e5141816e085a89cd1f11819448617b835b0789447e0ef82dea1db3afc96250e58c7a077c32050c98ae6187a7a5d07f1e95427679b8590a12717b431e5035862e40d22b6c56d25b9418e01483eea0c309747d9505983b22bba820c2370c4140ee00f918c8a831c3c2a047098e12150a81aceaf063a3d22819c4bd0d9613f22a0d1eb0e1215027dccb7f17021d545a6441fa47a11e423f8fb90096107c25e909d0ce53f7e0af8ca89e0708bc7814fc98be608dc8f54fab882a32ba7d2d18d1bca3802655c15f19553e3616b82d303593de60be80b7034d3dd607182b69e3308dc860418183024732780c4c723413bb606a87869d9f4dc404d4ecd85ee0bfc0e44ec188763ace1c88e9d8726086a749c8090c4138d61a8821880d3202412380689c47091c94f4df785d23a726f6c695090d202e10586d88de31bc437e8f2090131be43858f208c1b2024707880b109e05bc37284e1086a18326ecc2651cad31162f991011889372e3658f009af30b6416982089a9f007c38791eb0c3a087481d451f8a3e461a66fc1d104fe426a66ec1d70c5e36ea656c395035932862568a0690a3104422948498446081c42488511bc61e8c70080012319311e9e08d5c884b012c212807a9763096c3104bab85d64b025b4c76d0e65024e361809290ab02ac06347b786c20f1a2f5c85d22b1162e0ec858b0411050e8ac8197096a03240a187a681ab088c06a8d00862f17f418b8d80863b03440188185058211ec08140d5843a17cc650821f01aa08542b3913b0ae615c42af824d19d60c2c66a9101062e32a48d08f2103e633a421f8f8d08ce118c673831d187e40646778e230f6e2eac00b85eb2572)) (q (ReplayFast.packedGroup 6 0xeea42dc9d10c16278a1ddcfa700d210e41ea800b002237c404d8e711c360eec15282c3163e217c57c885b0d1e040c27e8374963f2c7c5e942c387b60f5400585770586070a70dcdf11f4e01a421d83d51a523adc70d8ec18a66085270dc3db07ae0b5417f85911c353ade42f830310b60ddc1c883ca9ce33e9c03483d51d6e0f5415288e911a616942d885bb11ce2394475868d1ce13ade69488e89be301a41ea82a31a5223a403483d5054634a40088439069605641b1835b0016278c6f880fb239a44e26f8cd051c4e37c44f083970e7a279226dc23522710e1e26d83869bd70d3c10c4d51853a3ec265cc43b26e5309e16a859080d332e40348c271d6e0f2265cd13b00d2309c901820b244932ce1a482188aa703ec89c8ce885971a54247406980d20b2c2a9823312660a144c7413f827e32ca646c9931a0a0f641eb8c87131e39bc3ab873f131a26244ca83f9181e261a2a9cc270aa530e64c185cf190d01a661380690aa522e664385cf1341158e64689a480d334141ea83a70ac633542b380688d6b44144f387611395158e1ea8d050d6a0e9c6a8923d10120f546a68c271a0a0e9c2a9c3d51a490b2e94085530d160b2c21d83db07aa002c1ec80111bf240a476283071172202437b89131872121c48a891b02020c8c0708c808aa70b2c9408fb71fc61ad42ff8d0508760f6c1ea83d907ae158c65c8dd10742187c2ec85d7217e082c0d985010aa60bbc3b0875f138e03bc28b8907137e042c6f5883d955626c22a9c3d507b2274c4f089db12fa25b43b1853f05c60c8c34389c90aa620f43c68f8301b23b044d9869509de123a760c0d901c223340398132997334141658ec11971158e1658ec11a0a32e4940861b1fc6158c21d83db07b2484672f821885974a047608fe31a0a10ec1ec89170596484441b86c90aae187a41bcca3131d0b3e1fc8d6485973b0448b92811a0a263c16592c119450b2e7609281122e06cc4ae861b13161a1c4c78fb70d6a17fc68283db07ae37441d0898d1cb242fc29f86270aa620dc41f857d05960b3c95c899125830c1c6fc52b98a020f541ec875d1312145c4c38deb130a2aae34a8aaaa53327a43a189e6a5033edc912820b227530e621d83db0d9e1bdc61c52558e9227928f1ccd520eb0e9c6624ec1984e10ec8f182ff20ea3b0491ec237244b10ec3104ec1a3c60bfc613843b1d820f161e29217869e0d8c10c52118876174430f51e3a3c6309c901c8090791478e6138d05125224943a8873f124e24ac8c5c303078135ee89e8d7b125144f649282ff131d441e3a98988a20b1d543ad89c8a0eb4c1c75083c49fc71ad47d3c3d51add3ade21d823704293a861c8821a9af71d444934c2b87b60f5c4c68e9f122d16de2db85bf13a530961ed83d7139e3a7c4904c0f8a2e128235ac59708764ef468286b50b2e30941ed83d7181e321c65188091af634b474f8b1f1856262a696c9db0b5a273a607c597184e0f5468286b50cae192c69683b9184a0f6c1eb8ea105aa0bfc2c88c0f13b50ee621d83db07ae0ee2750cc2707951ad62cb8c25184e0f6c1eb89d91d3e164416a82d90d6a2c7c61583cb131d30967f18fa71d4234147f18fa70b5215e4613843b20ea195c2d08eb71322274c71982ff078a06dc61250759fc63e9c2d489d120ea10ec875c1b70c4141d640493c08b5330442d489e09f4f165c35a8fa70606263c2d289169fc7165c21d93bd1fc5167e2cc859f12493f8e6158ea18b3616644f04c2b874a34147508c2a9f4f0c1c35a4c2b87b2278464389d31856328a750c3a51a0a0f64350875f0e92321c4e88c2b13c92bb63648f208fa30b8c576459d8b3a1f444ce459d8b3a3a827a3c00b038d3c0626988e29d6f0f541eb8d2d0af6348a750c59b13453a4e0058e6390be393674c81c29c3727844ec85a98b522492708c95512ae1d444ac46b58876216c35a868d0c39376e1518c309af710ec1ed86f70d923a226bbcca313ca27843a4898e9aeb0a8c4574d63887610e41819255078d321e64389e313c21d544c74d27801e0a5415180ae99d7335c4e489cb0ea2271a674c8ed11d21d444754cd799ae278c3ae89e699af1d5c3a989e09337266c4d28757134132e665189e50e922782651cca30e9a1d7c4f44cab99561d343ac89ea995727943a189e2994726543a28990991b016c4674c8798d6264c3a8899098d71d7c3ac89e698d31d7c4e44c339a0a30c645887511165137e70884de98571b248d04c2795fa4f02612c43b1d25305617f8e7e91bb238c46e844d11250ab621c82ac8a5710e47a3852a9827155c30e4c118b4216944934c0f8b76248a078c0f1039130060ed859497f322b431488b486b30d6410c4283850e0a0c4d085d312492fae71a81c297d32574197897297c341d44c24bdf89e203cc2444bd393a224842dd89d29787024410c433386660c941948940866724cc199899286572f0c499832b12b92f0e1928323125d2f065ce8931068225fa5cec32b065e250204bc00b012e0d8404a4b4580164722583cfa71e412c1644e8323113d2c068358fed0b3e414a57ec43b04823a4a560c1e90f492ae612890368d4719ec3514a838016003c8f147b98d2615da3d9c8db12e60cd44c946cd85ae3ada30bcab90bd70c8c19d8ac0873b0e741d0821a88ff12e41ea847f08f23d2a156c01102aa) (ReplayFast.packedGroup 6 0x359e68286db02ae321c68280691ace0f545c886db02ae10ec4c787570e7e26244ca8c0f130e360c6edc3671c69360e0ab898f00d20f540058d271a5208ec74981ca9a4f34140058d271872260c2ea81c89a4f002c64683f90392172c4c64beb99d20f5468280691a4e2e441178bea9acf0f541eb8d690dbe359a607c3d907ae303a5f5c3d51a0a01a45c8843b00162fac1ea8d0500d22e4421d800b1b063a6471a81ca9b07341436d8157190d349e21d8d2719d235fe034871706b30db41ac4d279a4e35f60ab8d2b990e3412693cd27176e34aa167c30707aa0f641eb86bb22c63ab42e589c1134a0b3c4ee4d75907e191c76c4bbb8d1e121a5dbc0691a0a0f6c1ea800b07b2003c6ba81bf1d321a344b789290aee173c65589e31cbe0a244bf832324c2158c03d8bbb04762eda6bac3d5001600444ea902912de0724183925b136a35d4467810126d935d675689a50d0e0b8c68283d507b20f5c71381fd0b96458c4f1907513ba270456783f90caa348a695cd2700d20f5400589411aea27540e581c710be07f44f182870c0e34aa6bac00b1d3240a40e14d2799d201a421d87170d161c44367836d043133b61ed83d50aee174494e4ce982ae01a468288db19d233b44758d270eb61d3c47688ef0d161b243884d279a4e235c676902911d5349e4718ced11d633a40ab88db00d20f5400583d900220ac41718d27116e03ec6ba88ed0e2e1a2c190848f0e22436c46f86cf11de1a2475188d921ce1f626bac2b119da23ac674815711b601a468283db07aa0f6436d8743172223bc1b98d711cbe1b7c3478c8b01c2237a693cced11d6055c46d8d0524de23b43ac88e899db055c46d8ced1a0933a60ab88db1a0a33a44758ced8ebe23a2674c15711b6341467488e30ec623a2674c15711b6310c93788b709de237c008800b01fa0f54814936d11ad310e682843907aa002c1ec801111da13f43aa88eb15d640a43478c3381f61232613c9e113ca1cf44f144db8e8e278214ac6950919054e21c868f02a509863ab88e282af10ec130821502ae136c14e88ae84c3055c6ba84da82af136c034843b02ae309c619871704c20a8c14a8d2708aa2ecc9d58c430435323e00586932611310e21c801107221b3c18f8afb1f1a0552130c06904c210ec1ed83d7042a086477482991b9e1b3c7cd85d89867055c21d9216984f484c0ab437786be384a0abc1572052055c17b84db0876323c619415789b6098468281571bb607f494e434d88760e4c621415782ae0c0c26d826108721adc92d866709ee400c720834d06ee17242268bf907aa35ca1bbc4db0876323c229434d8876190431e829d0b92114a0abc37702ae136c1308c27060610ec21c800b00221adc92d866702020d342ea85c90c7e18f4719829d1c820f1c04b84550316146c7e5434d887610e4008844f08a64d3429e85330322062c320834d0a36056a647c2a31d81309e0348d0507aa35c41ea86471ae514ae181839721e21cca1bbc3770606055c21d8ecb05b645943db937086ef0c0c0ab84db04c2002c0078377030a0f1c6f9916086ef055c1818cb906ed0ed6302893a86ef10e41bb84db1bfa063a1bbc17502ee05e41e391fd07224afa0abc377184e0c0421c8157002205641a5815509b609840058f3f040a070a1bbcc2709b634141ed800b07b20044647810315d60ed4241852b0ea21cfc1bb89e88a5734141ed83d913ce1d144f58377872e397c8b2823b06ed0ed626d85531a0a309c0058011191e040c5758ce919d6098421d83d5001e2f8c717853d076a37cc79f852b20c21cca647c4db04c2002c0078df30265309e26d855300d2341421c83d50016004407d8c2719da44e447688d7116e1d5c4718af709fa237c0708c8b0dbe323a676c303087610e4008815902ae0c641a58f210d1a0ee2613c4db0aa601a4682843907b60f541ec801119d244e41ba8ced02b213f46138c110c0e18244ea89e70d321d1472f89ea984f376c682455380160254151809a89b7341421c83d5001600441e4855323c20d6c1a5836302b2309c1e58303060233a407d84da984f10ec74e45538876154c1e583930429154e1e48553087637aa2a9c3c900160bdc18083031a0a10ec767843b07aa002c0088219069a0c542a94c1192822f4e49f87511279253e49c891f129e259413b89ca8c97004421c8159130223bc590890c87770bdc94e429f8ad6397a130c26107760d3c21d829f04310eee21d829f04c24dc46828e3719d610e4008864b02b205541dd89e313c21cf44f28a698a3639a21ddce37077630ca325cd051c6e33a414f83bb04c201a41ed83d5001600443258a690692040c72283b894d30a7c13083770582098214fce370776098419080691a0a10e41ed83d5001600441ad836106960d8c0ac8ce90c96036407d8103060239145348d29053e2c7c7d34a699a0a33ac4b589e313c225ec4e8873d05d23e0c4f287d9072e1fbc1e580931a4e3a34483464b812e0f5489c43b98016072a130c43b14d209847fa829f04290986682806907aa2f4c53482611afa191c6bf825d184d09861dd8d0500d20f545e98a6907b60f5c328864b1b060ee461383c704c20c0c2c88c1111592f4e1dd88ae94d30eec03483d51a5222ba1ddc3bb22ba10ec5348bd2984f10ec1ed83d7077218fc61383c697a70f241ddc43b26e6))) (q (q (ReplayFast.packedGroup 6 0xf6c1ec86fb063213bc0ee926f0d160dec14a82b502ba055c0348d0508720f5400887130d9e056435a8c711bf205740058095002210e40ac83d514ce04fc8f180b51d7d1ad635a8fdf180e05845f246b5990231940b28bda88eb0d4c0ab8d05070f1bb44c4413f82ba004421c815507aa299c691813f12b6037445f431983ba1a2c1bd8295056a05740ab806908760f5438b871106321b3c1b78235070d0dee14a81dd056a0574005801106f50d4e14a81dd056a0574005801106a60dee0818aeb01f50d4e0ab837b06a625744c981dd056a05740348d0507b60f541ec837517220dcc72f868f130a13643c6437b83ba0d663458aec86a7077415a815d00d210e41ea835315d613f41ac82b502ba002c14a801103ba0d4c5758103087213f41ea896f136a0ce40718c81191613544e588851acd0d4e1a982b502ba077414a800b002203ec1ba806907aa0d661ac8d7086eb10e41ea83d909fa1a3c24643599a0a1b7c1ea8ce686a70ad40ae82950016004407d83d5119e25bc06e8c70864f00440ae843902b225fc590890a85970b2c4f1876313950b2e3ac875b138d0a5681481dd82ae341464382cb056a0d4c0ee897d064e1ad4682881f06ea2bb41ac869706f5077616586b51afa077414a869715d90b2e0ab8d05190e055c4c886b508ea2bb4349869713160b2c2da859b1855077635a82b502ba002c00881dd02061d5634a8aec8d6b055c6828ca3131e34140ab8ca324aa34140ab8ca313c10dee1ea83d91bda0dea1bac2b502ba01a41ea800b00221c5c5db84ef12da040c4d980e319010d4e15a815d02ae01a4682800b00220d4c65183750d6a1d543678beb22aa040c14a89e08d6b34140ab8353106d0dd661c885286a7055c68283db07b2397c1a983750d6a2644883899286eb0ad40ae806908720f54005801117d61a5408184f90e2e0d5c04d837486a70f641ed8e5f0daa0ad40ae806907aa002c00888851bae35f41a991550e1a0d5c081809b070d11d60ab8d0508ea321a519c2351bad221621c801102b229a40aa4755a5321d543a489ea88eb165c51982cb03bb01a45f582b50022057421c8159087622140ae8f0d07aa11d40ee8bf088eb0f5466a42cb856a05740ab8d050016004416581030d2a349c277847513121d1c57689949a4f0ad40ae800b0022040c196c69507aa0f6424342cb856a055c03483d507b20a544ae82e90cfa0cb438b832121b221b43ed8f7505962612196cd0502ae0ad419689950e8e2624277898501c60f54644432d8d92057421c83db07aa0f6400886fb1e421a544c284f901c603bc6408155065a375c4b942959a0a0f541ec8749052a349c0348717056a05741ea800b1a9a01a438b82b502ba10e400890f49acf0f540ae800b1a9b47241c34d27856a057421c83d509f20d64638815d08720f540088ce901de05546eb8d23027e256c0718976827f0c9c09f4d2391ea038c47e4ce9936e038c4b84a33856a05740ab8d0507b60f5400583d90022264440f8a3309de26cc5db896d02060ce40718ce8976f0ad40ab899100d22fac5db4ce98df632025f5c6970d9e0d4c3894bb787aa25f41938cd508762212519c3d507b237b403487171a0a0ad40ab8991103e057421c83d5001600444f08ca321b603bc34b815502060dec1c38357013522161b4821886f726cc0ae800b002225b408180e307aa322c0ae8439002205641bd478d81c6322a23ac7610ebe271a15ac475056a2fac67481571a0a1e34643875f0ec213cc4e3478d88ea0ad45f58ce91a0a1e34279881f9a4627223c6c4751af91a1e1ed83d524f911d634382b517d633a40348d0508ea13cc3b286ed910a1d8c3a689cc88eb11d415a815700d234141ed83d500160f5c3768d2903922edc3468e6f0eb215dc93089d912d6232c49285971172074c171833b0d06016c97346ed9a0a0ad4655868708760f6c1ea83d90d22397c99891e288eb0ad4682843b07b60f640f2878d195611d40d98691242111d668282b503ca1e346558e9917d613346748d29176e1d643ad84748d0f0ad468286ed103e1a1c655481f856a341467486ed1a4e34a45db87590642055c03483db07aa002c1eb92f10d1a39bc2bb92610b2e22e4465896b124a276402d82ed0d0628ca343ce99056a341467486ed1a4e34a45db875b0eb22fac266847592d6271c4e886870fa213c460787e1136226fc40f845908e934a60058e4d0395349e674843b1bb531a66918c69138d348e3b1876113c130e661c89cd0e92272261cc7610e9e27a23c6cce917d613cc15a8d0525821e32442c9e50e9e271a3c6c9250ec6247a376cbeb06b30f6c1ec86fa856b33a400582b506b21bb41b5836d03950d661ac86ed82ae0ad44c5899300d234141ea83d7131e321c3ab873f0c0a26244ca8d69181e261c37690291a4d1bb6005885f1fb50d665f58ce902ae01a468284f31312263c3a5875d132a1d944c842b597d633a40ab80691a0a0ad41ac84f30d261c4c4c486c906cf26543a5898e86b3055c0348d0513260f546b886e11a990ad65f584cd19d2055c190835906da0d9c1aa823b036e264c4ae8973122e1a0c36182e5056a1e3444286ed02ae01a468283d507ae263c694865518723234691435999d2055c21d83591bb6341400581c31d32321a1acc43b06b12fae6748beb0876055c6b38d7f1325) (ReplayFast.packedGroup 6 0x278413f81d104ee07bc60887c723c21f6c17288ea86bb0cfc094843b06ba0f0410ac2a304290f060a988b086bb0a74229433f825234141bd815304c60e5c05a86770ea2268419f827506ba0f1c19083c1124a0bcc2df86a910d61fbc2928e110a66114a292cd05115e0a8c5e982771cba25ac340897a878304a4682837b02a6098c1cb80b50cee1d444d0833f04ea0d741e3843b1cfe3eca1aec3db07ae0c0489e88cb1d0a07440e98e111ba2276219fcd050ea204a41bd815304c60e5c05a83c907960c8417b913d12d616fc73e42e581ba4512131c9e90ea22792130c00b1d99055e11d806882a7054c167812906060dec03483db07ae055c6b183c705b20e5c1c8834d1e4240a44b889810b2a19d4346832f091e3ab4131415782a604a4181837b08760c8413081571d5a17242e790290d6e19d43338263072e0f048308b6884c7279449589df13ae25c430282e5159d09860a982cf02520dec03482612686123a130c12902a60c0c1e0826108760f5c2298533054614ac3768f4684c30b3c0348e99054a08ee45588a307be22920a9c12906060dec682800b001e004439283c102a60a943c64153825208ec3478af90b2e2bac13183031a0a0dec39283c1072e0f1c57e832107b60f5c130865106ba054c3db878f19da176c6e8833f0eae232c492895505ce09da1aecd0502520dec3928303072e0f1c11d8aeb0d1e09841ec83db1cbe10ec005801101f61edc10c433f918e0b9c4a7426187b20f6c3478e5f08760d6c10c423b9a0a098c4cd812906060dec39283c1072e0f1c21c84f7067e08ec74c91d51a521a3421c83db07b2004472f835d02b2154c10b826111d10cfe0348d0506321d5c14ac33f1355098e09483031a0a0dec39283c1072e10ec21c83d907ae0a5471b91630d6e17243338e410e66149431f810f04c50a56094830324b634141bd8725072e0f1c00582950ca2217c1ad85d50b9e071a328c9650eae25aa14ac2b102520c0c682837b0e4a0f041cb83c715fa10e4005801109ee040414a89ab118e271c070865109ae238c3db8d288ca3327c3028651138a173c64e42958562002c00881010eae26c43e288ca825302d468287d91a5602d414a895d0d0634144c781291306055c75685cf0b2e172448b898b131a0b940e986050a7e42ac3278f7e825302d41bd8995181e261c167898500d20f7c4c58e990d1a323448b926105ca230402d81288fbf065c6544295a05234aa07cc3d507b203e427882948fb326243ab898e8f8b134c0708c928f1f24e43ab893c8f1b22bc3ab88a88e4b27943ab89cc8dbb075c44d437b9a0a1c741bd8499184d1ad628c81a88d030bdc1c88349078d17de1a487248b3f10ec21c83910b5d158e1ea83d9106912663a2873f13cd0dee0348d0500160dec24c82cf0ac640a42fb934313aa0f7c2cf89a48bef341424c82cf0e7e0dec034800b26860c644d0859f9d5a07222b1c9b50e7e26c224cc4990e7e1d044e3449993c61d2c4e5447587f2363a1d4c3f913750dee05a8d0513261cfc4c740b59a0a02d438e8caa85a326d41ef89d4816b34141d280b5190d0b2e72f897e816b02d44f58d0507b60f641eb82d11d321a3473789291cbe277416589e305d60a240e9897f0b4a303c930837d1382233c08487e50f8a07bc2b185cf02ad0b4605a80691a0a275416589e3059e26d434283df134a055c75685970b9224a44ee82eb0512074c29f81eb215635d43e242cf87aa002c1ec801115d61a3c92d837b05fa30ca083c00b039102d668282cb020e02d416783a905a234143ac806907b60f5c65589b113a20c646078dd10d0226844df89d91d5a11642cf853f205225ac3e887d90fbe1e3c41c86dd0aa90b466828759074a0f6c1ec83d71d321a347379261195626c449288cb13b2303c72f868105d6074c4df897b08b204241be83290fca0b443ec88231d4612644b583f91172217a083c0b5059e34140838475075232ac682875900d210ec1eb91530bee1ad4376ce6f0c7d17de0ab85c90bed1ad618c89a0891f269c4eb83df136d11d61658d04820f341416580b5020d0ea61ea83d90d1e0dec6218486820f0b3c682875907b60f644748cab12aa241c1bd8c0f06fe26c44df810b08ea274474c868d124a498472f82eb03a209f4465897b0652041c1d444759a0a1d6403483df13423ab4492902905d60744589896a86f70f541ec84f117750dd64a883df12990d9e48183df11f902d668283a5016a321c0ae800b00220d9c575902902050d9e0ae800b00224dda1a9c3a3274102d668283a5016a321a19fc3df13890c664e883df1361055e9d2844d150502d60ab902902ba0dd405a833f1a0a1d6418c84d913610c660ae8375074a448c642415782ae40a4167cd05074a321a15ac3d507b20a5634e848e82af057468283a502ae0dd464341579a0a1d6405a815683bb22f44b080dd1189055e4d880e312d502d61ea848880d334141ea8069056a05740ee8353052a0dec05a83751ae2055c4f586df19161224674415783ba341405a831907aa0ad40ae837b06ea0a540ab874312de0ce416788cf01ba32041b983151acd0b3e0ee80b500160c241678ca486330ad40ae81dd016a0dec1ba829502ae01a468283d5132625746b886df1916037407188c115d6261205ac35302ae341405a8475027f1bb41b340b58632)) (q (ReplayFast.packedGroup 6 0x27e62d4892313b216ec4ed494d812e002c007807511cf4e94229427784ee16a449148c7925218144924313862622ca434c5071129206630289ce8f6710ec005800f00220f5c375d0e5213a18f234fc897115e0a244504349812e002c0e4868d001e0d2422993a51c4a01d21a4c097001607242e78452825b04a439d83db07ae04b430289d312ce48642cb8e9f069104b61ed83d712d6278490c85971d3e04b233fc92f243224fa0d5c96b13c226c417492150356455a2f5c8af0c12226209bc00b001e004409b860511d115561ed83d91dbd14fe499833b125d028e4348be8812f22cc09486eb03b21efc21d843907b60f5400583d900220f5c22a84531f322edc04b80a3085e165c2e985d50c3a1dec1d0853f060a04cc09c81110c2e4ecc71d92dd0e52357433982c50d3e072c5ef820b02b21ecc2f58be3129914fe45788b30dd607642298bb7012e0f541eb80a3085e165c2e985d50c2e14fc0d985550cfe04a439d88c7131a26444ae8dc5103247ea463c67f14d6231c4ed896d06762b3a463c67f02521cec35292db10e625a441c8dc48c2f0ed40d986170c0a155218fc349025a2782189c8ab0c0a22ba096c34913b2166c4e840a383fe114c039842d012e0f5c1ec8455116604a429c84a10dd607645db8f9908760f5400780111c760c4c051877b0742231c10c86d5063e3db408f90c3025a425c5ec8892918f06cc0db82330b33166430bc9d9131e27844e889f912d516661a488c70aa90d2669685990b42274a051c00b0022216c8fc8e2b0146072c33a8bd90322082c45b88e711ae23a4472861705ce471a189c3d707b21284005822f06261dec42d91f903950c4e21d8d8106264404117800f00223ff416f8f05034e047a04bc455116604a429c86eb03b2114c5db8f990f7e10ec00782ff07261dbc1e1863d012e4a140568d8122020c5c8f4834903524aa410b8892976f0f6c1eb8bb6893312641c488438d8e20be41790888dd710ec375864111c622cc45a889b115e22b439f8ed11116210c43792291156216c45885a1211206e444e485b8ba2216a375c8b302521bac5edc76f08a9238e1ed83d718011bae459812911422f6c375876b08a91bae44d88af05020dfc094873b08760f6c1eb88b10cee0bbc375863f03b616442cb85cd0b8e1a9489a88e28dd70bbc33b81290e763ff444f83290dd60eac45587fd24ee21bc45685a10d492f6e789812897a7076c5dbc5cd0b212e6e2d38cfe97230b5c16e8208894b10e41ec83d70942129408d852696d30ba415c917496270f641eb811b09512bae21c8011258a056a545c3db07aa19d433b867f0aee274a541c6830cee25b2533c059085d27e62cd92da9357134c6cc499b873244ea4b2c59d184a267c2d989da929f025c78e494d8366235a186c6c306fa0ca4186460b93ce47144ea455593aa262c4e992db12cd14fe49c873b116622b445888ab1142226433b82ef0c1614fc35288190aa924e605a812913250dee094837b13d5216e21d83db07aa1a340db86210aed0ed63038941076a24f2303c85b0c12181c4ea48358cce1cca3ffc9e30876188449e868712d60d0490c47bf906a22cc3ff87be91c7165c45781290e760f6c1eb88ab0bae18142ca86270cb51ffe2cb8129115e1cec13a84530ba617542e688ab116222b430287ff0cbe226c42c829910de228417793ba8f7f0f541eb87bf03f620d2463c6051b5120d613a8897116620d4462c8b1115e0f541eb8b230b7621ac75d88c503de016422988c7085d2316094873b07b60f5c16681d103a6231444d88ad116a373c31390cc918f2c8c43b8e7510e61ec42dd867705e604a439d845508a61bbc32f85390c4e181445585c517f21dbc7fe88a110aa227a41ac1290e7609d44638597115e115422987770ed6172445088b5106a22b2463d1f907aa002c00783d708a610bc03a8c4b1c4923161ed83d703a2074c44d8dd111592306094873b134625d44af832f1bed22f628289c283df0bcc0f748b98c56277a451c8771cea2152434c33b0652256a0f7c1ef1d022c8a42ac2eb06fa0ca47c848538b2e04a439d83db07ae373c2e18627133a2a2c391483786fa0ca41d548358d7e208e1c1939884ef09dc2d485bb13b1207e47585bb11d10e361c693968fcb10f476a4525844a14922cfc3970b3d04fe296813e8fb31a3467645eb867217aa3e3c01b22d911de33d84768f8b1a247ba41f387b207ca3dbc5bb19bd1e3e14e88548f1b0bd490e47258e9a2e6a376c4b925c11b1600f83e48d53091c6224335860a27e2049c3350125194621490628a3f118c28f45bd872e4c32094c6db0251094e00b82528aa7007470a452b8bc63f0a292c01d265d12ce00e93228783013c362435d85ae417219fc44709650b96025886882a704a405a899302a60a7445941539a0a04a44e580b51326335c21d800b07ae18fc73782e102a60a8c0e342e187b60f5c9cd4153916604a66828153025233aa131c159042d04a613181291a0a1d4422688ae84ef0f6c1eb85970b5216444ed421588760852131c15313c23414094844d186104a60a9812906f602d40348d0507b6002c00783d704c60e5c19f89a313c20d741e582ff060235ec466807b0b7a016c13b89571ba217746c5427782a604a4682837b04c60e5c1e582f712da0c0446680b505fe35ec17083c90642) (ReplayFast.packedGroup 6 0x6544cf44cf933a26842dd843b0db604a43a88b230c0a187443987b1099e1dbc4c182890cbd133e4d089a702161ecc4cf86291b710a6648c89a10b520a64267898310b21dd44378b23134916a64d08d0502521d144d289a70afb1a4c57644cf934224642dd806908720f6400883d70e760a644c187750ede26944d38b2310d63aec768894b053a0e4c29c84a1133215f449a85a911f602ac39081a707864bb426745a9871e142c903457d8c120a1432f42998e76246417989a10b760f6c1ec8289053226943498767134e0e0c27a88771cea0eac37886730de60c84349857d12be06fc38c8935064a25d22bec3210d260c8c19b8975126a186c38c44f58d4a19ec27a899685330e9439d86a113421b6c591877b10ee39d442a89750daa15544af833b22e50a4e1ea83d90d322ab204bc9b313460f7c4e94069852634140348097114222bc14c875f06b222c21e2c3db07ae2f4a14cc2931a0a01a445088af0e9a22d2149c455012e0f6c1ec873b0ee21d9c2e882930af21a7c177857d0d2e198c2d488af116a2fe41c183c5075619cc35e86cf0e46227c445832510de226414c88948b5315e42d481b9063d0f163fc8ebb0ffa21bc2e883830d3e0bbc149809708aa1cec35286610cf61c8c31483c48cc715f42e88069114915f622a80970ece22d434f82930af2174422a80970ece1cec1c1857d0f7e224c36388af113a2fe42d0882e8afb1a7c149873b107a22742be888b10de2a5c844457d8ba20e0c34f82ef052615e422a80970ece1cec4578bf9113e16843919089271a198c4358337107e22642be820b0db920f62e8869f0e762274191883d0fed1a7e22a80970ee222c2149c455012e1dc414988b0894f1a5c3394293915e231445c88ad094e0a4c2e88455012e1d9c39d88b5113a225c1c19089214e21cc19b8b050f96226410587b711350a4e253869f0ba2115404b87670e7610ec1ed83d911c6171c32086f5052622744558899066e461a149c5d104160a4c5828d208d3f174422a80970ece1cec034869f0f7e238c44988b5113a189c1be8842914b1a7c0d987be894f115404b87670ba21a5c1ed83d90ce61b3c43486bd0e760f5c452886b1d7622d44f98723094e226a452c0970d2e0f6c1ec86730de61744177873b07aa1a9433d8e2f114922e622a80970ece22e2462c455012e1d9c2cb88b9821622b2459c337126122a64eb939d12f1229e28189be912b06fc4554893913e22bc105828111351f663ec81ca910f2604192894290d30e0c1be8980907b39ac90a438798d226244c8875d131d04fe09f83868f7f226414388ae8ee7088468046798d2e002c00886950e0206440808693087207241059059257d16f61ed83d90dea16f22e8c06911410a6633c859b0d4908ee4c3850313290256189892a80d3025c03488a50d2a0a64449823b0016025421d921707b60f642de83c88477002c14c809500d2025c1ed83d904760efc45288930d2a16f633982ad8872004436786f302b22f8a11dc097055a1a54576823a89b7136c3a587451391136e26d89c689eb0f541ec8aaa878b0f541ec883c855b01a44524299812e01a41ea83d9114a1a5427a848682af1d143ae89cc82170f6c1eb87b30b1901a604b83db00160f64007801102ae341414c86c900d222a4457875d0ce61a2c4584069812e0a64077889521d2229c085839702ae42fc28086c900d207941ed83d90ce61a4c3458b1f278622c214cc1570477341404b88b5115e1d1490988b082af01a40f2809707b6002c1ec800f00221da43ba8773115e22d445488b10b7619ec0ab8887113e1b3c647867282af0ab4434406988d6025c44b81570b7a22d445780690eea1152034c0971a0a01a43a288b11d3617542e8823a82af225c235843b02ae1ecc31e85cd08a5055e1a6815705fe025c21d87690789055e04b843b07b60f5c14c86410c7e1da474f85c70b9a055a34ec69d1172279234ec62d0c5e27620d2c395021e0692189c3130a0e23c22f5d1f903910c4e280850316262472156c5010a062c4c4534195907e18a476c4097855a025c0ca81bf062512661ea83d90d3a121a1a4c9b50c0a26c20cac7bf032a0ab41978d3c826304dc4764097869224e42298195055a1efc21d8621012e1dec09883b51a79025e1a4893908aa065404b876b11890d2621d82ad06920d6c31081950f7e22cc2f58cd086930ab417b80970f7e0f6c1eb83c305b60b642cf834d00ca1a6c34885950bb22532197c43b0c3a06fc3104195812e225c15680970d3e1efc4578195050a0e4c8b48898855b025c44b8349116229ac459889d055a165c094873b065e22bc1428899032a1a7c105889f0d864ea4324849917b622d2197ca6b012e225c45782851132065444e88b3065e082c44f4bb7931a25a44ec833b1f2129ae1a48097118b225c46288b2929f007c83b48e78cfa2da2156c097020e0d2404b87bf087610e41ed800b07b2003c00883d7176e1a7c459812911ce29ac03a89f90b22163416e82d921ca1cb4394826f129e3c743b78673195a2b3c5f284fb0d320ab440f8103042d29ae5db8a6b012e1a7c005800f11ce01d418087bf17ca0f0c1c9819497cb0d845674a6b8e760d24458889d14d648625dbc7bf1a7622bc5db834911612ede04b85bb112d207e40f88d2959f10ec31082c294d722cc44e83431125))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc8b9938d1a4224a41bf829b12b10a0e03483970ede04a44f189e70b720ba4142897f053e45742198b9d05050a7e3b781290642278c2dc8862850b1dbc09483db07b21b5472f8e6914d2390c34c8501121627048a589b484ab1dbc0948069072e0a8c8f0834b0d9a23b4442897f16424e7c48541ef850a04a415a828503de25742aa86d512e606fc17a8333066107be142825512da0a1412a896b00ca16e40f74255837e155436a82f506620cf4194893083df0a140f783db07b20c3c12a830d053e028a186c96b02521cec17786770d4a21ac3f7806906b60a846908281128a082c186430f92d610ec310892f0c120cf46ae425582521cec17786770d4a09540db891284ab25ac43b8e7510d61f3c1ed83d7051221544ad820b128a07441bf82551b9a189c2c68bb683df0a14094873b00ca01a41eb8321061e25ac541895d12da16e417786a510ee39d41c9835912262b3c1448f9105320b344a281ef052e105469a435982521cec4b585b905de1a94436882b07b60f641ac86c312b6397c34c8961070a0c84094873b08760ecc26c88d706aa18846d4439392d601944b685b906420f6c1ec835b06b21b0c14f895a86b30c84094873b06b20e1630481b7125d0c36186895a86b725b44b581290e760f6c1eb89130bba0a246e8829912890c3e1908331061d0d6633b82ef21021a92198c1290aaa1ca439d83db07ae37442c688e30b2e0cc44c789e112aa249413e8298866304a42aa872911c60f5c1ed8dd10daa0cc44a48957128e24444518b22866304a42aa872911c60cc4140827f122d0cc61eb83db02521554394858d0b2e16540e688e30daa1af439d833113222b5c48b433182521cec14c897d124e0bac3f881bf127d0a6633b82ef23be1a92142c3db07ae278c4f3896f0aaa0a1449c8c8713261ca4177829906420c3c6e888e312b224a414091771d16488214cc299061f06fc17ac69b08760f6c1ea86210aee06e42ee42998aaa24e439489930daa25fc4f183db07ae37444718959050206fc15483331a410a162aa86d512fe1a6c4f1806513ce16e41ed83d507ae0a6419781bf037215dc4a089290bba0cc41428dd111da25648fb8e8313690a6617b83970aaa1b544bf86bd13ce278c03483db07ae0ad468282991ba238441e582a512520e143f987c90f6d0ad63b7844e85330bdc03483c707960d6c57e82a50bba0b0a141ce7d125108568ba886d0fb61f420d9c97707be25e20cac8df07be239207bc0f70569058e3498697039503d6034829d01e90196032844e81eb085403440659342065414c89a30506269c3a28d0501ea0bbc17a82e91306230c4af87750ac601944d289970226043c4cc888f11f503d64d189a1134e1d1468285a500d2002c00780110366260c152877505fe269433b86bf0d4a21ac43687ef1d7620ac768894b07260f0c19086e90dce182449a916906960d844ba88c101ea0e240b1830e8367268c4d089a70e8a34142d283a50ef613d44358877107e1fbc73a8359036625d436785a9094e257a2d4c1b312ea1b3c19089a70876002c007801106720cdc07a893509e6082c1cd8641129626744718cdd133d129e1ed83d9094d06ce191832512be06cc49a435987061d141d58281050e252c49a820b259e25d2141c9a1032a0a644d185a506b21cec3b3876f134a260c33b82ef0d4a21dc73a828300d209d4150829b126a252c19e91768b4b0f6c1eb85970b423a7c4cf42839342065414c89a306b21dbc4c1806908760f6c1eb828300da169474f8e3f133e07642d0863f12960a043158d4a8b4b26840ca829913460d643b389a50ede260c33b82ef0e76165c35285a50b5221cc3d881b7126a0a1c32f45a98c1206dc49a45a5934619dc17785970d4a21cc3d885a513410a0e14c89a3134206541ac876f13060bbc3b389a50cee1cec46185a9132e17442cb86a510e61ec414185a5933a18142d242838532268c4d0819506b21d9c4d286770ede260c177873b0b2e1a9443b8e7510da20ac43587ef0a5a0f6c1ec86991cbe25d43618329245a20dc1be830f218a0a0c3dd8935037e23022e8c9a50cee268421d83db07aa0f5c74f899f0b421a9443988390ba226748758e448ba30f5c1ed8e9f133e18146e245a99186260c4d2873b1346268421d922310e621b43d887db2196257c0dc899d0c3a18142d285ad1b5116964d083db07ae165c2eb8dd111c6252c31382810cb50d660348d050ebe260c15282ff1ce50a6614c89a70ed604a41ac89a4853306541838299134a133e3b88df8853310ec0ca82e10e3a18f44d0899f0c521b6c42d899d0c3a18146d64195934224640ca89a305322694094873b0eee1dac4c189a705d60a241c184cf0216267c31485a503a6281486644cf832a268c14c89a502521ddc4c1876b134e0e0c35f891913420a24175873b099e3e443fc8ebb1da21c8c4a5862910a6267a267c9a112320a644d28195134604a43bb89830ed6269c35f83830d5a133c4af859705121cec19e8935037e176c429838d1295133e17581290e760f541ec868306763e4471487fd099a1f7424382b708e6265a14cc19513462684034843b0ee234141ac89a70e9a260c181853315f6086a0cac9191342002c35082990bbe267426789a5032a34143af87451306269c1cb8377039106564d0873b0ece489c4d3810b10d6) (ReplayFast.packedGroup 6 0x317c6168223056b094414fc01f206d028e04b809b01460a66227829389de14ec1bd412d87ae362a051c09701360a5405180970136019421d83d507b20f5c39d832d1b16122424384990ef618742ef80b501b219d48a682ff069a0f0c190812d0525028e04b809b052a0cb4051877a852b0cb41bd415789b627a40ab89e484c326444b9895d065637da0fbc3870f0234120f7c3db07ae165c2db859d12ca309474f85b3124d03de034800b00da03dc0e441b38366273445e890c836706cc480850311fd06ce283850b1371028e21d861d00d20a941518b1f0bbe0ed46d440978136123c04b806508760c6414d8745014607bc5f082ef070607dc313864104c20f7c9dd886b10da3aec3ed87230d7a1b1c25381b312c2082c6e0893684c30e0c1778745135a1a8c4358ebb0e4622a435e820b094e24ec4b38287066e4e320fbc09b091e025c03283190e8a34140f7878105360f641eb80b5021614e425081f707be2e6c4e741f787ae26bc4d4862907f236520f7c0a30136123c04b806506321d1468281958eea113a05ac5df11c6175a051c09b091e025c0328319053610ec30e82d1014618f42eb8da90c0a273c3148daa8147025c03282d10cee026c24786bf06321d14682877b00d2042c2ef82ff054a238c313834d07860c8405189ad0c0a1b9c441887d10de3aec9dd82c92199028e16886770d7e0c643a2829b0d4621ac4368ebb1056433437390d3071e0ed40ca92ed06cd026e03281ef0136028c18c8097089e07dc16881290ea21dbc5f0829505de02d418c83db07ae3744130828106e90a5618c843b0c3a16e46d48605151631ac177829910ee39d443987b1074a0a5431386ef0512185c4904295887618746d48dab06320ed43028649106e0a540d9820b12a10a663058a8b0d490a5632f865d0c5620644ee42618b720f6c1ec83d70b1a189c3948260850b231c49041f7889e07bc051809700ca0c642dc809b07b60f641eb85df0bae3744471862703ee1cec3b7872917c20bbc1ba828104c319cc33a86ee83ef01a449c81f7072e0a941e540a38146113a07cc903164225e2051c09b03de028c49c839703ee03e41e541f784c224e2051c43b01f20e7405140f983de10ec04d861d00ca01a41ea83d701f2362c2ef82a1076a453207cc0c500d103be0fb85de814707bc03280ef07ae028c6c582010bbd028e07783d50016003c0ff807b17be028a077c0ef01471dbc39d81ef0876026c30e806500d210e41ed83d500160f64007801107ae14ec24c8487091219d406c903d01f2177c2eb806d066a37449a081cb02aa02cc063818114660a4c05182851ab90a4e4f38b6912dd0a16372812c81f307bc032806900160f5c55b8d8a81df1dbc03281ef013614b4235843b0c3a01a41ed83d50016003c1eb815d01f22f7c2788539246e03bc99e8d8b018201ec82a8e9f21f21e7c707859909c503be0ae81ef0e3a019403483db0016003c00883d70bae08f46e8811f032603bc9a09345039612b410e809122f2137441288170a1a143c1fb8c1681df10ec03480bb20e6069a04dc755089e1d9c682809b03de019418c875f012d026e36484a703de0194077809b12ce0f7c3aa896081df07bc3aa809681370ac436481ef00ca10e400580110eaa0c645f087691c8234143ae829501de4e4c141834f06ca0d8c0ad81030136085c0ca428380d210ec8ae861f0e2d07be2be81ee842b0a24143833c83df01941ed83d903de0ac42278283050a085414c89b30d32397c14983728533019414c829b87b60f5c2cb85bf0b4e16e414d8924853301940f7844f0506321c142832124310856142832100ca07bc2278283190e1a2415a82151322263c2dc91751bee21b423980e3105648b41d988db12e618241aa8932842b01940f7844f05060a1415a8c87053208544f0429983de0b8c032844f05060a1415a8321190e0ac4198829f0b724e3414c91751bee0e041be886d08e60384071882b0766182419982b706820d5498588d4868301a44a3834311ed0ade034892d068623ca14fc2e30d120c841a088cd053e1ff43fd87dd10560adc3e2847311d648b41d9897d06aa0c3214fc069053e0eac4ab838112120d0e28d8df486830b8c34480e1075d0cc603281ef089e0a0c14282b5190e09d4144828706620cf649f81b7124d0cc6344832100d216e48ba8df710da036423980e101c620ac916833115ca0cce45d88b706aa22fa198c90f11a60d5448a42b58642321c03489e313ce264c2dc86a31bee21dc06c80e101c639d446788ed056a09d41448ae512510ad6174899306420ac49c687f7070225fc485835506e20d4a14fc28122ed0a1603281ef089e0a0c64389390a920a1415a89e313ce264c2dc82e9053e4224191887712fe39d4105895905020dfc1d842b58506321c15a899106763362187c3d507b24c0a15ac939056215241ed83d9053e0cec1a180a3131e236c72f85b90d3242244c2887310da1ec440e806907b20f5c29d85390942370c7fe898701b2189c23b86e50cb10a7e29d83d71aaa355c20a8413177a37dc6ad928b208e3022142c06503de113c141843b0c420a1415a8d5d053e0c364f08609127d0ad615883410a7d0a7e03281ef089e0a0c64382b10016070c1ed83d72432165c2d385b905373a7c4ec4285990e01a44f189e71326250417785b9050e)) (q (ReplayFast.packedGroup 6 0x25e049868b034a002c007801107ae1c5c3598ec520521adc18380970b9e019403d844f01ee13cc16781b7225204fe0ee8c74812f1a2c35b83072052041a049c0931bf209d4049868b0ee2113c35c8597082201a41ea90b2812701a406281a50eca025c682871701260a4c09f4097887610e41ea87710d6231642274093834a1d94682813f034a1c5c682801106120bf4005810100d202f40628765037210ec1eb844d0a6e13cc0328097268a3e340498e6f03ba18f4325871f19350696034843b034a1134036868b0ee206e468282cf15da06fc18180970c3608620dfc069034a1134267806c834b069436481950de234140d2843b07b60e1c2be86f710120a0a0d2c6f11a0a055c0d28d04837b0f6c1ea85cf0aed06e63678194834b484c09f41958d163c8205ac36322b9028e21c872b0a45026e4f18993051224a204bc06517c20c643a6848e812723a446d874d11dd01b604b809b07b60f5c0358093014602d40ca85dd00da1dec0d28595069a0eec1e141b791a6236c14488e880db024c21d806d0d262c1a0cac0b50b2e028c049806b012e1cec036809b00ca0f5c2b58567040606e410081b7032a07dc0f7853b061e4d0438c81bf037a08544f041bf930a11cc13041bd837a486419188b2837b25ac143892e836f1dec2cf83c2816b028c049806b012e1cec036809b00ca10ec1ed83d500160f641eb810b036e1dec31082f50aee39140e180b505fe0f0c16d839507220a645e084a912e2258c4b088f5111e25ba0dbc09700da0f6c1ea86930de215da051c097012610ec05186f10c41028e13a8093012e1cec036809b07b60f641eb81b7037a028c34d86870b2e177433986bd039a1dec15486cf1b9e189c11e82f3037e39d43e6909b052a0b344ca8943110e2eaa14ac2f321360b347fc423d93d2264449f897d10d20c943918ebd1755073603681bd01461a6c13a83db07b2026c04b81b70d0e19cc35e85dd0b2e1cec034843b001e00441eb829d0c8216540e6823d1ba627a41c68956847b0bcc84d87cd037f21dc35541bd813601b404b81b701260194034843b07b60f6494e890f124e24ac492869b0d0e177433981bd0ef624a414e86090c8224443168dac837b1af414d892504ea1cec03486cf122a06f414e838d122106f61c4890f04ea0f6c1eb82a9122e373c17783250c4e48141d541b780d20f6c1ea82a50ef61a4c0fe85768147024c00581e50385024e04b806d07b60f541ec80930d2619cc3798e2f012e01b4049869307b60f5430d85770136028c0fb81bd07ae06dc2ee843b00d20a5c320859505b2073416e83d90ce61b3c0df873b0a720f5c1ec84a904ea165c54f81ad047a0a544348e66853310e41ec83d7261d0a5614c891a847b26444c28987132a0a5447c41bd8136028c0fb806d01261a4c1ed83d50c3615dc0db85dd00d6025c39d8069087610e400583d9001e0f5c0de807b047a190410582310a7214ec250830f1bea0e6c95f82ad11b623bc47588df11a6234447082eb104108f621d83db07b20f5c11e4299924e247449588f1052b2c0c41041bd80da024c34983db07aa186c2bb81b70bba10ec1ec83d7037a08f66e78f250ce506f604d843b0c82082c78780690462031a051c093032a025a049c06b012e026c21d877b01263acc8d4409380d201ac04d80970ef61de415181a5012601b4032843b0872002c007801107ae1774051807b1f0a19041a69169037a040411e84fd052a0a647998539268247b447e88d109b2242a14cc0ab21d90a5621c80110416056211ec0690a76370a0dec43b08720f6c1ec8699101619ca0d2c2d50379028e034843b07b60f5c6378f1d0c824cfa049c09b012e01ac0368065025a06dc034877b054610ec005800f00f631bc7508f1c80d7025c036809b00ca028c03581b706421cec04980b58d3615ac08580b5053627842d189da816b10ec310873b0cfe36a405a87ff243218244b740b5861a279a049c43b0c420f6c1ea83d70aee06e42cb82030b8e19fc31e80b52432279c4f489e113b60c3404940b5887618f41eb896f12e225ac4b48609012718a46cb841517a101ae04b809b01461dec1df83b70e7601b4032843b08720f6c1ec8011016a0d848b4834b02b21b6433986750d32024c14d806a8127002c0088103087213f44758b45042d01ae1a58361012625844b7895b11ae1a8c26c806a81270d840058011020610e427e834b02b20c840348df721120ba4435886d0fde1f6c415823d0f8a07748a08977136a06940498d22847b236446f88ed08e648b205ac0970136028c3bd80b500d907be1eb80f79a6210545dc40b5801e00442fb929c8147025c1ed83d90de9025e036809b00d20f6c1ea800b001e34141bd86931aee025c1528c1505fe0f2c1e4839506ca0d8c40480b3146a101204bc09b1a0a35dc036837b0d260f6c1ea80970aee186c94e86812275025e68280691aee0dec21d83d7012e0f2414e864121be3e1204bc36306be4a72036c09b012e0a6414a829900d2028c06080bb018a01940f7809701360f5400583d9001e00441eb844f0a720cb42448487246e1dec07b85df016a2184036834d047a40f41e1814d02ee069a07bc43b065a187424c83d5091214b4235801107ae1ecc99e90551b520adc256860722f2057407b91288533025c04d8298856f364c6db8db51a92) (ReplayFast.packedGroup 6 0x10e427b8cfa81c3025c1cb80f5027e0384033843909ee01a421d810b26e203d40338069087213dc04b8397027e038408583c305ee0bfc94e413f81ea025c1cb843b0016004478e813f0292054c659810282a703d421d8097072e3c7409f93710293002c008916906c2040a09fc09300da45c4034410b86c2370a083c8cb0c0a2322071c44d00d1024e04b8069087635448c5406b80d210ec6a8806b012e0e5c03380690872002c007801107ae3a3c1e48f1d07861cec3b780e105aa0bdc17f84f7213a09dc94e8dc301c64ad446f88eb116e024c46b40e3812e01ac1cb83c305ee0bfc118929c80d701ac21d800b0022038c9b9810281c70b04035c09700d61dbc71b810500d101ae65c806700d602560ab89b511da13544e5406b812e041c085876d0e76019c21c84f700d626d447689e7012a1a1c4b780e311cd0256033816311d901ae04b810702161db40358411077e1cec033843909ee04fc47588e9029204dc04a8dae82930c842a4868720a6235c8e68c29180a194c90c413f827e025c083810b0eda01ac033843909ee01a421d80110292473410b815902aa0d2c16183c500e21e3c31f4149812e042c3b68067087213dc0b1413f812e041c08583bf0eda1cec033843909ee0c8409f8157029223a40a98163812a2d1495a415789ae3c0446f41538d0e06aa0a4c1491b5e35143268db2829305246a186451a8d052632486531b6104fe1ed83d70b1a10e427b89b511da272c4f189e713ba13542d08d331b6219246d7410b872e019c6828ceb23162be40a98834820f019c083806908760a8c3104107812e0e5c033843b0216041c11c8620821710ec17f8621048e0f0a083c097231601b4208839700ce10ec21c800b002218743109169020e13dc085813f0202040c5f28f1c827f152495a8b18821745a421c83db001600441eb89f90b220b541e18be50696040c131881e820f1dbc12a83c8812f019c034837b012e1ddc082c44d00d903860058011020203847974097812e113a073c2d71e85025e04b806706f601a43bc8439060610ec1ea800b01ce47e435c8c590d1a44da073c00b0b9e17543f1810681c3002c0088eea812f019c21c841106f601a43bc843b07aa0f6400783d7012e01bc8b1916118de3cfc217852303663c7405985970b9e0a8c061810d0c460ed4617409780ce10e427b841106f601a43bc8303012e03840c8818d01862bac1c883c281c30c0c034800b00220404348832f037a167c1e182a505463ea204bc06706f61de418180690876002c00880fd15a6025c1ca83c3054618843ec40978022002c07e80e1012e237a070cad3027d025e46888dd11de039c476409587b60f5c18f8e9f163d024e07088e680cf01a40338695012a1bfc34b8093012e04140488011001604047ff8c7503ba237a04bc01100ce1a5c34a800b0126040404a86ff0e0206445ec8fff11bd024e049806900da019c34a80950d2e1a4c20881a508760f6c1ea83d7024201bc2178097020a4e2c08580bd195e0a8460b8b9f17aa17643e393810b29042e34a800b00221a5c09981030dfe1a4c034800f0392031c33c833501650416005816300cd025e034843b0016004409991611ea2040c55f8bc280cf01a4049806d089a019c57681f680cf0254034809300da11340d2843b08720f6c1ea83d907ae1da4252852300ce042c3d98c59012e0c7c05d80c1018a0adc0d986f51ec1019e034809300da113404a8769094a10440d2843b07b60f5c216806702ba0d940828149195e414c2a4815703661e3c962864105aa0bfc432415780d2024c036844d087202543b484a50a4633f2082c439094a148c034843b07ae02dc06180911ec206cc6d18d891ab2315c69c810504423694324893c8293024c034806d089a02543b484a500ce10b421c85230876306c0d981490f1e086a033c09300da10b42cb8069089a02543b4841102ae019c034809300da113421c80950ed21294291819503663cfc0db86f31e4106de0058011065a03f4748813e832b01a421c83db07b2004460d80b701861bd47908f611ab21bcc0aa81cc80cf129447788dd11c2140c79086cf0de60cb40334157810e02542de8069012601b42268411087202543b484a50a4623bc46e88e10a0633f204ac069012601b42268d0502ae2bb40ca809300da01a42268d05070e055c1cb870d01290656049806d00d211346828387034a10ec38b919b1bd5025e1ed83d50f7102562198c8e8127484c04981b908763602049c0970ee2113c04981a50eca1a2c21c84a50a46065487781bf036e34846ac8215047602540f7828913c908564e389890512247a0f7c3130476140c14489be836f10e400881b902b21a2c22790ef094a148c20881cd11de23740db8ec311c1073667d816982d232a20dfc68b012e1dc422790ef032a10e40d28765094a148c0de8411012606e436d80690876057408382b10a8e47e410e80910b2e10b42e4821b0c7a06fc0e68dad183e368c5e691430366094c0558c40839b10e4252852303de414c0e685e30c0236944e388a713c907be1e78c191842300c60d84ad088e192444890b4839b10e42528523079e020400f91431dca1e843cc87f5068e073469f8d3920f234da0e6c439094a148c1448649123e24ac1898da4837f35746af8c091a42178c324801f1dc9065604b86f30329))) (q (q (ReplayFast.packedGroup 6 0x4aca0dcc00b163906de00586388367002c83d41ab80163c220d2c00b20a1065600586ca82c7002c85d4157801642420aac00b20fd054e005903e829b002c7064149801637520a1c00b087d039600580e48027002c009413f82ce32a209ccad30bb104de12391848263204440286c4825b002c8ec412b81261642094c85d201d04269d38218820f17cc5d8410580163c2c8288dd681f305840a140f7802e006c5f840f382e23e5a078c3a10c763962071c1db0b8e39b2070c1970892059c82d40a381aa450a04dc6991ead025e3a1874914c1025627884ef06f1024e00581e1002501c60058f7327121cd2037ca530b6a296a036c1a91f1d01ae0058537087e3cec8434069862a086a033c5211ee5019620d840b26ae102201bc47f09a100463298e18801f005c3c8400b80160f54672400b80d20f541ec806700d624e4005800f00e201b4227853b177610ec0058069001e01c403682e100ce01ac49c844f0ed618f40328093012e0c6424786291a05003e005843b0126019c30e806b12720f541ec83d7001e0194036844f025a0b843b585390a761ab431e914d0942121c04b831905a2123c31486050752363a007c0e30016024c033806b127201a41eb844f0f06486c03885d51001002e033800b0876024c30e8d0080170384033806b127202543588069001e0044005803706920f7c032806f027100de049806b1316026c4e88289001e03840338939012a002c358806902720314664400b801e00441eb80e100ce01ac49c809507b2458c35680930e76043c790800b13aa26ec48189ad006e038c3b5888f091d00de04989ad1376019c4ea806b127210e44e280a309ee14144d5401181c2019c0358939012a1ab421c83d507b2121c24680f30a7613ea005c03700ce01ac49c80e1012a1ab4007810f07b2024c1ed800b06920f7c03280e30efe397c099801101e203e2008c0110872056c0338153064d00de033806b1272038404a86ad1e42003c08783d707b2458c358809300d201bc0a68065006e04ec1ef8348801f019c070806b1272025435683d907ae003c2508f210e5614e43bf409b8126019c142400f8126019c1da80e100d624e404a86ad0b2e03dc4c989290136233c4e082eb0212003c0f587cb0f860f6c1ec838306fa0b2c4f5400f80d6019c04d8929012a038403481d103a625644ee82970b92003a07bc09300ce03840358939012a1ab435883d507b2041c07b8551118e1534302898f137e04a408281d313b217240328037090e0c62094c3db07b20e0c1be89e51cbe25ea082c10900d60bc4033893901c2025435685970e7601a43e087c30fda20c442287cb03da016c03285c91e42276422686bd0afe271c33284950a6903de04980670c0e0ed4070806b012a165c03483d71316274449089bb051204240828951052e34c400784110b921e1c4e78c0303a602dc6268de70f4e04ac4028a9c801f002c00783d700ca01ec07b410580ce01ac49c80931242262c39d83cc81f3024c033813081c3024c00585eb0129025e04989af07be273a049c0970126019c0358939061e02542e79270812f024c033806b127210ec1ec83d7012a173c2e18e4f00ca113c3b585390c7a128407c8097138227744f180e113d503e621d863d07ae2494495891d124603863148474812f024c04a85c300ce01ac49c85cf089e1dac29c927100ca1ab42cb873b01c23c8435e80f9020a26144d789b7012e208a082c3d907ae1284033806b12721cec08289df131a26f41c1828924a2223c48281290c5a254a094c069001600446fa8ad101fa3ffa082c3d907ae1284033806b12721cec082898713860a24411410587ae0fe467940f987b20f5c250843b0c7a01a44d889e5137e27641fc888f1b1e361c483869d09b2255456888e881c310ec049809500ce01ac49c85cf089e1dac35684390b5d025e4d8828913090256033806b127201a4036844d0f05024e005800f07ae024c032806d1b161a347128e2b00f5024e033806b127201a422687830d1a07040de406b80ce025c0948093089e03843bc8397082201ac235806908720f540058011012a041434c813f09f6122407d806f1e7e05541dc821d054644c478e834b029204dc07c81538c0a25ec5908906829310ec30e824517f904fe033806b020a1a640498095012e04a40708779072e0ee4005836123520722082c06700d6024c227841108d610e41ea83d9090e123427d818302ba03d693a8bf481c3024c035806700d210ec21c83d507b21a3c181859f090e123427d81851aa20f0a04bc09300d6019c005809713ce1a3c181844f24361ae404a913e812f019c350809319d6278c03583d5012a25bc33e82e9012e122418780d913aa0ae49dd409780ce01ac04989cb0d4233ac04a896f07b20f5c26680971382128428091751e7a14c204bc06b08d61a84036841100d210e4049806709f6057493a84cd139633ac04a896f05d219f44f186a710ea20cc29885010a0a242c7bc8097125201c415282ff0f1e300c976895904f6250204bc06700d6024c04a896f05d21a84675867d0d4e21cc3e5806d13c601a42dd8c1d085a1e3c3db8958812b10e48fb84fb0931024e035806915ee0412035c3a500ce025c1cb806b0b2e024c07a80950ede0f2c1e48d0502520bdc17f8d7b0642279c73e896e812b019c070809500ce) (ReplayFast.packedGroup 6 0x10dc0d380bf08f63fa410e84f319e6380c0ea8c4888f733146718e03187d069e2149355034e47b4507406b89a211ec03544f5911a0194017918300834de402044f3a32e33221dac3b525c513c60e881c289df0354664442598da05b466542e5804e10940fd822703860b9417d81e089cf009c1328bf703d5075e0eb87c085cb07ec013822705ca070a0b4d29f24ee47520a2cca902d20512271c4c5028500660f4801889bb14740db44db8b0a11da139c273205d006600c87a489b3476c2fc81ab04624a4c08441378e0a04da26bd13b1f6e05341cc902086672f742398c18854f08cc89d8fb720460ccc6ec839905f1094e98d917b21aa0a9a0c1c18304a6429225ac0311f6e0ccc15e81b881f333f407c8cd8857f0c5c11782bf23ad0c7618b92dd063a4b221c7c155096a44cc7a48485071e3efa26ac6691cf1133e01a8fb70ae608cc2c581c6899717cc5e744c188fa128a25ac47d20d108b611685f3219103ce11280f2857f0afc3394245a20210f487b411f83ba047a11cc5f30472091431085490db644341f340698bf201a221dc001087512ce2578167222a43ea254c21f04463572253c2230e4d129611180010115126681e91cf01f900063d080010f3112561be800a892342fc198426b84d63c0a21ad1891dc5073e0b686df1f7a12cc3cf8435039d123e7db899b23c9120e1678a5686b70d6c205447f804e109223bc5f90c7911d62a7894e87b7194c2a783da88d30ed481144678bc6154a21fc645233d00063eb85691bc6000221cc17f097e10e221dc223213d06b60d68efc81431f7c0504115822a3d7a21ccefd21064a2483641ad897e00c40bc81ac884b080c2124433a212209c803439387a20e4c7e344078f321e7c5038e0f0c0648fa139c2d504e510167698405020503ce0b891a701e5038e73680e30f2d101672980fa87f3175c60085de871f3cc47dd40a58bf23dea04dc20f0416440c0a140418276026a000c2230c92178c128844b1092000470088891b7a02948ee863303a64674020838f1fed0fde2a8846d0bce4a9a1c9c7ad07250f6e00f82230f0a46321a2c34517122d421ecc4f323090f5e9dc87310da6050a1eac01f228643e410e815d0c4a4aec90043bb8db60eea1e7caa11de90f363718388878f29cc02d8b0e878b2cec3a48b3086632e1c19883c50ec21d3c5cb43c586622e1c5ae874716b10f0e5a38b710e922dd21dfc43d097a12ec8d0861c877717cc119862087732dc45ba873d16e50ed67db83b393364eca187c21f061d0b2e11082ca80d712e4035439b8cde4e3a042c08507350dee70f837a876310f49d343478eae0d1a1a2c75906890ebe2b3927a821310f4084439f873e3d521d5c03115790ea620b8b00873b06142a0439b87a23f4a1c9c083103506be0f681ae871b40a46fc820103890e260b88ff2870f19a433687148623085c1884385a54211a21c1c6d708ce19ca1b3cb7f06ce2e021c0cfff19c90df62608ba086f7217c24881c486b31d5c1ac4375869e44ea1b9cf63149a4c5c3b08a6286230dcc1888af10ec22b1a188c76306210dce56f8add0ebe2b121b8cb8317021d0c5a64255947a095452e40098012070a1b3c73d17050d9620c903886c3009c0ff82fb00e90bbe17783610ebe1d34531436194b61d2452f435ba4fe004a1acc75d0ec62d7a1a9c33525b10d361a68ac7153209f4557434d869a0a0413f8a8e869b2a341448aa286933ee41a48b850ebe2d421a4c7590eae1d445a743478ec61d2c5b143458e7e1d5c5a94097a52a025c9928a3e86870e8c0384341803e4ada19bc3371ac2293494a433d96b216cc5aa42ef947a28fc3a28a4280df0bbc03785bb0b62295219dcb590b362d5a19bca2f0ade0ca419d8a2c866b0e8c1cf8640866708cc0e54331970e392c5bf874916990bc617883310b764c7a198caf10b622b9a197d36715123924392875116c10cb620c90068657147c7b34327895e3bc2192cb8f01590c4e18982de86471a3435c431f9f460b2218cc4af02ce45fa189c0251ddd0c463ae8ac88497092c8f541078472041a187c1710689037e06f9192861b4abc65442fd8826404217bc5ed0ae6402a158c2b1068d0bd606880cf09950bce12482e081db00c41e08f370392074407480ed05290bc654c8a950b5a2a6a177ca17142616b450c42eb88ce035a14ec72d0a72149a0bac17505390ba600d908f07c90b8e16c8e6d1c650b862b98e0485a317b412390c8859f08941118d20859b087c4fe42cb8dc23d72164c0cf002506b684181ac8507468414142c3848e45f215cc2331f6e44ec188904c856f00240e442ada2262042149c5f1052502e605c8c54855315243624271874609c205cc0b9178d06b60f681ac828f12d477d8146854b17b479142a389de470a083c5f323d6041a14ec1ab0bf2042214dd269031904a602181288533200c8034295a622425a149c4c302850a1e14e8780850b17e48804283846e30d213dc4bf035509de2fc816284c311ec2418f3484ab1d0c52f42538c321c2211ec155047909162f98e08847b381c0a1416182c232a211dc5731a01002e005901c8433002c819421580163d2a0fbc00b1b9507be00584e683db002c7ee41eb80162bca08ec00b023907860058b6e83bb002c8a341d1801649620e6c00b1c1507060058406837f002c6ff41bd8016)) (q (ReplayFast.packedGroup 6 0x101a155c27b1fbd0a169bf8bf484cf09ec6544055a1ba099c1998055177d080636f83da839f19540e74055979a2ee45d28285179217e40b18bc7208e40442a4854f08222f2c02a8585209638cc10082aa850b40ec3cf8e0f0f3237848188ba704f60a145e3910917790cce6728d011e9a438413390dd0666332481d87a1109e4b1c24f8351192e153c329861509fa320a1a8d0470a9e33fa199c31504d709dc67d4267a1ba2ebc133826b086e3032135c26b086e307a135cf4d21c210dc2668027180630745ee83330a9e194c01083e70c1a302408e84fc84cf0c54211843727263062120c0331e5209040324231888a0f4c04187e70bc240b2092c66b0249052e11791d304d5015e2fc802f04623c7c7ad8f0d04ce1b5c0a583b106a23c1c0e58b910ac215d47a480570706117c23183848a4303548094409802e39ec0f48f81225d06062c28421081218f4895900482eb06040ba44fd97ee09aa0bdc17b195113b610e857289d312fc0a142e385c6063a201c51120bd0c8e2f6851502850b8e2f68e0506da1872152c5ed05c63c62151c5ed156a14f4150c705208102462f6814309d213b422a80912181090e12190bc852f17b40a1925d018213a422a413b8bda109c85093ad0aca13f47a291c30542177c3b8813a850f17b415291810a723c4c396863d052e154c2e48287018d0a5e8c085390e5a0a8c38286fd0bda18f478982a50646031c2178297080638141be8fe486471cb47898539156a03149ca856d0ce21e0435c82d71d7e2922151c5ed0c7a18743bf87790b8a0c0c19142578bda095c1518f4485c709e417190be877f148413c41ef8bda2ad40a181ef077d148639a852105b239b22b9c5491c0915be2f685530aae468c29e40e789a214dc07387690a464e4c2b1841b1d5515b61e480e721da1cb429c91810a52149c23193c51f8910de0609286866b063c5f189fe82eb08c40ba8f0c862b4b1c7a6417782ee0c549178177019e17e487b8335086d151e2b685468ad7107c1c5456389a239540c1455d8a6e2ad22acc5370aa5136e8cc84da871f00cc2138b6b0ab20fba072c65108fa10a493980291e9a012c1c78dbf1da6052403d402b8182497401584230096039214dc02324ba030414d455b846e17cc8da8e5726d647922aac15d00d5154e216844e8a8f091497192dd062e2e442b08f491dae3efc06883aa88b711ac26841ada0de05e422d81ac894700bc920888d2306019423e811d0aba128a15dc25101aa21e2004c2bb0011150e0c2806a8997106c032918307e2047422e86991e6a128c5368511089d126680d8a6c8017405400584ca886f4a2424c40418836460c02083f080fb165c21b807d142a479c2d38a188273031409c44f7a48e00d427b441d898e13248d090ae87333d247be431f8062089c0e182c919864cb2023c0c51bd207ec0138046827307ec018822725c604e4661912d063d09ce923841d055d011e2168046846717cc119913b1f6e413c1cc82728a8308845d1453f8ace17cc80545318bc64a0a18ec31d0ab64b72278c03109e1028622480a08a4310f49c143378efa0cda1c6c38d2419147696e93c08a1f005c56044c1a5ba12a220ed247006a106c03291831efa126c2ba848a84830474260413b84ae3f9c8e1813b04823faa0aac41d00660fbc1f881550ab114360c98efd0fbd142e112808e8a1319342f182211f3d141e00d84191581140e5e683d9178907067a681c1236913f6821847b884e0fa6063845286ef13140a6435d9f92135a157c41b1efa00d403291830ac2117425182dd0b1e44aa155c35d05bd096611380351f5a070c15582af07d209641bb868121a2150c99843ed96862bfc1448b4087b309446de907d26e90c4e0e1927d038d027e36d809e84af109c2b283ec84a70f5c53c41838a6e319a09cc227225a04e412c8257062504e61138252803333ec00c8bf5030604e20fbc53709a207dc633418398821084938928b030633248ed847b089e09241ec904888f711ec32786491a3911ee680825108f63f1c3d38ec91a0a336427dc773265511ee5da8ba90ee60e9c3ea932a830710849a6413997ea13f46208e3b018204e45d78cc919e63f1c3d48813272633f49238ce5082a442c27d847b1a0231d42b381831c1111ee67e8fc70f52204c22590fd23b6491c07c8ce5195213ec0be90491a0104e671d80c108961044213844d175e33246798ce500363f1c3d287a903ca204c8ed90fd2322124c2bc847b19fa13ec68082490ace429409c81c488f7189c25c847b0a46050c68086d10492159c38187e489fb465c5fa442b99e6081620a8ce4808f011c6f94049884e0814062842b008f01f402480471d963e1227dcfc70f5615a41c98509111111ee32485e304a2010c6de86350f521c744098ac30a45006600c8cfa81cb039403b4437882207942df85ab00fa479c52c40bfa4e610a48d98a4480332fd400c80bf19fe189c0c38cf309f6069e5d7841919c9061e20b8bae817f030471c8437195249740c38411231e02fc6648c4104a231d467e912719b1006667f847b034e2fd49278627232e13ec6208cc9175e07a400c87a5003631c227dc02f09ef019420d918308f204749c984a288f733fc5fa924f034e2fd4620919703aa2eb46398019198d07567018cc8834f33fc5fa80c1004640240608e391db6) (ReplayFast.packedGroup 6 0x378c7e887e8846315ec20b8fec8457199c1cd4229883236a2070c0e11a6d08067549239089636920f7c43f21ae3632007c5ed001d073e2f682d105c240b410e879925624d2a0e0c22d099d065e0b6882883030c5c1cc4177a522104c156417582e22d9a0b7c4ab15664aea096c649051e48247d0412986aa2b2c0c541238c923b92082c031096a013415340e19a72038465840f984ba46dc0828ef880af015c079809d0142437404380c7248e114c2088cc9175e102467f40f3814203961c5865108be49cc2ba856101e6122c07292470bf219cc369827881e702841c592730852491c2fc92ff083e12f493883be80af028404e828517ea0e2c92390dd006a17e47ad80570dae106c8c1845f07310286672805581e60274096808700aa028407c81750bda06fc14391f502464ef45d78cff0832414c835854903ca0b8c17841238b0a048a07cc05501e6108c7a6812902e9028613b8055825a007c07c80f300aa028468085ed175e33f467d803901c232a482f818119fe069c9af8171083a05261238cd8814304b402a80f904f6340404e91ed175e33f401c80a080ab04b404380f300aa00942118f4d236a16240ba844f02de0a8c29e8149031e127480b905e829317b4769804b20be131c80d8dbf0dfa01ec0a4861c82df05d4096816f04f63f2467e80a3195245bc66c417581f234020b7c0f31bd23322094c403089d048e8cc909281f303e404380f3013a048c13a8129020e03cc0b78423230203cc0b7855d013a03e4043812304ea04a467d8d05040233fa0b7c0f9024609d404380f3013a17e40b7810701e6015401281c082df4384440858508423f5406380530c7a38cc22b876b1f261772094d0e10251048e86e8cc881f301540ba80f8820f05ac5d740f9820e03e413a80f3013a2e7c0638b8d251e3072083c0f3086e2fd207cc05521ba05d460140f3825a03cc0bb812319e6021c04e8d0119ca32a41438d05020e47d467d84af003e03e487c84110f3e113c707852d257a0f3436d8f1919b1041e0839392824705dc079812d19e617fc3138ce5195205bc664822301460a7c2fc87a10f3e09ac1268f23109e383c0b384af1a0a195436f8fd925ae048a0bbc0f3037e340402a827b01e613140df812d19ca33cc67d816f1992088c051829f0bf243dc3d0824d19b21fd477c8f2302e20c2c1658d0481e704b404e80f31a02339467e8cf3003e1124021817723da02848fa905a8143112400f80a120b61e9c8f9879b100a336438783d482ef17b4672827b028612ac26484c719f6007c2f680f908221054209844f175e33fc29685570ade187466c86db071103ce09685ff01e6339467e8cf3008605bc66480a31bca0282079c5ff025a015404e827b19ca33f46798cfb089212b4021816f1992088c051829f0bf21e641268de3101e422c9be863f175e15e4012840102ee14140798cd882df33949c38caf19fe10549468bae825b2fd40ba80548247494c222801f07a2020c111918d22621e1c14f87990d0a1534127880f13f6444422c8dbb0a56210477387e70d8220b2083c41101f317b40cb40c98dbe4b5c7ec406982ba11ac3e9405599ca31d402a80f900d206fc7ef85ed020e050c25580c919f501a602a806901f200e42f6812d17ea050c8cb84ab1992048c67981811ffe3ebc67f4123839e33ea07ccc7501f205bc67e812319f505be03480f9007201542f684e91fbe43e43cc8de31bc202748f680a1086232f206fc0df075103e603480550bda03e45fa81430956465c7ff8cfb199205bc1148cfe81f301542f684e917ea092c07c8ca8832f2e2c816821d10060aa4702406980d231d2091c4ad019311cc8088123222d01a602a85ed00d206fc0648fdf020e3ffc67d8ca9096649d4091c52d2249041e04393930822353c93a818908b5032602a8069037e03245fa829b175d0326096805480d301540348107175e03247ff8cfd19f633cc25693611569041e0348107175e01542f684e919fa33cc65490451bd213ba083c0550bda13a40918107173d048e02a829703de305a034c05500d2048c5d78cfd19f612b417e93b719fe14b42a94123975e032692f8bf480d3010c22280210bda027427491ed00d23f7c82d406997ea0a5c5d7405599ca340463a805500d2032467f8b8d275e3322034c0c900aa01a40b540c98192140402a81970246136c6794123803610548038803101a378c118807f095e048a0cbc26b0191048e8458de720ae048c89740c998ea33f40cb8fd7019233ea0cbc0550456065c8cb816b82d633220cbc22b0192015460c819718062e3460e4197983a10640cb422b80aa032467d84ad0bf206ac114c18119e6073e20a82310531065e219819719b208a45f34197832e1ed2064cc7519fa01540648ddf04cd03260648c7482d72e3467f40c980aa05ac06481cf09b233ca0e7cb8d04ea016460e809d182e04a6063928e8193015467e8267082a111400d80c922b2065c09487a718c246fa0b5ccc900d308ac5fa4055975e339463a828500aa33cc68090dd00d209dc6648223053e0934111826b1ffe17e479181cf1a0901a686e82ab010e0d4481d8223053e0934199821702da05ac0348d5686670aac1e88cfd1ffe33ec19987d286a30f4469b93631a7205b41a842ab8556010c222801f20b6027413d91ec86a3411c87f8333895a)))) (q (q (q (ReplayFast.packedGroup 6 0x2efc000903a80f702346ee911a80d301045e6806900f6003c7e387a70f36012c02080030e3635c42aa90f880f7007464c4069803a3264025800f0082000c034807b09522e8c6d4407b8dda12046b84069801e3f1c3d388050f36012c0208003097214dc1148fb48097012c02ac00f008203145d74001801e01040008bb8809701045d78cfb00d2012c007844b1a0233942f18a8526b233fc05f8055195101a600e8c750082021c04e8069018e492c92384530822332467f800f0082143c28140698082000c03d80690066003c3138155099501a6923806923ea005c00780e3011101a600791bd19b201a411280e31de901a600b800f1b3a36346d48793082e07ba007c0410006340c07c8cc91a06015c680807b013a021c02080c70006340c050847b08a61154208841b0a6e003c0f48cfe801f340c0208003037e003c0348d8680f701045d740699a0641ac0078167197501560fe831e80a7088c372817509c211b41ef84710c263f642f385e50fd614d2020c01d18ea04e4664804107ba0154681805300820f7402a809d04d6037c679405d81f601a40804053808201f40208cc91a020944225801f07ba01541118053056a15e48da826680a740ec42b85308093340402b8d0280833324672804101ca340a020cce524e61524424827680732cdc2268b3880072ebc02086270092012c001805300723b74208844b002e007477a8b1b0f321e746f18795036244ba01cc0391ada3bd43cc8de30402403c0c98efd196d014e0248ce5000601ec020804b1a023bd43cc805d00a633ec2f18083248633ca029c44b10f20934313810d00a6090202ec6271dea1e642258879049a366402e8d8904820e3c115811280bb203c0419301214612bc6d08cbd00a708ac1c7400380f60104024804b0896000c6b68da3044a356412290350225000e020804900f6012c00b80390896007400180530e363b748d7841100fe36a46c690a300ba37ea03fc225206a3362029c04b002e00e404e8d711f4a08946928cd905824b8c0c292a3063a00c420281e503e207e46b7926b1bf60b7c0d78d65019a014c08f400380f60104024804b002e00e403f8d711ad63e9411280031a4a33648de8cb680ff010403d804b00fe189c92382af048a33641128d9d1b5236340b8823080ff0434020407b8a7e01ec0248ce480bb205403f87ad00b901ee0208627013a0702024c04b0092005c01c804101e604c407080ef002e00e42258627013a3e94128811d10f2087c2f9813500f6355a09ac017013a000c1da8cb4826303cc020844b0c4e04c47e382510f4e1ea443c879b100a1e5487c815d019e00e404e81350be600c423485710abe159c79384991b1504d612284a8826303cc66440ef81de34e2079c0f319f90436225811281e703cc02480410896044c08690f90f32378c80f902a822702748f691f51d7103ce024804119fa044c08e85e323ea03ca08ec0171b3a000c66041138082012467e8d010bc603cc086ccfb02e246f466c40f387a243e43cc8ca119f501260248cfc81df007464a80170072112c313809d04ea3e941288da310f217cc10f8d5900f745241d992e280930104024844b05750126024850d0097007463a4049803a31d4020844b1d72012466c83cf043a0e7431382010f4e201403d8caf083234041e88039013a178c84c8439009501ee69e8e17063a34ea025c31d197d01260b2809d035a32a2020cd0300ae340401ac2f70141007600e8087008200d4050841b013a43741f44041806a108c7a680d900920104923847f21c2044c0258d73026a367c1698309208e1524077404b806a157418a4041804e00d47a680d9009602842b58040809700d48da8423004e012c06c80f30a8a42dc6e382d503c201ea079c0351e9a108c013804b0026119406c811d03760d6a024c627003b00d400e8cff0842340c22580d9013a491c672853f1a02178c21d8cc9021a0b940fe8baf026600e40248cfb272649c467e8d0507ae1c7c3238253008f016c594401d806a036400e804709ee09ca00ecd03006a007404e8cc902da12945d78d0101bf123c8da404799ca00d46f481a7202232bc1ae8cfa806b00d46818cf3008e037c20b80570142073c68040df806a0364043809d01be03cc09880571a0233fc12b813a826300d468140f3814233ba06fc03500fb0f7402a8d02806b01f467f80f30896011c00e813119e6428c20b8dfb102220540f28ec9100a01fc3d690571cc2093406f8ce519f64ec47d8822d006a11e42f08d0107de19141f9844d0a76096206fc41701bd04c6023816d0262331a0b6c0d5174504c6023841703a903ce023807d21fe038e3cc880f19e6428c67f40c58896031203ec44b008e01f4062c2bb199101f603e8597008e340480680bf813a33cc5588ce480fb011c01c801d0bfe3e949238cc919e63eac6724047808e2eba024c22703fa05b482393590a9232a455281c70bbe092c57a4047809249cc05080d919e63394681826b199201f40238cfe80fb09ac6649015270d012606c854919e6010c0798cc904f2340c0248ce5251a33fc94884130261012668180c508521944014804901c633fc2bd80bf03f601f213cd233014103ce13c80f31a0509e606a801d157109de99c8d0084d7035415a42679b1e12946c6425d8a6e449461e424f88224e4a125d0f90f32) (ReplayFast.packedGroup 6 0x1fd4268815d0312048c813849301ce33e46698a0302720a2415840e78c924ab4663407f800215645d7801b02c6178425c853717fe2fb45fe8bf30c9201fc7ce803f088620442a4916b07fa124c2bc90b10006044c0d181a108de41c205ac0e7016903a62778bf481cf00041ee81630bf614dc2278abb082210bc2a1815502ba039c801846b01e9039e25c85370e0e1bec24d8002816b00041ee815702c617f42f08537097202d40c481f709a2060c073856308d61a5424690b1089e115455d846101563da42088baf0026084c0b281b5043a0d34898813b02c22fba05ac00107ba055c0b185fb02d617f42f084b90a6e03640a5821d041a3c440188baf00d602bc05991c10346068406880eb01d208548018123056e1a2c37f80b502a2371c0018733229e0cc42088d1d1a82494c68c4157800214dc631844e829700041ee81630bf605ac01881570626072c022804f009a052a0b5c7b91c8a400a0abc15700d505966698bed19a2120c667415f9e2e00020adcd1700562fea091c1630bc2400c37684d10db633845f78d5d1a42057400f82cf0245055629b84b90306158c383800282a304ec9278bff17da2ff42848bfa829735e417c413b98da31e484a8c7a814b02940004139a2b6280a09acf8b000104c61118a36825b108c5d7405d8062052c16092dd019a07742a4805c825709f458a41058bc60412093c6490bc6477414781270c621fe48634127907e3aec32485e3025a0a3c146844310e1047e296844e823b1954292411b89763dbc7af4113809e07d413281e281e7056c0068ef2818b058c0cf80c51595032e07980cb082240940d340f38176108c97a40cb805e2ebc66480cb1b9209345fa80d51ff6340a034c44d00d1032e0c98ca91992032c09f8bf4819707a41938bf4801703cc0f380cb001504363968f231c5a190c2fa81170255041e268845d210d041611193471dcd03e61e8879d100e1e6400b808108863ac47e640f38036105495683ff1f2a3d4c1f183e503a64e12077c68b0e21039687c8f8100c1038e13685f91e6639a410d40e180a221ec8b392d502361ad2052c26d25be029206fc1f31825031e0cf8acb09c6031610880b0818713140cf829c818302dc8e540bf84da3b84058804d1eca443c0d440b988e63a9c3018196810b1ccc0d18084814302dc229409f9f02028a03ec41303d2404c276807c813b4d3c1528e04812312b4980408d874201c2042c3a1016100b60168a7881072ca4592873d164d00be017800080ff3b244028611013e0f8a03ec03f05d101ee33592ea80d31464205400180023102032c66b056e0b1406b40578ace041202ac00d000e03ea025c19f26a608fa016ca770e7a29d2015c22300f5006600c8d37000202e200ccbc7005600649bf8c190096015c02a802c80af3c442738f3880ab009c79c81ed1e2209949bf804501764b545ec8f6d073d00b601380451e22093405d8649011a46c43d081e5109e01d4103854903920d840e881e080572f1c6ce804b005a08dc6ec802a805b17cc025802d2275012e0008c54809302dc22a40438d62177a017c0b71c7900b679c8fe1028500ae5fb80271f6e07ac79c40198002087413a8627178e00647f48bd7043e088c6278c5d234a156c3549267076a0ae461d8c5318a2316c61b854902be3a9200cc0191e723c4401584e7095100ae10e8fe91e223ce4614822109ce302a00cc045043a02ec79c8019004e01d408885f3227613c40a1801302a20baa00ccf1103b23ce401381ff03d5000e01581428003000c2ff80010091000e0178d010086000c00c802d1b3d010e17980a0805b000c71e80c1178e465c69b86271f8e1ea4409853f1b36141c8518d6b1b0e40041394019a09209240169197013a476c8528091046500060018001013a006201ac66d0bf63fba017c001183e000c000809d003200d4610402b8fca148c00ec4c30da2050a001c003003a3404010c53f19fd007600e84f3004233942ff8049003a4dfc5d78fc707261e9c2578ec919523dc478d8cd88043000c67f801d084e3bfa001c01d010600842ff802b088a010c024800319ca4dec1ec8cc88007104c0019290805700bc01085ff0b2e0074266804919e6339422585e30c8a153c0158c751db610d45d781a725fa05ac042817a805700842cb801d1bfa00ac083402f8042015c2ff8597003a1334017804919e6019420d918309ea1174025802b175e15040c08cd88043008402a80690142340a034c01d05e6340a02ac049004300846808055008600746728177082631d4701804a80ab00747188cc924be061c70140218c4e165c00e84cd1a02008467984a309e9008600e802119ca141c6798437175d008600e804b00423392025cdfd1991008600e84cd18ea33247ff80210186090c0ae84550a5a08e2020c64f259900de2f982a0803b00045fa400f882a0f92005c4971cb6049a001c3e11021000602a80010082000c005837d20290006680801d001e178c02580410006000475784810a92400c26886ed0db6057466c8225243d00060008cc900d2339200ec0410006012c0078627003a2e9400b807d191200dc27b815d1922022412e879880fb000400e8c7f00d301040258003049e32ba000c00f0896010400e825100d2088c43c8ba500d2003c424854900963abc007844b04a2088c43c82750082)) (q (ReplayFast.packedGroup 6 0x642072c0e5029508567fd814a83df033c0f74085810a0f5a104d01302950186030814a81e703cc74a41df805e077a103c0b51e2508066a9814a80ef011403b4079808a01e203ac04500e907f69338bae83d307a40a541fb80a2103a0fcc0291ae5046608c834b02f507d617f816083e7151484341f1883233fa0f7c00d019a0752042c01d010906de289851b036e02c2061c0c309c5078e2f99040833f454490580b08187030c0cf821101610506210818881c300c40f1400181c2000205fc0bf000103160628000810b0214000411b82360002065c14101960002050c0a10001051e0a3800081c7038c00040c181820002024c0490001015e02b80008097012c0004129825200020f5c1411d2d026e04d800083cf0afc00041e3a17200020f0c271000107661a9800083ab0c9400041d382820b3a0e8cf150001073e96f8000839b05048f141cba3de00020e3cf67000107060a086cc837f050489041bb9f1e00020dccec7000106d67b5800083674cdc0004111822200020d8d235000106be96a8000835b06e400041a9a11a00020d3c3c10001068e8b3800083433b84000419f959600020cecc630001066e6e48000832f3bcc000418da19e00020c4d1ad0001061e8eb8000830705048f041819eee00020bdcf0f000102ce0598000809f013c000404d809a00020bbc1411a7905d60a08ccc82db0994000416b84da00020b2c141079105860a083ca82af09a400040e98282082205dc0bb000101160228000816302c400040ad815a0002057c0af0001030e0cf8000816f068c00040a7814e0002055c0ab000102d605b800080a301440004033828234da014c00100522ebc01980b5016e2fd205ac029175e00cc71d8bf4805310a401440338066491c67f40338066022e290814a806700cc0458cfe8067050400080330a9215946648cf31a0221fc0ab408b816a340c0a080010296021c0748cf300a2106c8b3808b1a020cac0e6408b8002106c8b3801700661524329808b0f423874427824d0c1e37242f0851f028502d60a08cc900661524098823b006705040009273175e00cc06180b7248e33fc5fa8d0319922a0405a8cf282b73dbc00040c3a48e052c71d927319fe00cc9258baf17ea340c5408cf28153000498e8e470b2500ce0618033089e106c0378f4524e602a45d7411782820b5416c83ca821b3ccc00040b588363df2046c0010686023405840a99a022fd40a08cc919fe4914679406f9f120002019c5f9006611347be40338002050c05f80b500023e240a080a9034a2c5c29b9273021a00cc23e848507e2059422685392492045c0378cfe822f0504000908d04de35e471f82f91e6201540a185150159043629b92731efa106c0ad40a9962e3df420d8f4507d602a47a0816081530004789872d021a02a405585270a5210f408b86ea82c300047c48161109600020b0d2731e8a3df420d846b17ea2ebc0b5816119fd05ae00b81a5029605ac09f830d0f3e383c6548017095e0c64270875b0eae386467f416b834a47d49a5879d0f2a33fc6a98d8682cb151c0c74161828236446a090131845056e0a08baf017a33fc5fa80e91992404c67941199e0a0002014c001005204620abc1311a0505560a080e882a3050466280d517e1052e664814182820002076c0011e6e03b406b406d80da000209dc2d720cd03ce00084c5033e42140798e58824f0ee40938b7b0e8a2dda093c73f0ea22de2091c34906b2048c3ad875316b1048e1ac8b5b0ec22e52089c34506e1041e00082d705b6066c7c740f5800206747c740eb800201340cd80ac81cf14f422a40c98a5e33f2063c171002e137a061d019000102f600080b71e56000406380c1031902d6000838b1e8a144c799408f803e3ffc1f1880d0f4649d4051883b084a00040cf808e800b0004043819f000a03a4047c0bd1f810016000911d175e33ec262819f000a018e0a68d00800b00042808005199239ec89884a70f42104420c8415109e1f5c2b48cff19e6014420691ad1b92340c2bc824d1ee24bbc093911a800b0014000402b800244745d7801b033e11ac064808f016a3ffc8d580632536336497e815d0616142c3d087f500563324002c0bd000a21ec20a8cf280570004015830f1a06030c68240c988d6032429b90ad17e903260008fff249a2fd205ac46b19f6023e0008087223a2ebc00d819f0a6e400c26891d109d242c436d815d0bc2023c77287990f3a203c40393931766385c20880bd016a01442108dc9199e13740ad40b58926039c03fc5f91a05014e000807f1952140400b813f095e023c3d0879d0f3e213c4038e0f1a02332470b8cff016a104420a80c900a633cc6828cd900a2103420585390b0e160c24d849f0e5e0edc1de40b5802e04fc047879d100e340470b807f19921e844278799195212bc040900720720d0463a8549016a33cc98081391a060b0409a40b5800233fc02884211102340c977911b0c923414269853916c901fe00080bd1a020014208841519e6038422b4003800206cc00180bd1765000e052815f01d202d49c984210822340429b84b900fe46e436d8559175e006c0b185fb0bc203ac0018493020e05740478ee50f32203c0738cd30caa347a075c559175e006c29b84b900fe46e436d81630bc221342a487070dfe085477a913125f23b9c3d0846b1022) (ReplayFast.packedGroup 6 0xc4035817501fa056402c8029021e104422680350296299c11190392262152423592dd0432013427c90a926ba004c25d806d014a033404d8157015e4a5c35740af8b2a1734076409b815e02ca01ac059089a1044018806b02ea03f40ac835d00a210840a9801300da029406680d11da607ec0f98e210266163c0a181d30cd219b401a9131013611ac10d811b09fe055c76687130e7203b2084c5830361040e09d810480db0b7416a82d902da01b207ec059016302d45fa404d801a001c026911915d203f2057d2d30285025667981411a05018e898841124e10166087809500b22ecc0f7811115d20bec03184e920de09841088103000e02ba031c10f012a01640588bb303de018c0888ae903aa001c88c810901bb09840a140b180c60254087811115d20bec169805904060dbc1bc806b254607bc0ea8ff1000e02c488c821101b9018e0318095021e044457482fb05a6080c02c806b254605247f881ef000e02c488c820d26160376275814280c70254087811115d20c2417d82d300b2080c5d980dd00623fc40f7806301624464106820b028613ac2728336817f39440d14099841a050a04ac09502be02640878bf5005205cc6728005017e340a0b9c14b06ba05640628d0082b300a4672413d80520d746808d0319ca031606280ca81bb12fc274820f041a056400680ae813300a40878411085611440c68001041a13a204ac095029602641ae8bf50952037450e89f71f32059450f833919b103767cc814b01320d745fa84a902ca07dc8148a1f011a289c51587491a09025604c8199031227dc04a80dd14223e64814808f1a0a289c50f875f144903760878bf50052016c1608ce51e5a31d204acf99013206640c489f7143a0374266832105ce0acc3f087bd02e604f43ed886d0f162fd40ce8a1f06f21c340d286b7144e483c511809501fe47c20d2ca1f143a06945088307144e1e349078a21144614dc09d81b4834b287c0a5828914490676087808f0186284418181e910c6289a0ccc9ef013206260a5817504462fd20bac35d1a0105a61648e64821f043c05d845482c7009c0f64149815e07541068162827302ec229410f8a76341403c80bb008a06840b48cf30a7602ec0b480a9010a14dc67f8cfd1726340a082c10f15d103960148c8881c333fc20c81a681bf07748ff40cb810e032c00280bb1765032e0658d130be6050c25e84bb0506032c26b8d128197032c13d80a4819705d406a80cb003e020468a93491a2201e477a81050f3212ac9808d8519e9032e29b8cfc818b028c3d0884f01aa192430886db0bc644c4235879907a24c540628ca90a7649b4682822519b1031600f808107a204142238dee80fb194c32680c51a02340c67d8bf502aa114c93280bb18ea01f40708cf2818b0314226864d0b2e00a40ce81a11a050316329864d0cae165c014804917ea34046828d0319f6055422a85ed0356499405d803918ea028c8988a6720721e7423581990a921e549528061032a1bf409082f509320eaa05fc0bf0355030e0dc8160811f06e40fa40639f3201c2029c02f17e900ae00c8d9e8017057c5fa400597ea052c01c80d500160314002400b8016000c67d400b80a6052c06a84cd0016001600283770055014e0a5803901461e7c70780d50a5a018c04781a51952014c95e82930bda114c36d80df0195023e29c814b0146018c682852d0f3e383c0d48d030c9e02140618ca926264af463a88511a0a052c05187a10fae035481c8a5f0a921d0c77b82910372045c98c915a80c714dc67d4039839214dc5fa8cfb0296028c3d0884f01aa113429c8d05007210540f88cf30312068c681851125de018a01cc5390296028c68287a10fae213c06a844d0a6e14b404790390a92039402881b1034601a428880b3028609342f086371f9e340c680864f00720b340a440e58296028c3ce879501aa03946798a0303ca495c09c41c997ea002c0e481db08224e4c67d41db829603541bb802b226107261bb81c8805700ac68041c9899a052c06a8d0100560012072ccff040233ca005c14b01aa000c65480a30f3a201c3ca8799101e3784280844f082244c40658421011e33ec8fa8cf301b2014c257803f0f8e3e542ff800a819700a4533814b01aa104481c8549226211ac001808f19f647d467f805301ca032c17181210bda03fc0cc82c50479070e51880dd13e1013e027816d015d069e20b8d64825f04bc0a7c1ff00e904ae7ac85d321c5041e0a08cfe81eb172c07a40fb87da03ec0958b4681f709fc1408b0881eb076c18380e881af29c402d8b0c819f1134198409384f6033c0b5817b0bf20c6c1158031020e18fc164809300a203d406b81a71cda4b2c26381aa81af0af4018809300523e4c18285912746040203dc045017602b41168029004e01e40e4807b0386083400980d7029e050a032c03101fe03ec12d869900c9080e1808ae880f3009c05d8203044e01e2116c045017602ba114c045004a02b4057807780f2416403b4169817604b42294133845e05a202cc059026503a602c80e880ef01dc5d7407980f22eba03ac075175d04be0978bae83ff07fc5d7407380e62eba101c203175d089e2168bae8047008c5d74025804a2eba05dc0bb175d009e0138bae808b01145d741058c920412112c5ff09f508869318f8480fb01f40a541298252))) (q (q (ReplayFast.packedGroup 6 0x2fd40a580d5000e07945018cf2803b00e405d80070e76014400e832f005a0784038803f024500b61eb819700a9007607a8ead0361006e16c82d301d10036025814a800f0034000800700360cbc01c873b005a14f4014844d0a2600fc00e808d0356052c9b782d91f0a038407d402d800e048c00dc02d006a00e400d844d000e072c39d816525c6011a00dc035001a1cec0e08007024e080c02d801b0105016e003806d00b601fc3a8873f165901fe0038b2a80db01b453f874514f501b63a8873f14f900d639d8397006a0592023c001007202d410b818b01b500fe2268517034500d608c8054805b00b439d81e302c900b639d81650232052c01686550c9e346a016c0010e761cdc003853d010a0d9a00dc05b0059003605d8038800f000401c873b017602d4023902900d2021403f808f006a006c08b81c1060600fc299820307221adc92d80b303363e1c33586750d1a003400384a10b2a040410d8213021610f40368aa915c62b5456d8a9315c22b6456686bf08b218bc953401b8e7601a40478047003500d639d806900fe023c81480390176071c01a8476811f39a40bd90f280ff01a4023873b00fe0d0c00d407f860607aa034c039016a022405d4063845e061a00dc08f0035011e000873b00c6389c01c844d0d761acc71b8e1f0a7a0b541698669011a0434023858f162233fa031c0010072113405d873b00fe14f404b803f011a018c184804700d21d643a68a9080c7000401c873b0a7a113403f8097011a04342ed80630d6e447c0b68221093e068a04bd02902ae02dc8af80b280ff052c000873b0d1a498435b93430a7a0b4c046804700fe01a2046c0550bf206f2033c1e100ce02ca023c0390036113405d8069011a1d0c5ba804714f1023e1a38112811b29dc5b9805b164d01fe3ac82890e9a2cba034c039089a02ec02c8069078e1cfc06b406996921cfc5a5405980b23bda031c73b007200fc0dd80a700d200e422680bb0052052c21580fa80b329bc02d8b0a80ab01c400e8732807f0c0c0b04039807208740e881548073000401f873b00c600e411a805500b201fc0ca87150d160bba03fc00100aa02f439d8059108e05740a5809701420954756807f05121d6450d405580021cec07340398002018c01f873b00aa00e40734085819201d60008cfa80cb00049c88d5880970e9c66c4039800206a401c818f009602141168025025e056a025c00100520cd400281cc80730604025803880ab018c01f806500aa01d4044c029000a339203fc73b14821cfc02c8a4280eb1cec022822d015a06bc03a807f0a36048c0b58e5880ff1cec03a807f065d01d60128075044e08a203fc045015a0094014873b06da0da403f83310a2a0264116407f80021a2c762825a80ab019404480010e7614f4014837300fe1a2c76290291bf20db41ab82d701fe01540ea922b090d022639d808c80cb019439d808900720d540bd819e8113019439d808d010b00040c08217000200a4244838114010196000802909121cec032836d06d2021429e818118ea085c4f689ff141a49bc3a48a08810b00040148381000200a42448a4b14721d3c523406580021cec032853d00ff01fc5218a410e8228ea03fc07f14ca1d6c528407f8e861d3c5274065800200e40c08217141a27fc3a18a0a80c700fc39d81830372059406181bf06c60c0c180806300ca01fc0f7912880ff000401484890e7614f45b682c70702070c63b406580021cec01f806301860c0c0b283630306060412f8065017a085a032c0010e7600fc0c1808f01860c040c081b9037e0704014806480eb1aec184830700e901b6000815d04c501ae59983c4807f01ac01f8a2a80d71cec031c08d00b302140db8454807f289439f87450e9a28a45139213143d00e60008128806b014407a8e6f22bd006e00d81130eb61d3c5cc401b82262d743a08b5a802300a46b8400384460042000c02919ca00a40878039007e1044215800317ea02d4000845080070d74087803f1a0200a4215841919fe050468185e3007232a400d83d1006a057404480030f324c5467e403f82ea002c01f814b24a603140838d02807f00e4654810f0036052c01a815d00b20364927818517ea0224065927520a61e643428175018a153401f813519f100fe407810f099a00fc22092ab07f6179c8324059801600e4654810f07a2052c1ae808701aa032c0028d0118ea051c0354039829600d41ae817d09d22fd401c8d01018a01fa01cc4e90bc2043c01a817d17ea05e40bf814b00520d7420c842b1a0231d467f8cd9096e047468240358052043c02c80b502b203f40ba803504f6052c01c80a30f42213c68180c5223610ac36d8411097e034c05f403580c601440368035195101b60b585f9039e026a01ac05902b202d40878039029603f406a803502ea0f44035cd0318ea119c67e406382ea03f40ac814b044640ec3d0884f00d614ec03180a508d613fc36d911b1a0501ae07e817502b2043c0a5903b0f3a201c00d8cf3082a3f3423584d101c604f201ac17501fa056402c810f00d600c401a80af0a76038c06e804d02a6004c03680cd1da6068c0a5903b0f3a1e544038e1701a2055c14a812101be2ba418487c71f0a33da068c031009a004c068815301da02cc162810301fd037605784e501b903b60188013022a02ca057c44f006b) (ReplayFast.packedGroup 6 0x7e40038091002d00d61e88035001e052c0028e7b0f32020403a8d8f260a362201acd030296001473d87a1109e01d42f180f92235007e1038088801f052c002801f028200d45fa82231a06003c0124035816a4a3a00fc00b000700140018cfe801f00142f18649084206c42c381a31cf604c454387a10a921b6c3eb801f0056079412680430336041491883a3072a003c3bf40059a020014029400f801e0162001c00f000500a6014842a800300048fa403380023672017c001006500b60148cb68057003c1474021801e0a2a00fc00f0521001e0148ce2800b001c68281591a02007c015800503d20082015cd010056052a002ccf3001e052c05187a10fae0a2c126819b000a33fc21081a30a3e0532002c00f0002052c05187a10fae0a440438419000a01f2015c21f006e311a00fc02900ea0fd40458ce50052052c06a8ef50f3a201c2158d01200e31d402b8cfe803300040148d6a802f00a46b6400f801e005c0608bf4802f05640a580d50032003c00b84112072152400f8007029603548a1879d100e003c67f8d051c2e0b0c680401f80020354208913120721a148a18799010e001404080290b2e10841c080d900ea11b4679802f19fa490c2f48d02802f000400c814b001e007c67d8017005a00ac01a81371a0100d600383af1a3900ae003802b1a3d00b60438005002e035467e84ad005a02e4018cd03005f017463a402da2861e6404092430129005e06a91430f42213c3cc8087000a0f440408321002e178c098911b0aa21534016930519f900b600080071a0e111c19f84b10fcd005e0038001002e343c01b8d0a802f001c06a91430f32021c00283d1002e02040158d1d1b4e047c83c85e1028608dc8d2813f02dd00ae01b8d00803f006400f8cff000e052c06a91430f3a1e543d08789002e003c190841903d20854030864d2262017c1bf82ed00760eb43fe886f03ae4bea00fc0070002052c00c80d522861e7440387950f421e2400b8087001e33fc70b841903d20d9410480612262017c2a4854b05da00ec01e801f1a1e0b0c685401f800e00040f48419000a0cb491d8e870f5e20fc2c0807d0b8100660a5800f0176006400f8453004700ac0fe80d501760114056822d082204b401680230152499400d8001005231f47ff848918f22df4639402d8002104422a83230a7a1c1495285491dd900ae0038029006e33c200fc02919ca006411681390822089c00f814b01aa340467f934902d6340a011c001005500660078bf50176008c8ca400f829600640ac815f000a33f4000801919b2003c016815902be14b467d8d0317ea028c3d0884f01aa12b47b880c707763402016c02919ca000400c800f0a5a33640128539005a2fd405180d50f32378403a817119fa12b40638d2f22f20ca463a846b012605140c78193009a071a016c0b5036500960038d04801f00649e0815919b201245fa807501aa3bd43d0884f001e34047b88d02801f01245fa80d519b201d40b8800f004900764078081007e1104553801d248500960f88d0108ea33fa007c62700922fd406a8ef50f3a201c66c8075000a1e7c7078799101e020401480f7028233f46799243007e003c2208aa71a0200760b886e507ee48fa00cc019017608b400dc025008a04bc0d6401980020e9466c800b003205c40438191017601140568163045a056c0ff89f48033000405d80450032068468640158002003400c81b31a1900360ac80d5082249949da85490a3a31d2003c015001a01a467e8001003a00b43cf8e0f006a001c39d8015032a3fac73b80870db6006c75a401d800201a46cc800100d2001c00a873b032a1c543458e89007205941c3801d005e00c474a80cf07f100c639d806901c50076000801d1a1100be000814b00d2001c00a873b02ca050474a80411a1900b601a80390176052c01480871dea028c0a8401d8002165c003873b002a0e1c01c80bb03d2052c0b281950cae3a2438a868b005a00740678b5516160cec6e38e9f01e206ac0288066805b000400a873b000e06547f58e77007202ec0a58035002e00a404386db039a0e9c0028d5900ca336c256801b1fe500760008007002a1cec0ca87150d163a240a5865702ca0cf45a3401b800205745f18bd900623d3a00ac22f00020054003873b00361a5c00e401b8002006c01c80070e76005418b80ef005a438c0e7802f016a0554025402f800e1cec74a81971cb100b60008015000e1cec349801d862e1c4200dc001002a011c39d8007024a0d7c1b18029022e070400d801d03ce1ee200ed0e3038a3054059401b8072001c1a783630156084a00ac00706ea000412380070e161be401780390e7600541d785670c3e17bc00e838d07f2113406780f3005a04ac711836b0621005602a8247005e001c39d805b002a398c00d80390176052c014804b019e01ac06a81de80d7195c1e1841902a1016e0a6843d24f1006e01c80bb000e1cec74a8e59005a006c24a91ba80ab000412380070e7606ac2f68e0506fa02741bd853d03b21242025c06b166a2cfc3af8b3c803b108400e8d84808f0004003873b09a900fe04f9320803b000408481a3194e19ca003c73b003a045c0b2800705fe07040314035816200e200ec039017600740a580b50052001c0f28bf501aa3bd43ce8795006a338c1028f94806b007401c80bb016a)) (q (ReplayFast.packedGroup 3 0x152464c87d7098200ac2d880208003002c0038017000a000c0138001043a074c027816300c6004c0ff80088003002c003800f0006005c01380150a9e00044a7841100ed0056003800f0006002c00f8019005a12bc433801b01c90036003845300a600340178003000e008c00a8cd8801b052c001800700a6114c006802319b1007e0c98016803b09340074017800a001c056400f800608b2003c003017500160228003804a0014005800302950016003806f17ea189c0448159001e052c0028e7b0f3e383c3cc822300ea00a467e8cf320221e1c00e803119b1001e00f815f17ea003c0a580051cf61e640408075006a) (ReplayFast.packedGroup 2 0xc0038027000a00040a74005801e00240ad4001800e003c0028001002e00340018009004e05a457782fb001601dc039807a801700140a980008013000400380ea8003000c03c8007001e000c00b801f001a002c00e8cff004e00040198cc102ee004403b8167082243e482987b50f42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28526 : (runProg 6 (evenMask 217) (s28526,get4 s28526 0) p28526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h80 h82 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1030 82),(R Z4759 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1791,Z6972,Z1791,Z1791⟩,Z2754⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1210,Z5059,Z1210,Z1210⟩,⟨Z2161,Z7238,Z2161,Z2161⟩,(R u57 Z2952 57)⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨(R u91 Z1426 91),(R Z5336 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2382,Z2382⟩,Z3197⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨(R u27 Z1559 27),(R Z5848 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2620 u59 59),Z7765,(R Z2620 u59 59),(R Z2620 u59 59)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,(R Z4805 u8 8),Z1110,Z1110⟩,⟨(R u104 Z1850 104),(R (R Z7020 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R Z322 u8 8),(R Z4008 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1239,Z5099,Z1239,Z1239⟩,⟨(R (R Z2217 u108 108) u123 123),Z7282,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3052⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨Z1500,(R Z5408 u120 120),Z1500,Z1500⟩,⟨Z2424,(R (R Z7636 u44 44) u108 108),Z2424,Z2424⟩,(R Z3232 u59 59)⟩,⟨⟨Z768,(R Z4576 u120 120),Z768,Z768⟩,⟨(R u91 Z1597 91),Z6725,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2652,(R (R Z7823 u44 44) u108 108),Z2652,Z2652⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3786,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,(R Z4857 u8 8),Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u104 Z392 104),Z4080,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u82 Z1350 82),Z5136,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2313 101),(R (R Z7380 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z622,Z4364,Z622,Z622⟩,⟨Z1518,Z5532,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩,⟨⟨(R u82 Z929 82),Z4644,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1650,Z6842,Z1650,Z1650⟩,Z2672,Z3479⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3835,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1181,(R Z4901 u8 8),Z1181,Z1181⟩,⟨(R u121 Z2100 121),Z7167,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2915 57)⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨(R Z2354 u38 38),(R (R Z7442 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3173⟩,⟨⟨Z677,Z4436,Z677,Z677⟩,⟨Z1540,Z5751,Z1540,Z1540⟩,⟨(R u82 Z2577 82),(R (R Z7717 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3283⟩,⟨⟨(R u91 Z982 91),(R Z4712 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1733 u38 38),Z6916,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2700,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,(R Z4765 u8 8),Z1040,Z1040⟩,⟨(R Z1812 u103 103),(R (R Z6985 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2768⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3881,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1219,Z5070,Z1219,Z1219⟩,⟨(R Z2165 u108 108),(R (R Z7250 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z522 27),Z4244,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),Z5363,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2394,(R (R Z7475 u16 16) u80 80),Z2394,Z2394⟩,Z3201⟩,⟨⟨(R Z718 u80 80),Z4528,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1566 27),Z5852,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,(R (R Z7777 u44 44) u108 108),Z2632,Z2632⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1123 85),(R Z4811 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1857 104),Z7024,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2811⟩,⟨⟨Z332,(R Z4024 u8 8),Z332,Z332⟩,⟨(R Z1249 u120 120),Z5108,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z589 u44 44),Z4308,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R Z5414 u120 120),Z1504,Z1504⟩,⟨(R Z2433 u103 103),Z7648,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3239⟩,⟨⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z6782 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2656,(R (R Z7827 u44 44) u108 108),Z2656,Z2656⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1140 82),(R Z4874 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1973 37),(R (R Z7079 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2863⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z5145,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z647,Z4380,Z647,Z647⟩,⟨Z1527,Z5715,Z1527,Z1527⟩,⟨Z2541,Z7678,Z2541,Z2541⟩,Z3271⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4664,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R Z1656 u80 80),(R (R Z6864 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2681,Z3510⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨(R u85 Z1188 85),Z4980,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z7184,Z2112,Z2112⟩,(R u121 Z2932 121)⟩,⟨⟨Z491,(R Z4176 u120 120),Z491,Z491⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2359,(R (R Z7448 u16 16) u80 80),Z2359,Z2359⟩,Z3181⟩,⟨⟨Z681,Z4452,Z681,Z681⟩,⟨Z1544,(R Z5775 u120 120),Z1544,Z1544⟩,⟨Z2581,Z7738,Z2581,Z2581⟩,Z3294⟩,⟨⟨Z1008,Z4728,Z1008,Z1008⟩,⟨Z1752,Z6926,Z1752,Z1752⟩,(R u37 Z2712 37),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1083 85),(R Z4784 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1818,Z6996,Z1818,Z1818⟩,(R Z2777 u38 38)⟩,⟨⟨Z287,(R Z3958 u120 120),Z287,Z287⟩,⟨(R Z1227 u8 8),Z5079,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2169 u108 108),(R (R Z7258 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z546 91),Z4260,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5376,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2409,(R (R Z7479 u16 16) u80 80),Z2409,Z2409⟩,Z3205⟩,⟨⟨(R Z723 u80 80),Z4544,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5863 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2644 u123 123),(R (R Z7781 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3351⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3760,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4829 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z1879 37),Z7030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2828⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4040 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1307,Z5112,Z1307,Z1307⟩,⟨(R u37 Z2287 37),(R (R Z7336 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3096⟩,⟨⟨(R Z612 u80 80),Z4324,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1508,(R Z5460 u120 120),Z1508,Z1508⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z7653 u44 44) u108 108),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,(R Z3258 u123 123)⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R Z4608 u120 120),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨(R Z1631 u16 16),(R (R Z6789 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2660,Z7838,Z2660,Z2660⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z4888 u8 8),Z1158,Z1158⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),Z7131,(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,Z2870⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5161 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2339,(R (R Z7431 u16 16) u80 80),Z2339,Z2339⟩,(R u121 Z3142 121)⟩,⟨⟨Z660,Z4400,Z660,Z660⟩,⟨Z1532,Z5736,Z1532,Z1532⟩,⟨Z2558,Z7693,Z2558,Z2558⟩,Z3275⟩,⟨⟨(R u27 Z941 27),(R Z4680 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6881,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2688,Z3540⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,⟨Z1194,Z5010,Z1194,Z1194⟩,⟨Z2134,(R (R Z7192 u16 16) u80 80),Z2134,Z2134⟩,(R u121 Z2942 121)⟩,⟨⟨Z497,Z4192,Z497,Z497⟩,⟨(R u27 Z1402 27),(R Z5187 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R (R Z7452 u16 16) u80 80),Z2368,Z2368⟩,Z3186⟩,⟨⟨Z691,Z4468,Z691,Z691⟩,⟨Z1548,(R Z5783 u120 120),Z1548,Z1548⟩,⟨(R u82 Z2585 82),(R (R Z7751 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3302⟩,⟨⟨(R u82 Z1016 82),(R Z4742 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1761 u102 102),(R (R Z6936 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u101 Z2734 101),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4796 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1834,(R (R Z7016 u44 44) u108 108),Z1834,Z1834⟩,Z2788⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z3992 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1232,(R Z5084 u120 120),Z1232,Z1232⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7275 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4276,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,(R Z5386 u120 120),Z1483,Z1483⟩,⟨Z2415,(R (R Z7485 u16 16) u80 80),Z2415,Z2415⟩,Z3209⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5871 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2648,(R (R Z7818 u44 44) u108 108),Z2648,Z2648⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1131 85),(R Z4850 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),(R (R Z7053 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2847⟩,⟨⟨Z385,Z4060,Z385,Z385⟩,⟨(R (R Z1331 u18 18) u25 25),Z5127,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u101 Z2304 101),Z7356,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4344,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1512,(R Z5490 u120 120),Z1512,Z1512⟩,⟨(R u104 Z2469 104),(R (R Z7668 u44 44) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u82 Z924 82),Z4624,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1641,(R (R Z6822 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2664,Z7849,Z2664,Z2664⟩,Z3446⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u85 Z1176 85),(R Z4895 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2067 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2880 u40 40)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨(R u91 Z1387 91),Z5172,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2348,Z2348⟩,Z3155⟩,⟨⟨(R Z669 u69 69),Z4416,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,(R Z5747 u120 120),Z1536,Z1536⟩,⟨Z2570,(R (R Z7713 u44 44) u108 108),Z2570,Z2570⟩,Z3279⟩,⟨⟨(R u91 Z967 91),(R Z4696 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6902 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2695 u120 120),Z3563⟩⟩,⟨⟨⟨Z190,Z3866,Z190,Z190⟩,⟨Z1203,(R Z5053 u120 120),Z1203,Z1203⟩,⟨Z2148,(R (R Z7198 u16 16) u80 80),Z2148,Z2148⟩,(R u57 Z2948 57)⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨(R u91 Z1422 91),Z5191,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u102 102),(R (R Z7459 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3193⟩,⟨⟨Z704,Z4492,Z704,Z704⟩,⟨Z1552,Z5787,Z1552,Z1552⟩,⟨Z2594,Z7756,Z2594,Z2594⟩,(R Z3311 u120 120)⟩,⟨⟨(R u82 Z1026 82),(R Z4754 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1773,(R (R Z6941 u16 16) u80 80),Z1773,Z1773⟩,(R u101 (R u85 Z2742 85) 101),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1031 82),(R Z4761 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1799,(R (R Z6975 u44 44) u108 108),Z1799,Z1799⟩,Z2758⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3876,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1212,Z5065,Z1212,Z1212⟩,⟨Z2162,(R (R Z7241 u44 44) u108 108),Z2162,Z2162⟩,(R u57 Z2953 57)⟩,⟨⟨Z510,Z4232,Z510,Z510⟩,⟨(R u91 Z1427 91),Z5341,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2388,Z2388⟩,Z3198⟩,⟨⟨Z715,Z4516,Z715,Z715⟩,⟨(R u27 Z1560 27),(R Z5849 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,Z7766,Z2623,Z2623⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨(R u104 Z1851 104),(R (R Z7021 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2804 u102 102)⟩,⟨⟨(R Z323 u8 8),(R Z4012 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1241,Z5104,Z1241,Z1241⟩,⟨(R (R Z2219 u108 108) u123 123),Z7283,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z567,Z4296,Z567,Z567⟩,⟨Z1501,Z5409,Z1501,Z1501⟩,⟨(R Z2429 u103 103),Z7643,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R Z3233 u59 59)⟩,⟨⟨Z770,Z4580,Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z6733 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2653,(R (R Z7824 u44 44) u108 108),Z2653,Z2653⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,(R Z4858 u8 8),Z1137,Z1137⟩,⟨(R u37 Z1970 37),(R (R Z7076 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u104 Z395 104),Z4084,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u82 Z1351 82),Z5139,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2316 101),Z7392,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z640,Z4368,Z640,Z640⟩,⟨Z1519,(R Z5547 u120 120),Z1519,Z1519⟩,⟨(R u121 Z2519 121),Z7674,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3268⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4648,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1653 u80 80),Z6843,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2675,Z3483⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3839,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1183,(R Z4902 u8 8),Z1183,Z1183⟩,⟨(R u121 Z2102 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2923 57)⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),(R (R Z7444 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3174⟩,⟨⟨Z678,Z4440,Z678,Z678⟩,⟨Z1541,Z5752,Z1541,Z1541⟩,⟨Z2578,Z7719,Z2578,Z2578⟩,Z3284⟩,⟨⟨(R Z985 u81 81),(R Z4716 u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1734 u38 38),(R (R Z6917 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u37 Z2703 37),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),(R Z4766 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1813 u103 103),Z6986,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2771⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3883,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z5072,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2166 u108 108),Z7251,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z531 27),Z4248,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R Z5369 u120 120),Z1447,Z1447⟩,⟨Z2401,(R (R Z7476 u16 16) u80 80),Z2401,Z2401⟩,Z3202⟩,⟨⟨(R Z719 u80 80),Z4532,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1570 27),(R Z5853 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2639,(R (R Z7778 u44 44) u108 108),Z2639,Z2639⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1124 85),(R Z4812 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1860,Z7026,Z1860,Z1860⟩,Z2813⟩,⟨⟨Z334,(R Z4028 u8 8),Z334,Z334⟩,⟨(R Z1250 u120 120),Z5109,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2276,(R (R Z7301 u16 16) u80 80),Z2276,Z2276⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4312,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1505,Z5415,Z1505,Z1505⟩,⟨(R Z2434 u103 103),Z7649,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3240⟩,⟨⟨(R Z774 u80 80),Z4596,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1628,(R (R Z6783 u16 16) u80 80),Z1628,Z1628⟩,⟨Z2657,(R (R Z7828 u44 44) u108 108),Z2657,Z2657⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z4875 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R (R Z7080 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2864⟩,⟨⟨(R u1 Z417 1),(R Z4108 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1364 27),Z5146,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2325,(R (R Z7428 u16 16) u80 80),Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z654,Z4384,Z654,Z654⟩,⟨Z1528,Z5716,Z1528,Z1528⟩,⟨Z2544,Z7683,Z2544,Z2544⟩,Z3272⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4668,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1657 u80 80),(R (R Z6865 u44 44) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2682,Z3512⟩⟩,⟨⟨⟨Z181,Z3858,Z181,Z181⟩,⟨(R u85 Z1189 85),Z4988,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z7187,Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨Z492,Z4180,Z492,Z492⟩,⟨(R u27 Z1399 27),Z5182,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,(R (R Z7449 u16 16) u80 80),Z2361,Z2361⟩,Z3182⟩,⟨⟨Z688,(R Z4456 u120 120),Z688,Z688⟩,⟨Z1545,Z5776,Z1545,Z1545⟩,⟨(R u82 Z2582 82),(R (R Z7748 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3296⟩,⟨⟨(R Z1011 u18 18),Z4732,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1753,Z6931,Z1753,Z1753⟩,(R u37 Z2714 37),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3645,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4793 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1821,Z6997,Z1821,Z1821⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z294 u69 69),(R Z3980 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1228,Z5081,Z1228,Z1228⟩,⟨Z2170,(R (R Z7272 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z548 91),Z4264,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1475 85),Z5377,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2411,(R (R Z7480 u16 16) u80 80),Z2411,Z2411⟩,Z3206⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z5865 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2645 u123 123),Z7787,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4836 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z1881 37),Z7033,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2829⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4044 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1328 u18 18) u25 25),Z5113,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u37 Z2290 37),Z7343,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4328,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨(R (R Z2458 u16 16) u44 44),Z7654,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u82 Z920 82),Z4612,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1632 u16 16),(R (R Z6790 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2661,Z7840,Z2661,Z2661⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4890 u8 8) u120 120),Z1167,Z1167⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z7139,(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,Z2872⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z5162,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R (R Z7432 u16 16) u80 80),Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z665 u69 69),Z4404,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1533,Z5737,Z1533,Z1533⟩,⟨Z2562,Z7696,Z2562,Z2562⟩,Z3276⟩,⟨⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6891,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2689,Z3545⟩⟩,⟨⟨⟨Z187,Z3862,Z187,Z187⟩,⟨Z1199,Z5011,Z1199,Z1199⟩,⟨Z2135,(R (R Z7193 u16 16) u80 80),Z2135,Z2135⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z498,Z4196,Z498,Z498⟩,⟨(R u27 Z1403 27),(R Z5188 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2371,Z2371⟩,Z3187⟩,⟨⟨(R Z694 u16 16),Z4472,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1549,(R Z5784 u120 120),Z1549,Z1549⟩,⟨(R u82 Z2586 82),(R (R Z7752 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3303⟩,⟨⟨(R u82 Z1018 82),(R Z4751 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1763 u102 102),(R (R Z6937 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u101 (R u85 Z2736 85) 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4797 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u104 Z1845 104),(R (R Z7017 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2797⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z3996 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1233,Z5085,Z1233,Z1233⟩,⟨Z2207,(R (R Z7276 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4280,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),Z5403,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2418,(R (R Z7486 u16 16) u80 80),Z2418,Z2418⟩,Z3210⟩,⟨⟨Z761,Z4564,Z761,Z761⟩,⟨(R u91 Z1591 91),Z5872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,(R (R Z7819 u44 44) u108 108),Z2649,Z2649⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1132 82),(R Z4852 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1899 101),Z7062,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2850⟩,⟨⟨(R u104 Z386 104),Z4064,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u82 Z1344 82),Z5131,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2307 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4348,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1513,(R Z5503 u120 120),Z1513,Z1513⟩,⟨(R u104 Z2475 104),(R (R Z7669 u44 44) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3264⟩,⟨⟨(R u82 Z925 82),Z4628,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1643,Z6829,Z1643,Z1643⟩,Z2665,Z3449⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨(R u85 Z1177 85),(R (R Z4898 u8 8) u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2070 57),Z7159,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2881⟩,⟨⟨Z463,Z4148,Z463,Z463⟩,⟨(R u91 Z1388 91),Z5173,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),(R (R Z7438 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨(R Z670 u69 69),Z4424,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1537,(R Z5748 u120 120),Z1537,Z1537⟩,⟨(R u82 Z2571 82),(R (R Z7714 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3280⟩,⟨⟨(R u91 Z971 91),Z4700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6907,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2696 u120 120),Z3564⟩⟩,⟨⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1205,Z5054,Z1205,Z1205⟩,⟨Z2150,(R (R Z7199 u16 16) u80 80),Z2150,Z2150⟩,(R u57 Z2949 57)⟩,⟨⟨Z506,Z4216,Z506,Z506⟩,⟨(R u91 Z1423 91),Z5192,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u102 102),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3194⟩,⟨⟨Z705,(R Z4500 u120 120),Z705,Z705⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨Z2600,Z7759,Z2600,Z2600⟩,(R Z3312 u120 120)⟩,⟨⟨(R u82 Z1027 82),(R Z4755 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1787,(R (R Z6942 u16 16) u80 80),Z1787,Z1787⟩,(R u101 (R u85 Z2745 85) 101),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,(R Z4762 u8 8),Z1034,Z1034⟩,⟨Z1801,Z6976,Z1801,Z1801⟩,Z2764⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3879,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1214,Z5066,Z1214,Z1214⟩,⟨Z2163,Z7242,Z2163,Z2163⟩,(R u57 Z2954 57)⟩,⟨⟨Z511,Z4236,Z511,Z511⟩,⟨(R u91 Z1428 91),(R Z5348 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z2389,Z2389⟩,Z3199⟩,⟨⟨Z716,Z4520,Z716,Z716⟩,⟨(R u27 Z1564 27),Z5850,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2626,Z7767,Z2626,Z2626⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z4809 u8 8) u120 120),Z1115,Z1115⟩,⟨Z1854,Z7022,Z1854,Z1854⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨(R Z324 u8 8),(R Z4016 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1244,Z5106,Z1244,Z1244⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7296 u16 16) u80 80),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3074 u59 59)⟩,⟨⟨Z579,(R Z4300 u120 120),Z579,Z579⟩,⟨Z1502,(R Z5412 u120 120),Z1502,Z1502⟩,⟨(R Z2430 u103 103),(R (R Z7645 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z771 u80 80),Z4584,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R (R Z6757 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2654,(R (R Z7825 u44 44) u108 108),Z2654,Z2654⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1138 82),(R Z4863 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1971 37),(R (R Z7077 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2860⟩,⟨⟨(R u104 Z398 104),Z4088,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u82 Z1353 82),Z5141,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2317 101),(R (R Z7424 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z642,Z4372,Z642,Z642⟩,⟨Z1524,Z5599,Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z7675,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3269⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4652,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1654,(R (R Z6849 u44 44) u108 108),Z1654,Z1654⟩,Z2676,Z3508⟩⟩,⟨⟨⟨Z172,Z3840,Z172,Z172⟩,⟨(R u85 Z1186 85),(R Z4903 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2106 121),Z7178,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z486,Z4168,Z486,Z486⟩,⟨(R u27 Z1396 27),(R Z5179 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2356,Z2356⟩,Z3178⟩,⟨⟨Z679,Z4444,Z679,Z679⟩,⟨Z1542,(R Z5770 u120 120),Z1542,Z1542⟩,⟨Z2579,(R (R Z7734 u44 44) u108 108),Z2579,Z2579⟩,Z3291⟩,⟨⟨Z989,(R Z4720 u120 120),Z989,Z989⟩,⟨(R Z1735 u38 38),Z6922,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 Z2706 37),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1072 85),(R Z4767 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1814 u103 103),(R (R Z6994 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2774 u38 38)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3884,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z5074,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2167 u108 108),Z7253,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z541 91),Z4252,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5371,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2405,(R (R Z7477 u16 16) u80 80),Z2405,Z2405⟩,Z3203⟩,⟨⟨(R Z720 u80 80),Z4536,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1571 27),Z5854,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2641 u123 123),(R (R Z7779 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3339⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3756,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u85 Z1125 85),(R Z4826 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 Z1863 104),Z7027,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2815⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4032 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R Z1252 u120 120),Z5110,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z2278 37),(R (R Z7303 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3089⟩,⟨⟨Z593,Z4316,Z593,Z593⟩,⟨Z1506,Z5416,Z1506,Z1506⟩,⟨Z2435,Z7650,Z2435,Z2435⟩,Z3245⟩,⟨⟨(R Z775 u80 80),Z4600,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6784 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2658,(R (R Z7830 u44 44) u108 108),Z2658,Z2658⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z4886 u8 8),Z1148,Z1148⟩,⟨(R u104 Z2055 104),(R (R Z7111 u44 44) u108 108),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z2866⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1371 27),Z5158,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2329,(R (R Z7429 u16 16) u80 80),Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨Z656,Z4388,Z656,Z656⟩,⟨Z1529,(R Z5734 u120 120),Z1529,Z1529⟩,⟨Z2547,(R (R Z7690 u44 44) u108 108),Z2547,Z2547⟩,Z3273⟩,⟨⟨Z936,Z4672,Z936,Z936⟩,⟨(R Z1658 u80 80),(R (R Z6866 u44 44) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2683,Z3515⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,⟨(R u85 Z1190 85),Z5003,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2122,(R (R Z7190 u16 16) u80 80),Z2122,Z2122⟩,(R u121 Z2939 121)⟩,⟨⟨Z495,Z4184,Z495,Z495⟩,⟨(R u27 Z1400 27),(R Z5183 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,(R (R Z7450 u16 16) u80 80),Z2365,Z2365⟩,Z3183⟩,⟨⟨Z689,Z4460,Z689,Z689⟩,⟨Z1546,(R Z5779 u120 120),Z1546,Z1546⟩,⟨(R u82 Z2583 82),(R (R Z7749 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3297⟩,⟨⟨(R Z1013 u18 18),(R Z4733 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1759 u102 102),(R (R Z6934 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u101 Z2729 101),Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4794 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1822,Z7000,Z1822,Z1822⟩,(R Z2779 u38 38)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z3984 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1229,Z5082,Z1229,Z1229⟩,⟨Z2181,(R (R Z7273 u44 44) u108 108),Z2181,Z2181⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),Z4268,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1481 85),(R Z5378 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2412,(R (R Z7481 u16 16) u80 80),Z2412,Z2412⟩,Z3207⟩,⟨⟨Z737,Z4552,Z737,Z737⟩,⟨(R u91 Z1585 91),(R Z5869 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2646 u123 123),Z7792,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3353⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3763,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 Z1129 85),(R Z4838 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),(R (R Z7038 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2830⟩,⟨⟨Z382,(R Z4048 u8 8),Z382,Z382⟩,⟨(R (R Z1329 u18 18) u25 25),Z5114,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u37 Z2291 37),(R (R Z7346 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4332,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z7656,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u82 Z921 82),Z4616,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1634,(R (R Z6792 u16 16) u80 80),Z1634,Z1634⟩,⟨Z2662,Z7843,Z2662,Z2662⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),(R Z4891 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R Z7152 u44 44) u108 108),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,Z2874⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z5165,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,(R (R Z7434 u16 16) u80 80),Z2342,Z2342⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z666 u69 69),(R Z4408 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1534,(R Z5739 u120 120),Z1534,Z1534⟩,⟨(R Z2563 u18 18),(R (R Z7698 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3277⟩,⟨⟨(R u27 Z951 27),Z4688,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2693,Z3546⟩⟩,⟨⟨⟨Z188,Z3863,Z188,Z188⟩,⟨Z1201,(R Z5051 u120 120),Z1201,Z1201⟩,⟨(R Z2138 u44 44),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2946⟩,⟨⟨Z499,Z4204,Z499,Z499⟩,⟨(R u27 Z1404 27),(R Z5189 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R (R Z7456 u16 16) u80 80),Z2374,Z2374⟩,Z3188⟩,⟨⟨Z702,Z4476,Z702,Z702⟩,⟨Z1550,(R Z5785 u120 120),Z1550,Z1550⟩,⟨(R u82 Z2587 82),(R (R Z7753 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3306⟩,⟨⟨(R u82 Z1019 82),(R Z4752 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1765,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1765,Z1765⟩,(R u101 Z2738 101),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z4800 u8 8),Z1095,Z1095⟩,⟨Z1847,(R (R Z7018 u44 44) u108 108),Z1847,Z1847⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨Z300,(R Z4000 u8 8),Z300,Z300⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨Z2211,Z7279,Z2211,Z2211⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1493 85),(R Z5404 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2420,(R (R Z7487 u16 16) u80 80),Z2420,Z2420⟩,Z3211⟩,⟨⟨Z764,Z4568,Z764,Z764⟩,⟨(R u91 Z1592 91),Z6721,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2650,(R (R Z7820 u44 44) u108 108),Z2650,Z2650⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3783,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1134 82),(R (R Z4855 u8 8) u120 120),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1901 101),(R (R Z7071 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u104 Z389 104),Z4072,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u82 Z1347 82),(R Z5134 u120 120),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2310 101),(R (R Z7378 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨Z618,(R Z4356 u120 120),Z618,Z618⟩,⟨Z1515,(R Z5505 u120 120),Z1515,Z1515⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7670 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3265⟩,⟨⟨(R u82 Z926 82),Z4632,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1645,(R (R Z6832 u44 44) u108 108),Z1645,Z1645⟩,Z2666,Z3456⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3830,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1178 85),(R (R Z4899 u8 8) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),Z7160,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2884 u40 40)⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨(R u91 Z1390 91),(R Z5174 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R (R Z7440 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3160⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨Z1538,(R Z5749 u120 120),Z1538,Z1538⟩,⟨Z2573,(R (R Z7715 u44 44) u108 108),Z2573,Z2573⟩,Z3281⟩,⟨⟨(R u91 Z979 91),Z4704,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,(R (R Z6910 u44 44) u108 108),Z1712,Z1712⟩,(R Z2698 u120 120),Z3566⟩⟩,⟨⟨⟨Z192,Z3873,Z192,Z192⟩,⟨Z1206,Z5055,Z1206,Z1206⟩,⟨Z2152,(R (R Z7200 u16 16) u80 80),Z2152,Z2152⟩,(R u57 Z2950 57)⟩,⟨⟨Z507,Z4220,Z507,Z507⟩,⟨(R u91 Z1424 91),(R Z5323 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3195⟩,⟨⟨Z706,Z4504,Z706,Z706⟩,⟨(R u27 Z1554 27),(R Z5807 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2616 u59 59),Z7763,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3313⟩,⟨⟨(R u82 Z1028 82),(R Z4756 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1788,(R (R Z6943 u16 16) u80 80),Z1788,Z1788⟩,(R u101 (R u85 Z2746 85) 101),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R (R Z4764 u8 8) u120 120),Z1035,Z1035⟩,⟨Z1811,Z6982,Z1811,Z1811⟩,Z2766⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1216,(R Z5069 u120 120),Z1216,Z1216⟩,⟨(R Z2164 u108 108),Z7244,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z518 27),(R Z4240 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R Z5359 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R (R Z7474 u16 16) u80 80),Z2392,Z2392⟩,Z3200⟩,⟨⟨Z717,Z4524,Z717,Z717⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2630,(R (R Z7776 u44 44) u108 108),Z2630,Z2630⟩,Z3322⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3746,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4810 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u104 Z1856 104),Z7023,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2806⟩,⟨⟨Z331,(R Z4020 u8 8),Z331,Z331⟩,⟨Z1248,Z5107,Z1248,Z1248⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7297 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4304,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1503,(R Z5413 u120 120),Z1503,Z1503⟩,⟨(R Z2432 u103 103),Z7646,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z772 u80 80),Z4588,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1621,(R (R Z6772 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2655,(R (R Z7826 u44 44) u108 108),Z2655,Z2655⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1139 82),(R Z4869 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1972 37),(R (R Z7078 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2861⟩,⟨⟨(R Z400 u80 80),Z4096,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1356 u89 89),(R Z5144 u120 120),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7425 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z643,Z4376,Z643,Z643⟩,⟨Z1526,(R Z5713 u120 120),Z1526,Z1526⟩,⟨(R Z2537 u81 81),Z7676,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3270⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4660 u120 120),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1655 u80 80),(R (R Z6863 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2677,Z3509⟩⟩,⟨⟨⟨Z175,Z3841,Z175,Z175⟩,⟨(R u85 Z1187 85),Z4910,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2109 121),Z7182,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2358,(R (R Z7447 u16 16) u80 80),Z2358,Z2358⟩,Z3180⟩,⟨⟨Z680,Z4448,Z680,Z680⟩,⟨Z1543,Z5774,Z1543,Z1543⟩,⟨(R u82 Z2580 82),Z7735,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3293⟩,⟨⟨Z1006,Z4724,Z1006,Z1006⟩,⟨(R Z1737 u38 38),(R (R Z6925 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 Z2708 37),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1077 85),(R Z4774 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1817 u103 103),Z6995,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2776 u38 38)⟩,⟨⟨(R Z272 u38 38),Z3885,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1225 u8 8),Z5077,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2168,Z7254,Z2168,Z2168⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z544 91),Z4256,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1470 u25 25),Z5372,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2406,(R (R Z7478 u16 16) u80 80),Z2406,Z2406⟩,Z3204⟩,⟨⟨(R Z721 u80 80),(R Z4540 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1572 27),(R Z5857 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u123 123),(R (R Z7780 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4827 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1868 u108 108),Z7028,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2824⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z4036 u8 8) u120 120),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R Z1253 u120 120),(R Z5111 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u37 Z2285 37),(R (R Z7305 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3093⟩,⟨⟨Z605,Z4320,Z605,Z605⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨Z2438,Z7651,Z2438,Z2438⟩,Z3247⟩,⟨⟨Z776,Z4604,Z776,Z776⟩,⟨(R Z1630 u16 16),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2659,Z7837,Z2659,Z2659⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z4887 u8 8),Z1154,Z1154⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),Z7122,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,Z2868⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z5159,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2335,(R (R Z7430 u16 16) u80 80),Z2335,Z2335⟩,(R u121 Z3138 121)⟩,⟨⟨Z657,Z4396,Z657,Z657⟩,⟨Z1530,Z5735,Z1530,Z1530⟩,⟨Z2553,Z7691,Z2553,Z2553⟩,Z3274⟩,⟨⟨(R u27 Z938 27),Z4676,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1659,Z6878,Z1659,Z1659⟩,Z2687,Z3536⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨Z1193,(R Z5008 u120 120),Z1193,Z1193⟩,⟨Z2126,(R (R Z7191 u16 16) u80 80),Z2126,Z2126⟩,(R u121 Z2940 121)⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨(R u27 Z1401 27),Z5184,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,(R (R Z7451 u16 16) u80 80),Z2367,Z2367⟩,Z3184⟩,⟨⟨Z690,Z4464,Z690,Z690⟩,⟨Z1547,Z5780,Z1547,Z1547⟩,⟨Z2584,(R (R Z7750 u44 44) u108 108),Z2584,Z2584⟩,Z3300⟩,⟨⟨Z1014,(R Z4736 u8 8),Z1014,Z1014⟩,⟨(R Z1760 u102 102),(R (R Z6935 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u101 Z2732 101),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4795 u8 8) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1828,(R (R Z7002 u44 44) u108 108),Z1828,Z1828⟩,Z2784⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z3988 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1230,Z5083,Z1230,Z1230⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7274 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4272,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1482 85),Z5379,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2414,(R (R Z7484 u16 16) u80 80),Z2414,Z2414⟩,Z3208⟩,⟨⟨Z739,Z4556,Z739,Z739⟩,⟨(R u91 Z1586 91),(R Z5870 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,Z7794,Z2647,Z2647⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨(R u85 Z1130 85),(R Z4847 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7047,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2845⟩,⟨⟨(R u104 Z383 104),Z4052,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1330 u25 25),Z5116,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2296 37),(R (R Z7355 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z615 u108 108),Z4336,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1511,(R Z5469 u120 120),Z1511,Z1511⟩,⟨(R u104 Z2463 104),(R (R Z7667 u44 44) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u82 Z922 82),Z4620,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1636,Z6819,Z1636,Z1636⟩,⟨Z2663,Z7844,Z2663,Z2663⟩,Z3443⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨(R u85 Z1175 85),(R (R Z4894 u8 8) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R Z7153 u44 44) u108 108),(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,Z2877⟩,⟨⟨(R Z455 u89 89),Z4140,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1381 91),Z5171,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,(R (R Z7435 u16 16) u80 80),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),Z4412,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1535,(R Z5743 u120 120),Z1535,Z1535⟩,⟨Z2568,(R (R Z7712 u44 44) u108 108),Z2568,Z2568⟩,Z3278⟩,⟨⟨(R u27 Z954 27),Z4692,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6895,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2694 u120 120),Z3550⟩⟩,⟨⟨⟨Z189,Z3864,Z189,Z189⟩,⟨Z1202,(R Z5052 u120 120),Z1202,Z1202⟩,⟨(R Z2140 u44 44),(R (R Z7196 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z501,Z4208,Z501,Z501⟩,⟨(R u91 Z1421 91),Z5190,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u102 102),(R (R Z7457 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3192⟩,⟨⟨Z703,Z4480,Z703,Z703⟩,⟨Z1551,Z5786,Z1551,Z1551⟩,⟨Z2588,Z7754,Z2588,Z2588⟩,Z3309⟩,⟨⟨Z1025,(R Z4753 u8 8),Z1025,Z1025⟩,⟨Z1770,(R (R Z6940 u16 16) u80 80),Z1770,Z1770⟩,(R u101 Z2740 101),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R Z4802 u8 8),Z1109,Z1109⟩,⟨Z1848,(R (R Z7019 u44 44) u108 108),Z1848,Z1848⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨(R Z321 u8 8),(R Z4004 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1238,Z5087,Z1238,Z1238⟩,⟨Z2214,Z7280,Z2214,Z2214⟩,Z2998⟩,⟨⟨Z560,Z4288,Z560,Z560⟩,⟨(R Z1496 u89 89),Z5405,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2421,(R (R Z7488 u16 16) u80 80),Z2421,Z2421⟩,Z3219⟩,⟨⟨Z765,Z4572,Z765,Z765⟩,⟨(R u91 Z1596 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,(R (R Z7821 u44 44) u108 108),Z2651,Z2651⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3784,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R Z4856 u8 8),Z1135,Z1135⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z7072 u16 16) u80 80),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z391,Z4076,Z391,Z391⟩,⟨(R u82 Z1348 82),Z5135,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2311 101),(R (R Z7379 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨Z1516,Z5507,Z1516,Z1516⟩,⟨(R u57 Z2490 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3266⟩,⟨⟨(R u82 Z927 82),(R Z4636 u120 120),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1647,(R (R Z6841 u44 44) u108 108),Z1647,Z1647⟩,Z2667,Z3463⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3833,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1180,(R (R Z4900 u8 8) u120 120),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z7163,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2885 u40 40)⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5175,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2353 u38 38),(R (R Z7441 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3172⟩,⟨⟨Z676,Z4432,Z676,Z676⟩,⟨Z1539,Z5750,Z1539,Z1539⟩,⟨(R u82 Z2574 82),(R (R Z7716 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3282⟩,⟨⟨(R u91 Z980 91),Z4708,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,Z6913,Z1726,Z1726⟩,(R Z2699 u120 120),Z3568⟩⟩,⟨⟨⟨Z193,Z3874,Z193,Z193⟩,⟨Z1208,Z5056,Z1208,Z1208⟩,⟨Z2160,(R (R Z7231 u44 44) u108 108),Z2160,Z2160⟩,(R u57 Z2951 57)⟩,⟨⟨Z508,Z4224,Z508,Z508⟩,⟨(R u91 Z1425 91),Z5330,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3196⟩,⟨⟨Z707,Z4508,Z707,Z707⟩,⟨(R u27 Z1558 27),(R Z5847 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2618 u59 59),Z7764,(R Z2618 u59 59),(R Z2618 u59 59)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u82 Z1029 82),(R Z4757 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1789,(R (R Z6944 u16 16) u80 80),Z1789,Z1789⟩,Z2753,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28526 ok28526)
