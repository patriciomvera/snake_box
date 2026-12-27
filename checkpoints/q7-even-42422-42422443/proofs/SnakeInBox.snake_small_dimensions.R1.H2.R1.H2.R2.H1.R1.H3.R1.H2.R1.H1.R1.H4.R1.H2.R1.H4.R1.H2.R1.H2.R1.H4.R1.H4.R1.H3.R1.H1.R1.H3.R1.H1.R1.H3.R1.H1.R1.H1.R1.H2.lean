import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s41521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 130851816718356) (lf 57349)) (node (lf 88255274414894044227608580) (lf 1135014320561684532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 783720900679024684) (lf 1564735) (lf 1564735)) (node (lf 68727060930605) (lf 135804450734122) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342520453) (lf 3178841) (lf 1062934181703254042) (lf 11342520453)) (node (lf 59927477723173) (lf 1144050657881211000) (lf 59927477723173) (lf 59927477723173)) (node (lf 876621) (lf 9150611983537613340730) (lf 876621) (lf 876621)) (node (lf 2056403) (lf 108860778528776) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657363) (lf 3359103) (lf 140753058660456) (lf 86321931657363)) (node (lf 105564995944616) (lf 9371972893730832941080) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376104027) (lf 98415418212360) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 140746884644876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073901723) (lf 107212987826206) (lf 8560280138883256778800) (lf 120409073901723)) (node (lf 12416524441) (lf 8412526032412612132894) (lf 12416524441) (lf 12416524441)) (node (lf 7047258149) (lf 974890) (lf 7047258149) (lf 7047258149)) (node (lf 70926621089857) (lf 9445399576558056931342) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335435) (lf 3408175) (lf 1071938082556952596) (lf 1335435)) (node (lf 26940786647049) (lf 1026926277485690944) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 9371900847131911159852) (lf 12819325087) (lf 12819325087)) (node (lf 138554371768492) (lf 1112519961656279088) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 85771370446980) (lf 3318163) (lf 720938) (lf 85771370446980)) (node (lf 61026184060943) (lf 7895963151853741735960) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 1116998268758130752) (lf 7449731143) (lf 7449731143)) (node (lf 7852433461) (lf 990866690986557448) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 1026904287253135384) (lf 103359999082532) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 8486258964412544385052) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 98415686647820) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768237) (lf 999876089398771724) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86322065875085) (lf 1026913083346157608) (lf 9445795924111591833670) (lf 86322065875085)) (node (lf 35738222026805) (lf 9298185920734395400222) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777123) (lf 14764703795) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260675) (lf 130851414065166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 303109) (lf 3506491) (lf 8707854076080038838292) (lf 303109)) (node (lf 828759099802173576) (lf 1117009268907638868) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197744817) (lf 9150422825756193669166) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407344877742) (lf 1112518865097424988) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288457229) (lf 3309933) (lf 108864268189756) (lf 3288457229)) (node (lf 1071961176731410598) (lf 9371720692151699734552) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672078421) (lf 1144030862041284692) (lf 64327672078421) (lf 64327672078421)) (node (lf 2040055) (lf 78074720927756) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 837755301926486044) (lf 1153049056546455588) (lf 1253401)) (node (lf 1564857) (lf 9297942725255005323292) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 98415820439566) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8117459182130410602508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636696870927) (lf 1026915282369413164) (lf 8707908159957497610334) (lf 34636696870927)) (node (lf 33538661785629) (lf 8412526037910170271784) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642341) (lf 15972884590) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326221) (lf 8560081961807954444302) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 130852219371546) (lf 10134560903)) (node (lf 33538393350187) (lf 1117018065000661092) (lf 33538393350187) (lf 33538393350187)) (node (lf 178127595208708) (lf 9298023803242437673012) (lf 178127595208708) (lf 178127595208708)) (node (lf 13577380161132323209264) (lf 6936615357632695353352) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161191059) (lf 3506547) (lf 14898937944) (lf 14161191059)) (node (lf 62125695672361) (lf 9298023787849274884120) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 1144052852273938544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933496) (lf 6936669403027247153164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165338640520) (lf 756691608145297438) (lf 122052099637290) (lf 101165338640520)) (node (lf 3825639465) (lf 1026906484464451612) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 10335182874) (lf 1827037) (lf 1827037)) (node (lf 140204578824415) (lf 8781650055176219508748) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1335331) (lf 1035935128356700206) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 954855487496159272) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712016041) (lf 135804584968228) (lf 16712016041) (lf 16712016041)) (node (lf 3326229) (lf 693635708891643924) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3375401) (lf 891794094777729044) (lf 155655)) (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 110016382146554406048989228) (lf 127555362160682) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 106507) (lf 3490139) (lf 12616957988) (lf 106507)) (node (lf 130304812916909) (lf 7084252369413516525592) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 1135009369001164858) (lf 1925315) (lf 1925315)) (node (lf 1728691) (lf 127552476479496) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 3473791) (lf 96760244813860) (lf 99516339658901)) (node (lf 417827) (lf 1143997876692451352) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 806222408020246540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 76971719819276) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618172539877081226) (lf 1135014319085289502) (lf 8707863098672456384560) (lf 8043618172539877081226)) (node (lf 1531963) (lf 7084387480700872769566) (lf 1531963) (lf 1531963)) (node (lf 134706081112293) (lf 11812134960) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002305) (lf 8117261024846317568014) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597603) (lf 3309873) (lf 8191147083631627206676) (lf 1597603)) (node (lf 57727112224777) (lf 107215269527616) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325151) (lf 1026915280557473836) (lf 17114325151) (lf 17114325151)) (node (lf 62129856897071) (lf 1044938474622779443) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171471) (lf 3457381) (lf 15838576682) (lf 1171471)) (node (lf 61026049810447) (lf 9150341748868272947224) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449731087) (lf 9372062987713613070400) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 7305757404690416893960) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 107212585173016) (lf 1062958370958917668) (lf 5838675991)) (node (lf 1098981675520925874) (lf 6420241642551826022428) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492372788973043740) (lf 1044933529236733964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 1152998479011069964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 107213658914856) (lf 1071977664975962200) (lf 121506572230797)) (node (lf 33539064504365) (lf 7084324435803647606824) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394310) (lf 14898937907) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 846754799298052110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81373256810629) (lf 3375425) (lf 9445795896623801139220) (lf 81373256810629)) (node (lf 8560118009301034123400) (lf 1026938375871692886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197695665) (lf 9371810776238875213870) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084202605) (lf 1112518865231642718) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1225005487863463944) (lf 3244399) (lf 127555966140476) (lf 1225005487863463944)) (node (lf 1071961176664227982) (lf 7896017195049270280216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 1117010363386036310) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 954870333855924252) (lf 846773490995822634) (lf 10330428896601853558792)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 12913148743045081579550) (lf 999877190588547086) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445872510601273245884) (lf 990868890010189836) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 87421577519247) (lf 107213927350316) (lf 87421577519247) (lf 87421577519247)) (node (lf 95507501207548606221221916) (lf 8412553059507934543912) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13282160193960349040680) (lf 17181892736) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375377) (lf 9445579720543152078862) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 84668301213722) (lf 11208351879)) (node (lf 24741897609229) (lf 1144039662764933220) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387799623) (lf 9371972909123995729972) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 958547) (lf 6493920521460625080328) (lf 958547) (lf 958547))) (node (node (lf 29138736029715) (lf 3408249) (lf 17180917848) (lf 29138736029715)) (node (lf 62126769446953) (lf 954846691403137048) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 16576307242) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 9445426597056309575692) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738724379) (lf 878297595452440606) (lf 1044956066809085994) (lf 50031738724379)) (node (lf 4362543129) (lf 9150620974244193681436) (lf 4362543129) (lf 4362543129)) (node (lf 17181688028) (lf 98416625745946) (lf 17181688028) (lf 17181688028)) (node (lf 9445881518900173848766) (lf 9445777877827245113356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235080355) (lf 1135002772938129454) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472877) (lf 8486529186987256873000) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315742763) (lf 135805524607012) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 8559982885914686996500) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 1044916484390027284) (lf 1106053)) (node (lf 15503532199) (lf 102263910432826) (lf 15503532199) (lf 15503532199)) (node (lf 4228243487) (lf 8412580083304722071596) (lf 4228243487) (lf 4228243487)) (node (lf 139104127639781) (lf 130849266098218) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155211) (lf 3277149) (lf 14898937892) (lf 1155211)) (node (lf 129754989985965) (lf 9150287705672744402968) (lf 129754989985965) (lf 129754989985965)) (node (lf 128657491771530) (lf 9298113881832055013440) (lf 128657491771530) (lf 128657491771530)) (node (lf 8121131109) (lf 74769609555976) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 756688309610414104) (lf 129749620178980) (lf 117110136316053)) (node (lf 1466531) (lf 8412426952121298173980) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 16577036300) (lf 14832853147) (lf 14832853147)) (node (lf 70926889361469) (lf 1062926485121433612) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069845) (lf 878296496611885096) (lf 8560181066288524214332) (lf 51129237069845)) (node (lf 105016045559963) (lf 9371783745845017919518) (lf 105016045559963) (lf 105016045559963)) (node (lf 134155989721314) (lf 12617441340) (lf 134155989721314) (lf 134155989721314)) (node (lf 17249050873) (lf 96766553096206) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 891794095985967124) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 1135014321366990912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11806208975238779568176) (lf 1116987273641852972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 110620845065368920025317422) (lf 1112518863621029958) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301985295) (lf 3178857) (lf 108863462883376) (lf 5301985295)) (node (lf 97318524477583) (lf 6862963498122637312024) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 9445579717244617195528) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 711654512359882780) (lf 127550328864804) (lf 10671562903)) (node (lf 516153) (lf 7822194192156302082076) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 1112519959240359948) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653533) (lf 8191147079233580695564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 783720902490964012) (lf 1071984262045827160) (lf 121508719730837)) (node (lf 68723570860077) (lf 7084333443002902364200) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 15570722920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211529) (lf 1062927584633061390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 96767358402586) (lf 2617319431)) (node (lf 32438613270563) (lf 117660831318102) (lf 32438613270563) (lf 32438613270563)) (node (lf 1153027620231151792) (lf 8486340042399976734772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 70926084202545) (lf 1112519965682810988) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1204243) (lf 3342703) (lf 13288276038) (lf 1204243)) (node (lf 62125695688749) (lf 7822257240352062128152) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269653364884) (lf 1117018059967430756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950812216) (lf 7305577262904345001996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028832560988168) (lf 1035935127148740636) (lf 1062946276330831914) (lf 10330573028832560988168)) (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 14967070879) (lf 12013699092) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186634747966) (lf 1071933684510818316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592731) (lf 878300895061114926) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 7822284270745919422504) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257893) (lf 103358119960612) (lf 15638257893) (lf 15638257893)) (node (lf 3490065) (lf 8560280120191559106574) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3195211) (lf 8117360110635189665818) (lf 1122313)) (node (lf 59926403964941) (lf 1144040762276560998) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 1144013269855240244) (lf 15503777927) (lf 15503777927)) (node (lf 2007267) (lf 8781316786604770230280) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 3506553) (lf 130856648556636) (lf 46731190542357)) (node (lf 97318524526761) (lf 8412679151501408124952) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 12013600776) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 103363488743436) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590831888008332066826) (lf 864777999202385950) (lf 8707709976285125509168) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 135800021139482) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 5682263785514463297550) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 55528357437477) (lf 878304193998700596) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 1035920280788975656) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 103366105989162) (lf 16846266603) (lf 16846266603)) (node (lf 3244315) (lf 96766955749396) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 891794094777778196) (lf 1138823)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 9371810775139363586092) (lf 12953575599) (lf 12953575599)) (node (lf 138554371817700) (lf 1112497971423395888) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3020136461) (lf 3211615) (lf 17180917796) (lf 3020136461)) (node (lf 1062952877965025420) (lf 6420223625954293252120) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7315628109) (lf 1026926275673751616) (lf 7315628109) (lf 7315628109)) (node (lf 8389566549) (lf 990866690986508296) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822122132367603810436) (lf 878300893584719896) (lf 999895880608120868) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 6420223628153316507676) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 135799081615372) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419772) (lf 846753699786473484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 1062958370959065158) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 9150449838557864919070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616135) (lf 16577511494) (lf 61029942616135) (lf 61029942616135)) (node (lf 1157564759124410560) (lf 120955809267726) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 990873288056700948) (lf 2483134469)) (node (lf 128104984289447) (lf 1026937272601968724) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806492703664705568816) (lf 9372062976718496792620) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407411994799) (lf 135805256138840) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 95667109314694) (lf 3178861) (lf 127555160834096) (lf 95667109314694)) (node (lf 131403519221903) (lf 8412490000317058220056) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 9371972926716181774420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 8560280116893024223240) (lf 991351) (lf 991351))) (node (node (lf 14429642899) (lf 774704907143184412) (lf 1062970465587003428) (lf 14429642899)) (node (lf 516119) (lf 9297933718055750565916) (lf 516119) (lf 516119)) (node (lf 16980353237) (lf 12013649934) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 8191201122429109239820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 837764098019508268) (lf 8707908158857985982556) (lf 990895282651873428)) (node (lf 68723839311925) (lf 9150368779262130241576) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273498665) (lf 15839158380) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195149) (lf 999877188910399502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 120956614574106) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 1035953271707844708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728707) (lf 9371783757939645825076) (lf 1728707) (lf 1728707)) (node (lf 70926084153393) (lf 8707493781512778776584) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5570256915) (lf 3482023) (lf 129755660517446) (lf 5570256915)) (node (lf 4362477615) (lf 9371783742546483036184) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1117019159479058534) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 8559955859918876213260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 1134992877333479452) (lf 1062952873400696874) (lf 828746454143238280)) (node (lf 2023575) (lf 8486457122796149047324) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 81367283351572) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985919) (lf 8707854071681992327180) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 999886538786652302) (lf 963877534318641198) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021045) (lf 9150449844055423057960) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257833) (lf 12013207588) (lf 15638257833) (lf 15638257833)) (node (lf 3195157) (lf 8707863079980758712334) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 8117414153830718210074) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 138551552344176) (lf 33538393350157) (lf 33538393350157)) (node (lf 1908873) (lf 9298023806540972556346) (lf 1908873) (lf 1908873)) (node (lf 2023651) (lf 9127100424) (lf 2023651) (lf 2023651))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 130856782774366) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 8486529178191163850776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549287205854937112) (lf 1112485874110955528) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17114816731) (lf 122055186694156) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 1026927928028200990) (lf 1044931877553242160) (lf 102815008792731)) (node (lf 16711622837) (lf 6862945487022662680606) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 1466404) (lf 15772442787) (lf 15772442787)) (node (lf 70927023743041) (lf 8117234003248553295886) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88253503491431971867082756) (lf 1026927929504596020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697948) (lf 1134999473396514856) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1941613) (lf 5905997866) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 120956211920916) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 140747421515796) (lf 155653)) (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 6862999537914772619308) (lf 4362592315) (lf 4362592315)) (node (lf 68726792429613) (lf 122052099334186) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11342651529) (lf 3211609) (lf 1071941381092212762) (lf 11342651529)) (node (lf 59926403915789) (lf 1144052853146370172) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 9298185936127558189114) (lf 876635) (lf 876635)) (node (lf 2056371) (lf 9127526408) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 3383707) (lf 130857722298476) (lf 99516071190675)) (node (lf 1466419) (lf 1035911484695953432) (lf 1466419) (lf 1466419)) (node (lf 8255152219) (lf 990890333439754248) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 76968632811532) (lf 2072701) (lf 2072701))) (node (node (lf 6862900449933387776138) (lf 1116979578335592478) (lf 8707854091473201627184) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 8486313008707584557086) (lf 16711622825) (lf 16711622825)) (node (lf 7315693605) (lf 2023466) (lf 7315693605) (lf 7315693605)) (node (lf 14167680482238152966208) (lf 84671925010446) (lf 14167680482238152966208) (lf 14167680482238152966208)))) (node (node (node (lf 1597579) (lf 3440943) (lf 1153002877057581076) (lf 1597579)) (node (lf 57727649128485) (lf 1026927930309902400) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325179) (lf 8412679162496524402732) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 891816085010481203) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 3514795) (lf 14764703786) (lf 94567463469188)) (node (lf 25841409253391) (lf 8412471985918548705304) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181903) (lf 1135012667536048192) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 792708307113869320) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1026927927625547800) (lf 990895278289027108) (lf 1237015)) (node (lf 134702591025301) (lf 756690506821730332) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556701) (lf 135799081992204) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 1044912086343565324) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914386186389) (lf 1026927928699289640) (lf 999920069864292440) (lf 103914386186389)) (node (lf 35738222026797) (lf 1116979577060458526) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608643239) (lf 14765416540) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293443) (lf 140747018862606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 8781641052375011262484) (lf 9463472261)) (node (lf 1044936280432255142) (lf 1135023667417153620) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 106115557171377) (lf 7896071250339426730030) (lf 106115557171377) (lf 106115557171377)) (node (lf 139654017663150) (lf 1112519964609069148) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3288457225) (lf 3342701) (lf 12617187388) (lf 3288457225)) (node (lf 1071953480082833550) (lf 7822203197156533583896) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51133264076821) (lf 9372081013107238862932) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089207) (lf 8117206980551277395980) (lf 2089207) (lf 2089207))) (node (node (lf 48929945346057) (lf 878304192388087836) (lf 1071986461069115428) (lf 48929945346057)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 69825364418639) (lf 78068748468238) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513900345000124) (lf 8191246158425383026700) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915343) (lf 1026927928967725100) (lf 8781713156148537688168) (lf 52228882915343)) (node (lf 68723570810925) (lf 810740299420041256) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454227497) (lf 16577839214) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162383) (lf 8707655914397899292686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 140747824168986) (lf 11208302727)) (node (lf 26941055131661) (lf 1135032459752079460) (lf 26941055131661) (lf 26941055131661)) (node (lf 178127595274244) (lf 1026919678603984948) (lf 178127595274244) (lf 178127595274244)) (node (lf 13577380161132188991536) (lf 8117206978352254140424) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14161240211) (lf 3539315) (lf 15570108504) (lf 14161240211)) (node (lf 4362477613) (lf 9371810764144247308312) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315186360) (lf 8117261023746805940236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165338624136) (lf 878294296917508126) (lf 127550328864810) (lf 101165338624136)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 17248805085) (lf 12013748250) (lf 17248805085) (lf 17248805085)) (node (lf 9445881521099734106334) (lf 9445732841830971326476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2885984291) (lf 95666840666158) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138589) (lf 8412679160297501147176) (lf 106115557138589) (lf 106115557138589)) (node (lf 1117020816129425576) (lf 127555362160676) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375385) (lf 6493947549655459119124) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286727) (lf 3408169) (lf 81369766330388) (lf 286727)) (node (lf 11342766243) (lf 1026922978950807610) (lf 11342766243) (lf 11342766243)) (node (lf 4228341807) (lf 9371756731943835041836) (lf 4228341807) (lf 4228341807)) (node (lf 110016824881924623630434348) (lf 135805256138794) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 122891) (lf 3178845) (lf 13288128548) (lf 122891)) (node (lf 130304007577741) (lf 7822122132363240767512) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 9372062984415078187066) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 129751499767816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525703317) (lf 3539327) (lf 103358119886884) (lf 117108525703317)) (node (lf 417811) (lf 9298275989428408090648) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 9395658764) (lf 14967087323) (lf 14967087323)) (node (lf 70926889558109) (lf 990868890009763852) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1286173) (lf 1144001176099864606) (lf 8707908134668730171440) (lf 1286173)) (node (lf 33539064422427) (lf 8412553054010376405022) (lf 33539064422427) (lf 33539064422427)) (node (lf 1099008067021611234) (lf 16577331248) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17249067257) (lf 8191048001141289992206) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 8560081965106489327636) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 1116998270033264704) (lf 57727649128457) (lf 57727649128457)) (node (lf 9371810785588751483038) (lf 9150611975841031946284) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826572574767) (lf 1112519962461585468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080497671) (lf 3359079) (lf 15972810794) (lf 2080497671)) (node (lf 91276186993368266130636814) (lf 9297915701458217795608) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 846751502642413576) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563219) (lf 1116999920173121560) (lf 1153030364848504868) (lf 2080563219)) (node (lf 9002857885867424759956) (lf 6641602571436743295004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492372788972978204) (lf 1112516660705427468) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105067049149) (lf 6936768482219049484300) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 1116999921246863400) (lf 1153042459476590680) (lf 121508719730843)) (node (lf 33539064504349) (lf 8412490009113151242280) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266394278) (lf 14899634270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 990869989521391630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3408193) (lf 9445804903823055896596) (lf 1105927)) (node (lf 1044936280432255112) (lf 1035945575126450262) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 869299194305118384) (lf 954858786031042606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129856946225) (lf 1062977067421630568) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149536802717708) (lf 3260783) (lf 129754989428796) (lf 149536802717708)) (node (lf 1450033) (lf 8412526029114077249560) (lf 1450033) (lf 1450033)) (node (lf 134705007206549) (lf 1144031961552912470) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621024345) (lf 81373255860236) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10330573011789929414664) (lf 963877533110681628) (lf 96762929217578) (lf 10330573011789929414664)) (node (lf 1466535) (lf 8412553052910864777244) (lf 1466535) (lf 1466535)) (node (lf 12913288357382577569822) (lf 1044913185855266830) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2089087) (lf 999876089399148556) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076311) (lf 1116999921515298860) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919622172) (lf 837761897184313384) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13282196226605860044840) (lf 3422896164) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408145) (lf 8117459183229922230286) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 84668301262874) (lf 13355835527)) (node (lf 59926403964965) (lf 126456924340326) (lf 59926403964965) (lf 59926403964965)) (node (lf 1468220762757849094) (lf 9150620987438333214772) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 111830139851395718072385586) (lf 6936642379230459625480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46730922074131) (lf 3424633) (lf 122060555403356) (lf 46730922074131)) (node (lf 7583703081) (lf 9150539907251877609496) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553853078) (lf 135805256138803) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 9395535884) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673615379) (lf 878300893987373086) (lf 1062970465587003434) (lf 32437673615379)) (node (lf 8120705081) (lf 1116978477548830748) (lf 8120705081) (lf 8120705081)) (node (lf 6913040483) (lf 135800021090330) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 124256760676515) (lf 1135014320159031342) (lf 124256760676515) (lf 124256760676515)) (node (lf 139101174472861) (lf 1026913081534218280) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449960491) (lf 130849266098212) (lf 7449960491) (lf 7449960491)) (node (lf 3490073) (lf 8781343814799604269076) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1062930883167944724) (lf 1138821)) (node (lf 11745419427) (lf 107214866874426) (lf 11745419427) (lf 11745419427)) (node (lf 8523341871) (lf 864785693971841068) (lf 8523341871) (lf 8523341871)) (node (lf 130307900350637) (lf 135805658841130) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171595) (lf 3293533) (lf 15570108452) (lf 1171595)) (node (lf 129754184654988) (lf 9297861658262689251352) (lf 129754184654988) (lf 129754184654988)) (node (lf 761933) (lf 9371900858127027437632) (lf 761933) (lf 761933)) (node (lf 8121131093) (lf 792708304429416456) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339626117) (lf 878294296514854936) (lf 130849266024484) (lf 99516339626117)) (node (lf 1466515) (lf 711654510547943452) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 98415686221836) (lf 14967070931) (lf 14967070931)) (node (lf 68727329366109) (lf 1071933684510392332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 783718703467708456) (lf 1071960072789884988) (lf 33537051025421)) (node (lf 138001394393243) (lf 8412580075608140677150) (lf 138001394393243) (lf 138001394393243)) (node (lf 134156258156770) (lf 16577429564) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304224751809) (lf 103363622961166) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 8117459186528457113620) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 1144019867797536832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268288241712) (lf 1135001672419770412) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332567638062) (lf 1153057307581481030) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81605370723245044522893318) (lf 3211625) (lf 11811881008) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 7084324427007554584600) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1026937270790029396) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 8117459179931387346952) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 878288799225069596) (lf 129749620555812) (lf 10268893319)) (node (lf 466983) (lf 8412490002516081475612) (lf 466983) (lf 466983)) (node (lf 16980353243) (lf 1153057303689166860) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 8560081960708442816524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 878297596391964716) (lf 1071986461069115480) (lf 121508719730829)) (node (lf 68723570860061) (lf 7822203205952626606120) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 15570231400) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 792711602964348942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 103364428267546) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 1117010368419266646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1153027620231119024) (lf 837768494254080052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70926084186217) (lf 1153051258992459884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1543675923) (lf 3375473) (lf 120959567364166) (lf 1543675923)) (node (lf 35737416622121) (lf 8412553050711841521688) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714497172) (lf 1135032458745348196) (lf 134154714497172) (lf 134154714497172)) (node (lf 113643491687329514818043960) (lf 666609716570521612) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560971784) (lf 107212853608476) (lf 891816085010481194) (lf 10330573028832560971784)) (node (lf 2023615) (lf 864776897878818844) (lf 2023615) (lf 2023615)) (node (lf 17114587351) (lf 16577101844) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634616894) (lf 1152998479011446796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 878304193596047406) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 7896071247040891846696) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108608659625) (lf 103366105989156) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522833) (lf 8707854072781503954958) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751537159) (lf 3244363) (lf 8191147086930162090010) (lf 2751537159)) (node (lf 33538393350181) (lf 136348770959472) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 9372062981116543303732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007251) (lf 84671522357256) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 3539321) (lf 140752253354076) (lf 46732801155093)) (node (lf 106114751783085) (lf 963853890657894424) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 9127780360) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 108861046964236) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957989897477251082) (lf 878307491057238046) (lf 891809489148756016) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 9372062967922403770396) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 1112485875318915098) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 81373390077966) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29139809902597) (lf 878307492533633076) (lf 29139809902597) (lf 29139809902597)) (node (lf 139100905906333) (lf 9150620980841263448104) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943843) (lf 108856349188138) (lf 16040943843) (lf 16040943843)) (node (lf 3277083) (lf 103364025614356) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 81369766379540) (lf 1204359)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 130307833233580) (lf 135801497911344) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5167620109) (lf 3244383) (lf 11811553322) (lf 5167620109)) (node (lf 1433647) (lf 6641584554839210524696) (lf 1433647) (lf 1433647)) (node (lf 6241755149) (lf 9150611986836148224064) (lf 6241755149) (lf 6241755149)) (node (lf 8389566517) (lf 792708304429465608) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309074) (lf 878304192119652376) (lf 1062946276330831908) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 7084306414808068325404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 1112492471449255948) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 891789696731267084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 878307491728326696) (lf 8560280150977884684358) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 9371810767442782191646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731273252903) (lf 720947) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162371) (lf 122055320911886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3522871) (lf 1044916484390453268) (lf 106501)) (node (lf 101716705222793) (lf 1026937276360065108) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806492703664571351088) (lf 9372080991117006307372) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 140203773485231) (lf 135805658841176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95668115988618) (lf 3195245) (lf 129754184122416) (lf 95668115988618)) (node (lf 131403384938639) (lf 774702706307989528) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1035944470044786772) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 8781641045777941495816) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 1071977664975962148) (lf 10671546503)) (node (lf 319511) (lf 9371720694350722990108) (lf 319511) (lf 319511)) (node (lf 14832803997) (lf 9530433550) (lf 14832803997) (lf 14832803997)) (node (lf 139104664395965) (lf 8560136003903971360780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 878307491996762156) (lf 8781695135152958406748) (lf 990895282651873420)) (node (lf 35738221912093) (lf 9297942731852075089960) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642343) (lf 15838666860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 792711605648752654) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 122056126218266) (lf 4764917767)) (node (lf 90068884532267569981440010) (lf 125353654616164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1859779) (lf 7822284277342989189172) (lf 1859779) (lf 1859779)) (node (lf 13577380161132323242088) (lf 78074452492296) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82814444134824463330082835) (lf 3539313) (lf 130855172161606) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 7822284261949826400280) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106587207) (lf 1144040757645934694) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 8707529812508821061644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84122707067016) (lf 1135014318951071772) (lf 1071960072789655594) (lf 84122707067016)) (node (lf 9076653869361316282518) (lf 9150539909450900865052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 98416223518740) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 8781641047976964751372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 999903581552459926) (lf 1026916381881040942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 9298023796645367906344) (lf 103916399599773) (lf 103916399599773)) (node (lf 16712016101) (lf 16576610340) (lf 16712016101) (lf 16712016101)) (node (lf 3227925) (lf 8707908115977032499214) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10268778631) (lf 3162451) (lf 8781496940485470027802) (lf 10268778631)) (node (lf 59927477755949) (lf 139651063988336) (lf 59927477755949) (lf 59927477755949)) (node (lf 15570878600) (lf 8412670162993851039802) (lf 15570878600) (lf 15570878600)) (node (lf 2023635) (lf 9127149576) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 140752387571806) (lf 83418980840614172431630340)) (node (lf 97318457409704) (lf 1026904285441196056) (lf 97318457409704) (lf 97318457409704)) (node (lf 1549304248486510616) (lf 846751500763291656) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17114816699) (lf 127552744914956) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 1035914785042776094) (lf 1062946276331159600) (lf 120407194837147)) (node (lf 12953526441) (lf 6641611579735509680158) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 2023460) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 8191020979543525720078) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88255274414894044227608610) (lf 1035935128759353396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401632412) (lf 1144006672785473576) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68727060930667) (lf 12013207594) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 122055723565076) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 81366679322644) (lf 286725)) (node (lf 3154452519) (lf 878307492936286266) (lf 3154452519) (lf 3154452519)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 110016824881924623630630988) (lf 135804584968234) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 756688309476966532) (lf 3227993) (lf 344100) (lf 756688309476966532)) (node (lf 59927477723149) (lf 1144052856904466556) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063703050) (lf 9371972912422530613306) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 1859795) (lf 120955406614536) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 3408255) (lf 140753327095916) (lf 117108257235091)) (node (lf 434227) (lf 9150620972045170425880) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 1044933528968298504) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 792710503452672012) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043492070650799079562) (lf 1116999920575774750) (lf 8781641067768174051376) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 9150395795362336374814) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280612) (lf 11811577904) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002361) (lf 6493947546356924235790) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3457327) (lf 792714904183635988) (lf 1335443)) (node (lf 31338833158153) (lf 1035935129564659776) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 9150548925446248644652) (lf 12819226783) (lf 12819226783)) (node (lf 62129856929895) (lf 990895278289027123) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 94568470126730) (lf 3375461) (lf 14898937898) (lf 94568470126730)) (node (lf 61026049810471) (lf 8486258962213521129496) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449862223) (lf 1144019866925006912) (lf 7449862223) (lf 7449862223)) (node (lf 16712114405) (lf 8117360100739585015816) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 1035935126880305176) (lf 1071960072789655588) (lf 1677910035)) (node (lf 134702859460757) (lf 9150341751067296202780) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492372788973043788) (lf 990890333708189708) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224768189) (lf 1062926485121482764) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230805) (lf 1035935127954047016) (lf 1044956066809086040) (lf 121506572230805)) (node (lf 35738222026781) (lf 9298275992726942973982) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143526599) (lf 14764925020) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 78068144439310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3244349) (lf 9445723839029763080212) (lf 10000343173)) (node (lf 1044931881915957384) (lf 1144030866671910996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 141300197728441) (lf 864786793483468846) (lf 141300197728441) (lf 141300197728441)) (node (lf 139654017630382) (lf 1153057309057876060) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3288440841) (lf 3162479) (lf 120958896275516) (lf 3288440841)) (node (lf 1071961176731410574) (lf 7084360455804573614104) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973385237) (lf 1035945569556414550) (lf 5973385237) (lf 5973385237)) (node (lf 2023655) (lf 8559928838321111941132) (lf 2023655) (lf 2023655))) (node (node (lf 48929945329673) (lf 864776899690758172) (lf 1153051255569743908) (lf 48929945329673)) (node (lf 1515671) (lf 7084360458003596869660) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 98415820488718) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 8560181039900245147660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 1035935128222482476) (lf 9445795942803289505896) (lf 10551960982613777399830)) (node (lf 68723570810909) (lf 9297969753449839362088) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500738601) (lf 17180917811) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211535) (lf 8781442890692871716878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 792718200034066458) (lf 13355786375)) (node (lf 59926672416811) (lf 1135032463510175844) (lf 59926672416811) (lf 59926672416811)) (node (lf 1459221260487196676) (lf 9150611980239078457396) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1007733) (lf 8781289765007005958152) (lf 1007733) (lf 1007733))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 15838576728) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 7896161310237346398232) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568553951430) (lf 2023475) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 8191048000041778364428) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 774706006654812190) (lf 129749620555818) (lf 32437673631771)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 2105567) (lf 10335739930) (lf 2105567) (lf 2105567)) (node (lf 9445881521099734106302) (lf 8707908114877520871436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2886000675) (lf 107214061568046) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472885) (lf 8486466136592473571368) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925227) (lf 135805256138788) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 6936669407425293664276) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 990873288056274964) (lf 286739)) (node (lf 11745435815) (lf 1026927929907249210) (lf 11745435815) (lf 11745435815)) (node (lf 4228341791) (lf 7084387488397454164012) (lf 4228341791) (lf 4228341791)) (node (lf 110016824868412175078228012) (lf 129754385449002) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 221195) (lf 3195229) (lf 720932) (lf 221195)) (node (lf 130304812884109) (lf 8412417942723020161048) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794187) (lf 8412670166292385923136) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 130851011411976) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 3309953) (lf 5905924132) (lf 99516071190661)) (node (lf 1482931) (lf 9372062965723380514840) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 12013633548) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492573) (lf 999876089398722572) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 1144021518340046878) (lf 8781695110963702595632) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 837756399626174494) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008067021611234) (lf 12616958003) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358969537) (lf 9529753614) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1089541) (lf 3375413) (lf 8117414150532183326740) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 1116999922857476160) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1581121) (lf 9298185928430976794668) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 990900781685899334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3154239495) (lf 3408231) (lf 17180917802) (lf 3154239495)) (node (lf 91277957943850287122169894) (lf 9371702677753190219800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12470404365078758055954) (lf 8412679184486756958292) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980549845) (lf 8560136001704948105224) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 120952453791780) (lf 5838725143)) (node (lf 1098979476296319124) (lf 6862963500321660567580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121517887267174711324) (lf 1062947927746248716) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224719085) (lf 7305703363693911605260) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 1062971565098647640) (lf 103914386137229)) (node (lf 68723570860085) (lf 774711502401011752) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 16577708126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3383707) (lf 999877188910350350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 10335059994) (lf 1006706695)) (node (lf 32438747504683) (lf 117655261069323) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545776) (lf 9298185929530488422446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084202601) (lf 1112518865902731368) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 149536802717704) (lf 3285391) (lf 130854501072956) (lf 149536802717704)) (node (lf 26941189365801) (lf 810731503327019032) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283858) (lf 1035953266137808996) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445950943320) (lf 666609713483513868) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10330573028832560988180) (lf 1026906486276390940) (lf 990888681219162154) (lf 10330573028832560988180)) (node (lf 1466519) (lf 837755300114546716) (lf 1466519) (lf 1466519)) (node (lf 12913288357382309134366) (lf 1044933529370951694) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 70927023726687) (lf 1044912086343942156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014032031887) (lf 1135014320024813612) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 9150422822457658785832) (lf 106115557187765) (lf 106115557187765)) (node (lf 13282196226605860028456) (lf 12012830756) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440913) (lf 990869989521817614) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 7305703371390492999706) (lf 13355901063)) (node (lf 33538124898317) (lf 1117019164512288870) (lf 33538124898317) (lf 33538124898317)) (node (lf 1468229558850871302) (lf 1116991671688364084) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2023669) (lf 8117233999950018412552) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 3449251) (lf 127558113624156) (lf 29139004465171)) (node (lf 7583834161) (lf 9298113859841822457880) (lf 7583834161) (lf 7583834161)) (node (lf 9076798001593970114710) (lf 806225706286743560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 9395585036) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738707987) (lf 837756401438113822) (lf 1044957166320730154) (lf 50031738707987)) (node (lf 3825541145) (lf 1134992876326748188) (lf 3825541145) (lf 3825541145)) (node (lf 7181492323) (lf 84665818234906) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 9445795892225754628108) (lf 2105473) (lf 2105473))) (node (node (lf 55528894275619) (lf 1144009972192886830) (lf 55528894275619) (lf 55528894275619)) (node (lf 103915996946589) (lf 9150611973642008690728) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040960235) (lf 96760446189610) (lf 16040960235) (lf 16040960235)) (node (lf 3162395) (lf 9932406804) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1071938082556903444) (lf 1204357)) (node (lf 15503515811) (lf 1116994971498381370) (lf 15503515811) (lf 15503515811)) (node (lf 8523341855) (lf 9150449846254446313516) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639725) (lf 140746078707754) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 3342685) (lf 15838576676) (lf 1269899)) (node (lf 1062952877965025420) (lf 6198817661073102192664) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 893005) (lf 963875880890449984) (lf 893005) (lf 893005)) (node (lf 8121131061) (lf 846751500763168776) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136348821) (lf 878296495538143256) (lf 96762929217572) (lf 117110136348821)) (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 135799081566220) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366077) (lf 1152998479011020812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069837) (lf 878297596123529256) (lf 8781695117560772362300) (lf 51129237069837)) (node (lf 855787295844221082) (lf 8486367051903113101342) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134156258181349) (lf 13288128563) (lf 134156258181349) (lf 134156258181349)) (node (lf 17249050817) (lf 108861181181966) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 73733) (lf 3359031) (lf 8707754996888236507156) (lf 73733)) (node (lf 89464347826477860678565896) (lf 1144021520621748288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806492703664705601592) (lf 1144008871808729132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110621361574202983892762670) (lf 120958292295768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 96217938911367) (lf 3309929) (lf 120958090969136) (lf 96217938911367)) (node (lf 105015240155279) (lf 7822194189957278826520) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 8707754990291166740488) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429659287) (lf 756690508633669660) (lf 130849266401316) (lf 14429659287)) (node (lf 466967) (lf 774704905331245084) (lf 466967) (lf 466967)) (node (lf 14832853149) (lf 806225706689396750) (lf 14832853149) (lf 14832853149)) (node (lf 141304224522429) (lf 8707655913298387664908) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 846763051944411276) (lf 810742500255236140) (lf 1153051255569743960) (lf 846763051944411276)) (node (lf 35738221977645) (lf 8412499016312405999656) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454243941) (lf 16577790056) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326217) (lf 846754799298101262) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 108861986488346) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1153027620096901296) (lf 9150422829054728552500) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129722695729) (lf 1153057310131617900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812111379) (lf 3441009) (lf 122059079008326) (lf 1812111379)) (node (lf 3288719401) (lf 837753101091291160) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 1144039658134306916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283625) (lf 8117234002149041668108) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 1116978478823964700) (lf 103359999082538) (lf 84122774184073)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 14967038111) (lf 98416223092756) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711701987074490430) (lf 8191345237617185357836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122608365592719) (lf 878307492130979886) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 8412580081105698816040) (lf 103916399665325) (lf 103916399665325)) (node (lf 16712016103) (lf 108863664209956) (lf 16712016103) (lf 16712016103)) (node (lf 3391763) (lf 8781641049076476379150) (lf 3391763) (lf 3391763)))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 8707655920994969059354) (lf 22541666164743)) (node (lf 26941055082509) (lf 136352529055856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908935) (lf 864793390553235514) (lf 1908935) (lf 1908935)) (node (lf 2007219) (lf 693629115311538184) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 3187075) (lf 127558247841886) (lf 46732801187861)) (node (lf 106114751783081) (lf 9298122867041077215256) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426865689) (lf 16577003528) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980598971) (lf 9395961868) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 954870333990141982) (lf 8117459201921619902512) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 846761396367941658) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 6493920524759159963662) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528894308389) (lf 963877534721294388) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084401006900703232156) (lf 9298194933431208296488) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846282987) (lf 108863664209962) (lf 16846282987) (lf 16846282987)) (node (lf 3293467) (lf 108861583835156) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 990873288056324116) (lf 1597575)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 9150539918246993887276) (lf 17114341567) (lf 17114341567)) (node (lf 138554371817644) (lf 1112510066051481648) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 81000834017453136196747268) (lf 3277151) (lf 12616957994) (lf 81000834017453136196747268)) (node (lf 26941189349391) (lf 7084306412609045069848) (lf 26941189349391) (lf 26941189349391)) (node (lf 7315496973) (lf 9298185939426093072448) (lf 7315496973) (lf 7315496973)) (node (lf 7852564565) (lf 846751500763217928) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 1071953475719790628) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 7822176177757792567324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 891811141905858572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 76971719868428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 954870334661230632) (lf 8707854103567829532742) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 8412670147600688250910) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 1466456) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195139) (lf 127552879132686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1062930883168370708) (lf 2483200005)) (node (lf 128105521225897) (lf 1035944475614822484) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691421873) (lf 9150395804158429397038) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773452463) (lf 140754065293400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 3244397) (lf 130853695766576) (lf 783713206178758790)) (node (lf 131404458745999) (lf 9150359763266782461976) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076883) (lf 1117009263874408532) (lf 51133264076883) (lf 51133264076883)) (node (lf 974951) (lf 5460875833932270125068) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 1062971565098647588) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 6862972507520915324956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16980353181) (lf 16577052686) (lf 16980353181) (lf 16980353181)) (node (lf 139104127525053) (lf 8781496932788888633356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282651824268) (lf 954870334929666092) (lf 9445777921807710224476) (lf 990895282651824268)) (node (lf 68723839311917) (lf 9371729708147047514152) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129454243881) (lf 16577822828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260685) (lf 8117360104038119899150) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 127553684439066) (lf 4765048839)) (node (lf 1417261) (lf 125357412712548) (lf 1417261) (lf 1417261)) (node (lf 178127595274316) (lf 8412580087702768582708) (lf 178127595274316) (lf 178127595274316)) (node (lf 111225898279995991999184944) (lf 639585916293333000) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10134659219) (lf 3359091) (lf 140750776959046) (lf 10134659219)) (node (lf 7583703087) (lf 8412580072309605793816) (lf 7583703087) (lf 7583703087)) (node (lf 52232775721031) (lf 1135043453861691504) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360888) (lf 84671790792716) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165338640532) (lf 1144000076588236828) (lf 108857557303338) (lf 101165338640532)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 990890334245060628) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 8560289126291302236172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459918) (lf 1026927929101942830) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 9371810772940340330536) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835899561) (lf 120958292295716) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277077) (lf 8781695092272004923406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11342520455) (lf 3227987) (lf 990876586591584282) (lf 11342520455)) (node (lf 59926672416781) (lf 1135043454868357240) (lf 59926672416781) (lf 59926672416781)) (node (lf 647245) (lf 8486529196882861523002) (lf 647245) (lf 647245)) (node (lf 2023603) (lf 96766150443016) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 129757942218856) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 9150611964845915668504) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549304248486494232) (lf 846775145363636232) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 16846250171) (lf 129751768203276) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815008776339) (lf 1035935127282958366) (lf 1071953475720118320) (lf 102815008776339)) (node (lf 12953526425) (lf 6862972508620426952734) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 417834) (lf 7315726437) (lf 7315726437)) (node (lf 70926889590849) (lf 8559955861018387841038) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274378863047984037892) (lf 107214464221236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 6641611587432091074604) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930661) (lf 120952453488682) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 127553281785876) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 792714901499183124) (lf 90119)) (node (lf 6912548903) (lf 954870335869190202) (lf 6912548903) (lf 6912548903)) (node (lf 4362592287) (lf 7822230229749414133804) (lf 4362592287) (lf 4362592287)) (node (lf 110016824881924623630630956) (lf 127550328561706) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3277145) (lf 11811553316) (lf 1138699)) (node (lf 103915728511117) (lf 6346382606463792283672) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 1116994970223247418) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 122054918258696) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 3441023) (lf 140753461313646) (lf 86321931657349)) (node (lf 483379) (lf 1116976278525575192) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 1112516660436992008) (lf 6376087579) (lf 6376087579)) (node (lf 68727732019293) (lf 891789696731217932) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 1134993976845107230) (lf 8560289146082511536176) (lf 8043618171440365453450)) (node (lf 9150449853405299277976) (lf 9371756724247253647390) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132963) (lf 12013928496) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067261) (lf 693632413846421518) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597587) (lf 3178801) (lf 8117360107336654782484) (lf 1597587)) (node (lf 57728185999397) (lf 105562445316160) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574823) (lf 1112510066856788028) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774704907278172292) (lf 3391845) (lf 15570108458) (lf 774704907278172292)) (node (lf 34637770743823) (lf 756688307798474776) (lf 34637770743823) (lf 34637770743823)) (node (lf 6375989263) (lf 9298276011418640646208) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 8560081958509419560968) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 83572212760600) (lf 108857557303332) (lf 2080579607)) (node (lf 846777897163571348) (lf 9297915703657241051164) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12839352759550854397980) (lf 1112510063635562508) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139105067180253) (lf 1071933684510441484) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 92368305782824) (lf 1062970465587003480) (lf 103914386186381)) (node (lf 68723839311931) (lf 6420241649148895789096) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143526567) (lf 16577691740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326211) (lf 792711602964299790) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 9445777882225291624468) (lf 10000375941)) (node (lf 1044936279962468488) (lf 1026938372113596502) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 141300197728433) (lf 9150449847353957941294) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856946281) (lf 1044957171353976926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149534520999944) (lf 3211631) (lf 122058407919676) (lf 149534520999944)) (node (lf 8781505959783715618958) (lf 7822230218754297856024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820693) (lf 9150621006130030886998) (lf 6241820693) (lf 6241820693)) (node (lf 2023639) (lf 8707502790911056789516) (lf 2023639) (lf 2023639))) (node (node (lf 48932092846089) (lf 878307490923020316) (lf 1153052355081388068) (lf 48932092846089)) (node (lf 2023609) (lf 9297969746852769595420) (lf 2023609) (lf 2023609)) (node (lf 12913288357382577635406) (lf 98415820865550) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9335178535360133824700) (lf 9445624755439914237964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 94567329038380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570745373) (lf 7084387486198430908456) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642281) (lf 17181335680) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326223) (lf 846754801177296910) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 846761396367818778) (lf 10134610055)) (node (lf 33538124898341) (lf 1144039659006836836) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630279) (lf 9298185932829023305780) (lf 1630279) (lf 1630279)) (node (lf 958563) (lf 81372987424776) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 3375481) (lf 15972810840) (lf 1220629)) (node (lf 4362477609) (lf 8412670144302153367576) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553951382) (lf 16576307236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523849851) (lf 8559982881516640485388) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437539397651) (lf 878296495940796446) (lf 130849266401322) (lf 32437539397651)) (node (lf 4362543145) (lf 1035913683719208988) (lf 4362543145) (lf 4362543145)) (node (lf 2105565) (lf 16577151002) (lf 2105565) (lf 2105565)) (node (lf 9445881521099733975230) (lf 8781695091172493295628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6644129827) (lf 1116999921649516590) (lf 6644129827) (lf 6644129827)) (node (lf 106115557073053) (lf 9371909852132142661672) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 129754385448996) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 8117261028144852451348) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9518673074317735018500) (lf 3457321) (lf 999880487445233684) (lf 9518673074317735018500)) (node (lf 11342766215) (lf 1035935129162006586) (lf 11342766215) (lf 11342766215)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 110016824881924623227781164) (lf 135805524607018) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 352267) (lf 3244381) (lf 14764703780) (lf 352267)) (node (lf 103365905588364) (lf 702645112269930520) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925259) (lf 954868681635692608) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 140746616209416) (lf 8389599349) (lf 8389599349))) (node (node (lf 117108257235077) (lf 711652313336627224) (lf 120952453414948) (lf 117108257235077)) (node (lf 1532083) (lf 7084261378811794538524) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 9396215820) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492541) (lf 1044912086343516172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025429) (lf 774711504212951080) (lf 8781713125362212110384) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 9150422816960100646942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 129757943210210) (lf 12617932860) (lf 129757943210210) (lf 129757943210210)) (node (lf 17249067201) (lf 9529802766) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3391797) (lf 8781496937186935144468) (lf 872488965)) (node (lf 89464347790445215167578120) (lf 1135012668542779456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 70922862567473) (lf 9371972904725949218860) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332567834702) (lf 1062958375723958342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3154370575) (lf 3424615) (lf 103365904662576) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 6641602569237720039448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 963886876006727764) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 8781496930589865377800) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 122052099637284) (lf 10268893331)) (node (lf 1098981675319574676) (lf 7084324429206577840156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12839492372788570325020) (lf 1071955127001006092) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 141304224719037) (lf 792710506137124876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 1144021519011135528) (lf 1062977062656868440) (lf 121506572181645)) (node (lf 33539064438813) (lf 6862972514117985091624) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 15570108467) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 1044913185855143950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 10335109146) (lf 1543577607)) (node (lf 58827026571307) (lf 117657073221718) (lf 58827026571307) (lf 58827026571307)) (node (lf 1153027620231151800) (lf 7084387492795500675124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856913457) (lf 1071984262045827123) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 149536802701320) (lf 3309935) (lf 140750105870396) (lf 149536802701320)) (node (lf 3288719405) (lf 9297969744653746339864) (lf 3288719405) (lf 3288719405)) (node (lf 120960574963860) (lf 9150621013826612281444) (lf 120960574963860) (lf 120960574963860)) (node (lf 113643749955258445950943288) (lf 6936642381429482881036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252196339615170568) (lf 1026927927893983260) (lf 1044931877552914474) (lf 84628054252196339615170568)) (node (lf 1564839) (lf 9297996768450533867548) (lf 1564839) (lf 1564839)) (node (lf 17114587355) (lf 9932529684) (lf 17114587355) (lf 17114587355)) (node (lf 70927023726655) (lf 1062926485121859596) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 122606218076303) (lf 1144021519279570988) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 9297996775047603634216) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904835916005) (lf 96760446189604) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457297) (lf 8191345238716696985614) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 792718202718519322) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 1135033563021803622) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503909063) (lf 1135006070466281524) (lf 15503909063) (lf 15503909063)) (node (lf 2056437) (lf 8707529810309797806088) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 3473785) (lf 129757136912476) (lf 29139004497941)) (node (lf 91882494649641645491191848) (lf 9371900836136794882072) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526426882133) (lf 9127223304) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114833147) (lf 96766418878476) (lf 17114833147) (lf 17114833147))) (node (node (lf 85231410240267290920763402) (lf 878304192522305566) (lf 1153049056546455594) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 1144000075715706908) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 98416625795098) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 9445804899425009385484) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 29140078370853) (lf 1144021519413788718) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 9298185926231953539112) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726115) (lf 103358119960618) (lf 15906726115) (lf 15906726115)) (node (lf 3195163) (lf 9932455956) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1153002877057531924) (lf 1597573)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 12953575611) (lf 9298023798844391161900) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 140754065293354) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3162463) (lf 15972810788) (lf 1155085)) (node (lf 129754989961356) (lf 7822131139562495524888) (lf 129754989961356) (lf 129754989961356)) (node (lf 630797) (lf 8486529200181396406336) (lf 630797) (lf 630797)) (node (lf 8389566565) (lf 74772696563720) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641530511650192507012) (lf 878297595049787416) (lf 990888681219162148) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 6346436651858344083484) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 98415686270988) (lf 14967070875) (lf 14967070875)) (node (lf 68726792364093) (lf 792710503452721164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569883) (lf 878300894658461736) (lf 9445777904215524180028) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 864777997390446622) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1892455) (lf 13289021510) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 9530179598) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 9445624759837960749076) (lf 1409392645)) (node (lf 97318121824393) (lf 963886881576763476) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806492703664705601584) (lf 9298276000423524368428) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140203773485287) (lf 127555362160728) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 86871016292486) (lf 3342697) (lf 122057602613296) (lf 86871016292486)) (node (lf 131404458762415) (lf 7895981166252251250712) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 9298185950421209350228) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040562678857908) (lf 990866690986934280) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 140746079010852) (lf 10671546515)) (node (lf 516135) (lf 9150359765465805717532) (lf 516135) (lf 516135)) (node (lf 139103053766869) (lf 9529876494) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 8117414146134136815628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990878240020267148) (lf 878300894926897196) (lf 8707863122861712195676) (lf 990878240020267148)) (node (lf 35738221977629) (lf 783718701655769128) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500755045) (lf 15838576691) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178765) (lf 78071231496206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 10335485978) (lf 2617368583)) (node (lf 90068884532267570048622602) (lf 1144031966183538774) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 70926084186161) (lf 76974940848136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1812127763) (lf 3457393) (lf 127556637229126) (lf 1812127763)) (node (lf 62125695688745) (lf 9297996766251510611992) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283796) (lf 9298276031209849946212) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905641238713) (lf 8191020978444014092300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 1116999920441557020) (lf 1044938474622779434) (lf 101715094446217)) (node (lf 2023591) (lf 7896161312436369653788) (lf 2023591) (lf 2023591)) (node (lf 17114587295) (lf 135799618437140) (lf 17114587295) (lf 17114587295)) (node (lf 141304358985967) (lf 8560280119092047478796) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 855771350710796430) (lf 954870335063883822) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665309) (lf 864783494948585512) (lf 103916399665309) (lf 103916399665309)) (node (lf 136904835915945) (lf 135802974158884) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178773) (lf 8560289127390813863950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751668233) (lf 3293515) (lf 8781442897289941483546) (lf 2751668233)) (node (lf 59926672416805) (lf 138547794247792) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630345) (lf 9150449853951027707962) (lf 1630345) (lf 1630345)) (node (lf 2056439) (lf 8191047997842755108872) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 129757271130206) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 9371909843336049639448) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248486510676) (lf 792708304630841352) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17114816747) (lf 120955675049996) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421711769747) (lf 1026907585788018718) (lf 990888681219489840) (lf 87421711769747)) (node (lf 12416622745) (lf 6420223629252828135454) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 417828) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 7305577264003856629774) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894341157) (lf 1026919680415924276) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697964) (lf 1116985074618597416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1126030764565946594) (lf 135802974158890) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3326235) (lf 9932832788) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1044916484390076436) (lf 1204363)) (node (lf 22542605918217) (lf 963877535526600768) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325103) (lf 9298113870836938735660) (lf 12819325103) (lf 12819325103)) (node (lf 1135037413930598572) (lf 1044931877552939056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907278172292) (lf 3293535) (lf 13288128554) (lf 774704907278172292)) (node (lf 61026184060971) (lf 7822176175558769311768) (lf 61026184060971) (lf 61026184060971)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 7852564533) (lf 74772696612872) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957683957892) (lf 963877532842246168) (lf 891816085010481188) (lf 7822230220957683957892)) (node (lf 93091568007182266614972436) (lf 8412471988117571960860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 1112497969007476748) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 990868890009813004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 8707908146763358076998) (lf 51131384569869)) (node (lf 1548349) (lf 1026907583976079390) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 2023512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3391803) (lf 1153002877057957908) (lf 172037)) (node (lf 128104984289417) (lf 116561319690324) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197744829) (lf 7084387489496965791790) (lf 141300197744829) (lf 141300197744829)) (node (lf 139654017663206) (lf 999920075568562268) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1006739465) (lf 3260781) (lf 140749300564016) (lf 1006739465)) (node (lf 855780697969049742) (lf 9297933715856727310360) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241853525) (lf 1135023662652325972) (lf 6241853525) (lf 6241853525)) (node (lf 974935) (lf 5682236762817187397644) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 1071984262045827108) (lf 7895918115861830975622)) (node (lf 1515699) (lf 8412499009715336232988) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703452) (lf 78068748419086) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131228) (lf 9445579719443640451084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 963877534184423468) (lf 8781713149551467921500) (lf 1302559)) (node (lf 68723839311901) (lf 7084360464600666636328) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500754985) (lf 15972810803) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293453) (lf 8191147080333092323342) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 129752707727386) (lf 9597689991)) (node (lf 26941055131685) (lf 1117018061242564708) (lf 26941055131685) (lf 26941055131685)) (node (lf 178126521466884) (lf 864790092018352180) (lf 178126521466884) (lf 178126521466884)) (node (lf 13577380161132323242032) (lf 639585916695986184) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10403094675) (lf 3391859) (lf 14764703832) (lf 10403094675)) (node (lf 3288703017) (lf 864774698855563288) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 1144050653250650224) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284664) (lf 6493947545257412608012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828746454143238280) (lf 1144021518205829148) (lf 120952453791786) (lf 828746454143238280)) (node (lf 4362543157) (lf 9371900838335818137628) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088606) (lf 1044933529773604884) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358756543) (lf 8707863078881247084556) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581552427150) (lf 1035923581135798318) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 8412670153098246389800) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241449) (lf 135804450734116) (lf 15638241449) (lf 15638241449)) (node (lf 3293461) (lf 84672327663636) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268778629) (lf 3359063) (lf 1044919782925336602) (lf 10268778629)) (node (lf 33538124849165) (lf 1135043458626453624) (lf 33538124849165) (lf 33538124849165)) (node (lf 745549) (lf 1026922977138868282) (lf 745549) (lf 745549)) (node (lf 2056419) (lf 103363220307976) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 130857453863016) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 9298185917435860516888) (lf 105564995961000) (lf 105564995961000)) (node (lf 1794139) (lf 1112492471180820488) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 130851279847436) (lf 16846119099) (lf 16846119099))) (node (node (lf 120407194820755) (lf 86870747643934) (lf 8191345257408394657840) (lf 120407194820755)) (node (lf 16711688377) (lf 7084333437505344225310) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971941) (lf 1466410) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889525313) (lf 8781316789903305113614) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88255274414894044026257412) (lf 1116999922052169780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 7084333445201925619756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722662957) (lf 120958292295722) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195173) (lf 129752305074196) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p41521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289c5158a7d0efe29ca955c497247716049074a2f91ea1eba4f6ceef032a42d24f4c0950126076243cc87909090e5621083949317107422646df8d821b7a4c3c093257d25fe360923a8dc71b043714961930e1e5c4b0497b857e086431f49619b16024c7c8809520a2024477780bf1cfa15940ec90b708f211dc0e190b912fe260c2e385bb0b82258496b897a930f28bc85f92d5255627a44c3898b0ee225fa4f4c0931f2242fc05789ed13d21dc44f14a2f81263e440488eef083a1e3c2298a2f017e39f2517c01300320df41bd8084920328bc48048bb91ee22ea901c6c1240523fe04a809311fd4ba6941831ca5cf0e1490152e58ade492a971c0950126106c09e81d6a5c3186414952ab81261064955438f860e0e3a96fc09501260d141a081d6a5ab025404992d492db100c204896d254e262a96ec90312014b6e28381c302e14b661a8845290b323dc42c52d784224a144bb52d58836114c1a281d6a5a705c4968d1f30f6d48ee2f0923aa59f1f04423886091ff109415f835503ad214e429885511fd20c64768830a59b03cc18e483d920620f2965c09507b24962964c1951ce54b1e10885aca58b212c21852bf88324afa961c5870d154b060ee831ca57f083417a82bea57b1b042ee86dca577106c22952958d720d9494a52b98d021d0a95bc4270c8121fe35c869323d61b4c517887ea56b1abc1964ee3833a3b8a953c423254d0c76182831ca5671b0c3778762a56302fc7c1528b81ce0254048928a829f4a7c0a7527b8a7a49ea957c30d07ca0dcc357832aa4f70254048927a94ef0254048801f0026046408e83f1037528be48188e6944f28bc3be877b144d28be53b8781145d4a761b786b925394ab694d8232901f236440752ab88a60d0c15f52a9812a024c2ab81d8a54f025418786fb07394a9642688eb91da23aa951c6ab0e854a86057882282a3054494fc7a911e10cbe186832ea51302541879288a53b08cc369929b901e23644775299874a0594829529786de1ae4182869503de4a56369831b03bb20bc47441d983b20d440ee528ba516066c949c1911db940b633f873e9fcb3f940ca902ca523431c947d05b07164292946c6af0e851eae3d58852a51702540488ef71ff2063482c47e791da1f9a944c41707294a1e36086a5250a0d0c36e48dd8d821aa41bc86dc8f5b1eb446e866aa50b15bc2d65283909620be47e882ea5031bec3b348358f5a20d419e527f909a2036476880c9157240c455527d88621f9c476884c91af236446b527b87d606ea93cc68306b51fa61b6823302a2203c46c87e8a4ef1bbc34552758d660cb2939c849086149c6377873f15070a243a14a3395061dfc3b88a32950728bc3bc8a828fd706547fc47a98f521faa937c30d07c20ca2936c30f0d861bec34549b5936a07c40f789f6936b27040fa89b4a4d70c34194432d861a0cb2932c09124ca49a6933915105063c5a933c26904d63cd28a4c28522910e36183838ca4cb0244931d11b1e0a09c48845261920621fa162c6ef0ec90b0e161834f0589497e07c925d90ba1f7646687dca4b714440c24749861e0e5c33b835a864f0c3419347458e9219bc3a25259861e1bd41cd525786d60d945df52558d821a9491b458d8d561d1c33f858ca4a70c3c1ca524f8d82493a928cadf15ba17f457052318d5a1d1a5e9c6c12461165636282150aee16aa2c7cbd917a613bc5e844d18cde1a0426844558b1e19c42ca4163897e13147bc415b82c60d140ad445188aa0d04228524f87061a9c370524d870205841aa824699bf0d041a7824699bb328466e877319bd492e358858aa4931e3c20e876684930e0412452478122011c050524586fa0582220c44908820d6a45ac85f0b921e963d288b4a48722f442dc8e510b5490602381af014148fe1bf86e29107216447b888290470abc19e882311da20e291ec6c124770e0c37144d78afa194c66844cf899e19cc26b52398cde1a04266482591b22092125c2110b5d09161228343049548de1c186e0a46b04442695233870a1b8a918c3850dc12c365868af709de2bba917c093017148b635286daa457195491040a38122028a12ac08f04a948a647a8812a44f1edc42b845f097602740c5853ea44b16cc23d5223892a15f401a8460a44312542be8608a43f0dcc227521d8f7a486e4668890a433160c2305217892a160c0208460a42b1aac345481b8f4a206a909c5ed092148462bd8618a41f010423081ff241b217c402c8a11009482e289868aa41317b430d481591ee2052903c517092148162f5829f04a9480e35186dea4030104111858103f947fe1be845290c723d443151fd8ffe23dc3d851fb8c9618228fcc5e90c1147de19e882d120620d28fac81311ea1eda8f4c4290dde47a23e1c8f50f8547ce47a87eca3e31fbc47b87c4a3df230445087bea3db1eec400c8e5100147ae25584e0a3d31b0c2ab87870ecd479e080810700554796362821106b5478e21186fb0731478631587790ea9477e34e85ff23a147761be815ca3b71b0c31e91d9843216c28ebc62904120ab25f9d1d719b2170c5f951d78b6a16e45fb4c5d86ca0dac62e51d5842216aa8e9c2110bb211bc2d651d18b6a15ac2c251cf86be0c140fb83b50635473609a84e6a39708f411c835a80db01b423951c986be0e8421951c78ad6167a366c6b90d99) (ReplayFast.packedGroup 6 0x1cbc24247a780a61e9c430845ea74314140ba539f8a02149a9cec46b27374e6422f53958b024e529ccc86310ad4e5e2c08460a72b11842cc885710c611b29c9c549113a21a29c8c6ad0e854df69be9388a71f160c0f1860d260a09529b5c03f26d54e363d38860a71723043d1538981aa06440b85387826e04ec0155385872e211c340866f09a614fa9c1c6b109a94e0624c870d0cae183a9bfc6b10b254df63f692eaa6f7078c12a53798d0a164a9bbc8570a0a1f52032c06500554dd624c870d0cae182a9b9c08b0bd220e29b8c5e903c61e9c43c536fa6d209529b6d35301094dae304924325d54da640e8878a6cf1dac3cc5365855209529b1c50110f14d8625f845ea6bf14140b9530b833600dc04e52eb898e119296dc7ab086d4b4e4678630a52b03540ba52678b3211b291ac46d244f18c4902c8cf10d547ae06f8184a3c30ae491751c9a3960bfa8e3c50711d9243603580bc9207179c150863291fb002c05948fb846e08ec1ad48f780d602da47ac497244d23b601b92d291cb09ec99e48e38d2a4a5243fc4ef10fd238620491e091bf023496d48d98d7a4baa466c25f24cd1fae0c687ea918b1ad491a4253811e094a12cc08f04b122a635e91c68b3f1af42cf425b811e096a12bc08f04ad229e047920489c31afc27048a38d7e47aa368c6b90da11b3e35c86ce8da71ae436947538d761d4a3aac6bb0ea91d4635d875082df02340b74175811a05d20b9c08d02e505c6046817086370c1418d431f860a0c7a059c08b0165215620191c8813b022404e4847861e4c2a408c85510211f4e42a87d2867b23b419e47a7908e1e9a40ec8471039201e42388068fef211c3fb47e1908e1f823e3c8470f8d20e647b88388f3b23dc3ce47ff91ee1ffa284c8a30a111f4645187d09143236445447cf91b21f3a44bc8fd11bd036e47e80da911323f447d488791fa229a41fc8fd107d207e481881e910b2284486487d919a221a256c8e509591e7e472879e90f72394442486791ca219a438c8f510e11f5647a87d48f3723d43cd487791ea231243ac8f5112d19ae471866a90e72384335450991121422256c87d095921c643d84ac890b21d4242486f90e6121241cc871090920de43b84848fab21bc242433d90720cf23d0c8370679036e3ea80da801f1e84007479d8f3a003a3d3c7a7001d1e8e3d1800e8f3f1e7c007479b8f36003a9a8c57d006a4bc624a9350a5cf1b049734a7d882629f2963c6c5258d4b5625a92d4858b1b0c16252bd87064af2943c5cf250d4a163629284a4931b0c924525b812a496a92bc36f24ad48b6360922ca47f1b0491f52378d8248da125c6c50495060e04a8182830f02540c34189812a0622239c45708e502f604980bc80db115c03647638d861d8a1cec30f07390e6e187839a8ed71b0c3b547658d861d920c2c095030912e622c84b8814b0244052409f8122027a370c6c10dc11b7636086dc8db71b0436d47698d861da2072c31301c90cae186832a8b5b1b142d651d98d8a47622d8c6c50b6116a636285a8a39f1a7c8e751d58d8a47522d5c6c50b5516be36285ae83d70c440f551d38d8e474a05bc093016d028604880a0a39b1b1c8e644e58d8e1392276c6c709d9139e36384e689d71b1c275467d8cfa4bc24b6c40712d949562ee92549197232c44ec8cd11394b4e044818d01aa4b4c04e535d90b21ec29a4c50f26914d6e26e848508d621c447b8864a6b30ac41ad48cf9142233a9abc74d0c654d5615c8640a6a70184031835aa6a3118492186088f6b211c3da40b9812601a415d80b8a69f0dcc1be8116a69b12c428e534b83920d6a9a4c50d0d154d1e1be837302394d1640d87f490770cf442a883a8fdf23dc3f753258126145c0e79324a6873bc49a0d0c5032a414a99ec27d26791ee647b87b8a67f1164248533d84ca3c627c4cf89032e06747b84f899ef2063c7c452f7812a4bda8f1c30f23c5224644888cd10b94c969928184a6771be43b353158e2e182a409d31510254ce602f804501094cde3ae82bd0c8505661be931b02b10e66187842107314cd699a819f032e3b7299acef703264162919c6c124654cce1878398a6630e2c8544397861e0e5a997c68b261e116c248532d8e1e1c5c87944e98d8e13a2457c8ed115d20ae423882aa65712bc34548df91be19aa994c0470342037c08f5327826210940eb5325803602da3fdc8a30ff54c8e18a8116a48302449205321a63a01e298fc01d09214c763d887d991ee1f6298dc35108954c660989244a62f083416047db91ca1f6a3f6c7ed262b23d442b531380be48ba988c491261f17d42f9868a8177024c05d530d8ce219fc3a3530b8dea0e5a984c45b0d1528be03c8a2f10254c1e1be844aa60b48a445c530382ae0d6a3e0c8470f81209e40988f5104d223647b888ca60319d43a352ffa43614aa97cc09125f14bf604a80df24b54bee04992f980be02da97bc0df0a2e061297ac6c70d86157a979c57d0b02450a978c34b0d0e16aa3f9c8b508c11cbe46687f28e4b1c94397868aa5df230444952ed86260c4401551efa3de182a414c8a11051029e00f8015014d4bae10391c69183228446052d78702058296ac13909cd4a06361842325011d9e361876686530c3c1ea832894fb1b9c35d87710c561d42539c30d02120ddc1954a2b812a0e561878394944f)) (q (ReplayFast.packedGroup 6 0x12be2579537827a139aa9ac0e3097154ce447945d90b61172968d2d102e50cd6399862082a7517412c414b82a60cd40a55531839e0622a97c74d0c5d01460288834aa5b08b4a95d29b0da55486116948b063d2b1620d81db068a113a544d521151203c45624c5b8b8a4a72562c0ef18b52a265628a88aa53115c2484ac5958a03d456d552786fa113aa92c13509d1548e1a8834102c1515602294550109537625194dcaa432a245a280f316a1547e00581f8aa3b14e4356873e9f63155c21487689f5f54747d7857d1f6154762c085831fb5043e0d9809e820b043c082802aaa370eec1e083af189d300e601951716560e84597551798060e941d58c049e5f0a14a8b4c0d89ce11ca601cb2d18060edc6064f2b84da09e48a491509e2f4524795826f1e2d307e7978c1f0d36301a797c6a10d323022796cf2f1e59546614182712215545e136827f2221303ea8b8c1718120e846075517aa2e30341d68c04aa2f0e9c1dc8c02a29309c48a45507825a21fa307c1112a0d04be099812f0055181e30384810c1d54561118beaaa274b3c04e551188c248369068200aa1f2014a86c7bf0139542e2c39348aa13169423955078d6a0cb2a82c1370055540e78785831ec9540602c84a301652aee55f8abb0bfa2ae2a7fc48b0c3150de34a9436a9fb23ac46a4b678b7e2d9aa7dc83d11f153e636286c30c7d53de6698c7f075a318aa7ac5d125093cbe79884dd1e5d53ce0e792faa9e306542828170a9df016423654eda43614baa75c043284953a60c394890309539e3a6854aa9cb06cca71c2870149538643a8856a3df12748f7809ca9bf1374a6ec05908d5536e38b852ca71314149c454d989864e7aa6bc8910a5953563db809ca9a712fca68c45f1122149aa67c1c9283153361a1815ea997055ca64c321022d531e2f48258a98b014c23554c3806a4eca924c05f23c148de2f092368fcb08642d546698dde13862a99248829b04a41b1814d0fc61f94930882f09c219a418e54c180564bb4109835aa4ff49fc21c54bf8de21bcc24854bd870a0582a5dc4130ea152e62db88a8a96f0a7c12b54b58d4648daa59c6950da552c6376838ea95f0f8c22754ad80d648baa55c6e70ea152a687e91010e1a43b294fc69309ea053494f86d0886b1dcc2048434a94f19bc339855309ce0d443b354a58cda19ec26954a380ee39faa50c6af14e5527e09384f501e605321ccc17907315276203949b8efa0dac36892a5086952662f6861ca92f1bbc3b3450b8a1612422e4c5990b921e94435549588521daaa49c4b927ad52462f287030c39523e3ea88b90c1507960f2820904a952362f68618a7eb17b49fa8490a917203c419542ba85647aaa42c22d290a1612a44c421108d521e245861aa90b221c40554838d9e4a942195481808e06bc04f547f8a22061aa3ec6c10bc54f5e310861b0de24f5aa3dc28322b151e6044826903c602743cf87baa8ef1a142fb5475853602ea9b8c14501f1230e06a850526e1201e40388c28f43499c2f3944a81b7036c3d05473908e06220fec1e303f94c4622b9310a8e301044099218a8df15f432a92f0a8db145c0ef5219892a4862a35c5ed0c854bde0e792f6a8d31acc9355467a8320bc40989338a8cb205c40081fca5a74b4c41b54638caa4d42a30c6f5266550d60209434a8bf48340fe522b84ca48aaa2ec40b10454f0625093c0a8b74e642305459a6b2515e0e980b6a8ab006c08e54538ade1a2aa28c8c1106d513e020858308c951362f487d4a897219c4375449808e06840505447a5f21094989544583aa4be2a21c5e904ca0952a20c5e904a950fe358868aa87b06e4050543b808650e60d480a0a86f0d943675435a72e4834900543390261182a18c49508bd50be43a888aa85b1bec2118764a85710840c353af807e4ebaa14c1cf25f1509e4448718a84b0a2c051542390fa21a2a10c8670fe1507e2c191faa833017c9ac88fb283150763e0809ca8370d6ca0cc1572671505e09e84eaa3f7179c8fd488388be220c27c522b8bd248aaa0ac507282712943ea5359816e4d64917541186ee0caa44ad3db01391f863f08894a81f107c1cb540d85760af41ad540b89924f62a04c1d303aa0d6a9acc42526b112d625a84e8a80f0a6c9175405834a500e06f8186a80312440c386fd072d138e27184b8a7ff0d040ed53fd8bd60952933c4a124cd4d2e0e6934aa7f7108c37d8396a7f3202411953f788ae484a9fac45b276d4fce2f386290c114fc639b84cb0a7d4fbe2f69207812a481a9f6c37702c14fae02180a0a7d3206c3d153e7851602929f2c7db0fe10486354812091db070c47653e389ba4f729f0c1170d6a04629efc37524d54f76250859908d14f6e9678460a7b317c49ebc5ef0d154f5608b81190d6a49aa9e9c61d09221c0c27f852ca7a31acc19753cf81aa063446f53cd8d9619342e653cb84d24d929e4c867111d4f1e3d285cca78b137423553658bd6078c9b253c3a6921a2c2f88490a78317ac41c53bf8af611829dec68509cd4e56250939482430de436f411b8242005408d53bb8a321a2a9dcc8ad110e16129dbc619267f1cdc3939349267e1a2a9dac41f108d4ebe24993aea767131422f53b18e6218629d7c4c708bd4eb6377876aa757108c37d876aa587162496153a98ade16aa9d3c06706b54e9625784e6a747) (q (ReplayFast.packedGroup 6 0x299c39a831d0d2a1a6c52f8a63070a55fa39ac9f714421cd44dc8a630efe296a4dcc3f3129a03d4945853914711cd60738a0b012a26e41f9894d02ca4a2c39a90629373282c1cf89f7012a024453183f90d361bac4dc4a2b824a282c1cf809501221bb4a588165129a0fcc531869b0ee60c7438d80e70a3e06da092c39f254e0f741ed8a6714c6253434d86e70ee60c7438d851f251503a64da8123144202540498a2b01d2282c953842114ce075c204813100a903a604889b5024628845158297073e27dc4f4854125be26841b382e7012a024c201805502624c9c0eb815d02c2276c21480e700e2081453380e910aa1db43bb877314be4b9c53140e9909a2124418880d25ba0c74119927f0d2a16cc3b686e314bd015604889b500260a5c1cf89f7060a26840918a2106ce0b9c00c801f0126248404280771cae10c473c8cf31d16396c73d849d0072213402a87e701d205247338125022e062ca3c40e9807203bc0749478945727a42a089a106ce0b9c515839f07de0f545318a0b080610c442492dd2b464aa45334a2ba5be27a404a80911456282ca51813102ba04244a683a51de215849a054a39342025400980191242021403b94a31ce60e2c73d412382462682971c959141649960578a47812a024c3f1cf8f1f260e2c7c14123812a02440498293052e0bcc1f083cf087a0f9c4ed89f714162534102840b024625dc05781651f05048e1b08305012a024c97181d7148e048c09886bf106a24843f1807701de05224dac9a124ca270404889b51e5f56ac77549b5938226d4ad780991e5e0a0c134894d07c64562ad8c269215156be0488eed2b5b09ac77e5327812a024c99352659382564c1809264ab574254ad4c27121094e2e2f481e3271618227b6c6a30db528ce1cf8a21254e0f747b68a3325b74b6c48555a78c561de437694ba9edb4a9c1ee8a6714fa298a055c09501553ca67948f6d04d63c52ad2c4270ed1568e3b995a18dce1d4aacfc41f07395676048926505262702acdca5b130f0b7417682eb130d566620f8642ab2f02441495593859e0b8c16f898793b628844c389a0ab1f02541ee9258ab1b212496e8750918700f44615583a45247cc12b8253090600340ba549d9216526e3d58438806f024401b8ef4a3db47b40ff52ab8d1e526a93fc6ed0ea549f61ba927480af1aa473a405580aa015c19e523b8836113a83ec36724fe08b27c3c379065539d61bc86e0937306dc28f871a92e30de4354926a8137078c0fc4037ab2e00dc8508269211900de05f809b006e3a7c23c910d22c6259601c84972a264e5a01bc0bf1d06004c01b8019010a087404d8315211a078c01c81f9100a1efc4aec4970139251613492aa84a3123c0488375052e49ac35986af0c31052e14d82fe8137025404d906b029641f483481e304a2126c0498f87062a02fc73a8479247641fa04dc14b062a06548af912d03c609a4ac1809b08f248ec8d2490fa0ae065486f414b82960254a4e83cd07c2415c850908d04d226e40b2856113d225920a5c945012a2574073803701263e5c82b856113d25644487897106d2030405f896d24fa052aa4ed0c312bb064c82b4959879a4a224a2c09520ae06347fb49418e661872128c26920d104d613585eb05524e3a01bc09520ae024477a803704a2065404a809303b2158486f403784a204c401b8109012a024c0ec81d7026a10a420d895912ba25143b9870b8aca43a2128d593006e0424088848d0122024c77a90a104a2064c0ca90c321be158429f908d2b220fbc134896484a342840488ef52b2600dc0848377012624c4ac885610aca437c874813512b21c4438590c3064a1b7c846895504d2527449c83e1128904d685080911dea00dc08492cb12820e2c86183ef211a09a449c40ab883e494a01bd58f2b1a0ddc0a08315091a021c049815d026a04c4ac990a12b2e3fdc01b80d5031a03dc49887d70fba564405587bd0abe15843cd92a721be250424d82512615565e0498f96ab2b0a2430e5593812a415aac7d58f012a02440da558f87c60fc404a809102b6563c0db55919f2e070c870558f8ace11e446e8a2721d156360488ef4ab171cf430e558984e2561e24e809cab0b216c43755838122024c75b8f49017e3f32ac0c45708b25492abfc7852405262e1bf878d131547c60e188df23e254029a2c5050716554c9a294b6aafb0d54160557b92fe48cc042557987ce1142abbc1e3114d014639d868a809f013c028557580d600aaaa0c5050716554c0069540aae7073406f9400aab310bcaac54b78bd652daa03c04b280d55c60df80baaadf0ddc193556d80b2499aab5c4c309f155a6244802aaacf0ae4a56556584fe0272ab1c4a12a79489e25092272a795586318955f903a2342aaec56f0b514c7603c931d01ed556e02180a2aab31c441e555578fea555640d8258aaa70e2c0cb8174aaa30dd4193554f83464bdaaa6c0dd02aa0472a97c5eb2a5d552e1b2831eaa930fa43a2554780be4d62a31c5e928c520de2f6850b26761242242c08d0bd209bc1c58485106e1cbc40d8175001a531a90cc0412432217c40d88c10b0612540f1826b0bd2483ca63860d062a0e2438183fcaa8b0a34052554380a613749c9846aaa8347cc914817304a606fca3a553f892e00ec22f553d80a611b2a9dc45f11221492a9cc4190581) (ReplayFast.packedGroup 6 0x9b412c4cfb9bde35d46e8825d27420c14184803b03fe160471480bf08f233ea6bacdef1b3638946d48d750a22025401d849701160c2c1838309283e388c9fb8dbf0bd60aa412d88170f3e013423b8cfaa83f022c185830900b21e7c40b941f0af652c2a0fc3070612186c90485e5283e36faa87c13103bd52c6045830b061201643cd885708c136a6a518d9b0076022c18583091b4252c46ca80590f3e1fc446f85611b5152c605f847719dd528e0c98d8ca9431064163547b8e7a4a229d0c03b01160c2c18383090ffa48a43cd80ad04a5366e01d808b06160c246cd88570f3601346778d9b2742215aa2fc4771b29152628085489b3700ec24b845f097e366aa0fc2a904b55046134936ea78b02fc67753a188ee00ec045830b06124e82954c03b03364ebc92e92a8a7431e6c02c8d94a68706549715327897e54fa984c03b06120c142c0827f03fd4bf6359858aa5c70c2c18393a0a56f4adc31f52df8ade174c8ea52cb86120c1401c81fe801f1f7400752a986160c1426380fca54f069497e529986120c1401c81f8a51709dca0f52898a2206ac29f527b851a028a932c5ed0c81465e97d9313221710941604fc9870a1b7a79fc5990fe53cbe40088169e3312949694eb1897e4e7a73ac04b1341299e081802a94c714cc2484a5fa3960c0252dc491148f11649844a398352144404880a1002a005c92d81cd280128ce35386da9457140424f87d49443190432284290bea155c3b34a0b8e9618fa4fbd45f08c127a6023809e93b71404a0949c18bce191c30449b987ba4ed20eec08703ba50da4dac0df0305268624f93c4886b18ec24840378dce00dc21a4987a0a6070c863497b8dd61c6a4bbc6970dd617f438c496d8d3e0c724acc0950122253699a934292431ad408894109153082431488a891c31a442e2885386de1b3a39ac6230ea10e96247809312f60b0a151c83d10590946353923681af1a3c2e386ce80ab0814116404f8d360c7201bc8530e31006600c8037009e123c048828f0c35006601b804f091e015400c8a5f01ae296c30c898707d242fc3c08a2081af123c06b4019809e123c00c80d78e66186200cc04f091e186409089f700aa00dc0098019003e0fcc1f4920325ce296c4a6811714420e0c490808505da03bc4d080771cd100de027848f006e186a043c695063500de027848f0c32013c14480871342563c505803714420bcc4ed80e914be035c0da89f7075649ec4a641b586e605ae357926a81d31e4c1bf920281af296c2e38a5b0f2a035c3ba8a6723d249944bb40d78122024c8cb8fc91e7e11e405f8eb0806f563c505804f14b60a2404389a1059617e41b38403006e035c52f87810b8e198c21987ab11b5035e02780872b1e282c144879125ce528a01bc3a113ee1abc4b88a5f07420e944fb894d006e0cbca508115124213d451c4087809e123c30d804f091e025417b82f1051228844ed861904a249644fb8a0b0742291c84e80af055225dc86692a90c850156027848f0c35013e04382cb009e015407489f7036a28841af80d705e205ac4ed8a5b12ee10144f492a90a82299c35d8779293a238206bc09101ae3baa0b5c09305e2276c0578f8c81af56ac4e04087ab365672027c055036a2884048804f0526567417189c0809f015407489f7060a06d4510835f0596035c11f895913820bc44ed8087080a296c0488297073e02540498a330862282c42492dd2b4e299c9548977015e3e3c69d8f831d82396c0b2816b093a00e4027947881af0b2c02a80e913ee06d4510835f060a087404a8091012625644e0829705e20e7c4ed8a5b080a021c51984311416212496e80d72b4e127401c8a67255225dc0578f8f1f0607f40b2950e81af02440498ec11df602bc32989771e0215944f4408781223bf4202809113820a5c1cf821d012a021c0498039215236ec7cf905f086207f40f180ad054621343fe833d01ae1e6a0dac1b513821cd44acc9592b6256ba4acc2832b5d1cd60488f2e836b03a40da82f707d2566c4b041b581264afc4ed80912512282c0da82f7052906d64fb8091138209341d4910b28f63c62074c09306ea03a451092bf12b2276c50581b504a24b8c4e08977049a106c227879514b6298c30083b122b106d64ac8a0b01264afc4ed809107c20f941f189c114c6253404c824d1e4a180452d40e9812203a41cf81b5129a1cd44e083ef07aa0a4c5318a0b05960bc420186eb13b6296c3bf8437109220f496e838f14fa059453392a912ed1cd60da894d01220264ad78eea836b03a41cf803707da0f5c1f889c11416298cac981b5064a042408a8921147213d452f85e11ce906d63758403012a02440db851f036a24841b484311096222452d86010efe1c720dac08302b5048e084815c81d309444e0812301d1049608481b482470ef41d18a632596282a074c09101573bc4a8c90ca80ab025404889a1136a048c51082e706ce03a44bb896d00aa049453187350156039c0da894d077e3bc40c690528e6b0e7c1ea83ed0862282c4a688490dd6059441e838e815726d40918a21024a298cacb8735141602ac17f4735812a528c1d390531fe60594084894c824b0254ac783ef1416528ca509299129901564da8123144203a44bb896d13420d9c173809113ee015414b839f08622134424884b106220f444481251456)))) (q (q (ReplayFast.packedGroup 6 0x1822885c8f7221652b2ab9c29b2959554e14f8630aa9b106c225417d884205f40ed554b834e076aaa3c1a1136936562888d94a80b1444a02500fa0224024805900f27c64052aa1c05f00d611eaa97c2b50176106c17e47eb8fd654bc0cd9058aa5f1fac7ef551ba3b211d42d55415a14a42aca0a904eaa3333940c380e327b14d0604b93352681350e0de8d430375541624b803b032a5414a86d21d0139515e0339456aa0b14140ca852aa99f122c30e54a380d24d62a3ec2b50175504e36286c727fb01ac23953bba776067c0cd8ff2a77743140cc8ff8a6af125c01d915b22ce40849a1c199098a4c2604e92cf08bd37be24b803b03260e2c6f7809c9abb3574892826d222539de28285011ced1fb69d787ed2711357613f826922b5356e6ae84c7097e356a6aecd5d098a38d2965c2890e7a1882954ce671d0a4a669d792cf1c4548462c08e4f83c627da70fd0ed03363ff26fec23f295a0ad415888f708ae017c04980451ada4ce49768157283234fc3628472847f020411d823f295a0ad415888f708ae492402f809325da34fc23986c50b2a37f270ac2892b15384684790a321e237ce0f193fc9bdb1284a624da1a12609a48534d778a0e1f526a7c5010bd6504a67dc05324cd33de186830f07f93396189830f030d2516847819520990c0e05b81c926b101ce67d80731a6d074e404881f055d01ce4a281d304ba0c2c1838309092e00ec0448d7d060601cc04e43038f7e1edc40d879b280e094a039ccf700e6368404981d304ba0c0c1848305092e528c0cc8d4f19ca35842888d771b2a483c22d84891b9f15ec9db4cf79b1a01ce6d081d304ba0c2c1838309007602241448df31bda373c3d1804b245e0a6c129881710024a6496580730b0233dc23c8e1e9be7206c402825d060e0c24144873d1bda373c12c92cb1b5317949084da19b4225160628da91afa25146bb4da19c22074c12e830b060e0c2424b803b011236846f9809d0f7e1edc40d879b009648bc14d82531af938460e982891b09381e0e780b69c070bb459a41d399f6074c69b4df9803602da0e9c1d3018a33bc6d493130536380c6fc8d7c9c070c2424b8099286a35da6fcc3070612125c01d82631bf2094a0e9c1d31b0937ce0cf8d8c9b5336a46d74deb8a364eea6cac093254e0694ab94d4b8d9613f20e9ccfb03a634da6a1c0df03113166337867f0b21074e1818d4303a636fc6d78d7d18b235da6a1c2b90bda4d548f0864305f60bf405d813b08520dec8f24d3f8d8e04f41ad4ce98e66525a673c6c528f9074e0e982fb05fa02ec20d830319ca472c09d922e83a70c0c67381d305360c2c1838309007602246be8cef1b7e17ac12d8475102e3654029879e99cf0ae42f694f923c2190c17d80bb027610a48e54c5986120c1401d82690b02533c98441d399f6074c23c8d4b1a86251469f4c51894a4d5a0e9cc5900be48bc158829b016e109423c81d324920c1c18484970076159c7d884770ac216bc6748deb0bd6096c40b885b08c215ec30d8621091217bc4238c5100be48bc15880b7084a0c0c67381eb036a37f41804deb9c0e37cc70a8e0319b71664326874d19b533a69248dbe98b3017c91782b1053602dc212847903a649241838309092e00ec23b8deb0b5e33a42f5825b102e216c230857b0c3618842f8884723d2314435787430f2a0c0411d816a98a30c1c1828c5918a6189c6284dfd80be024c47d80812a0937e640d950c9b971aac2c841d388f2125c01d81d32492017c18383090e7a188430e857b0bca48bc14d84770ac2118442f88571036218c12d8e111c0e37cc6fc93e31c05074e23c8deb00be48bc14d80b7084a0c0c1838309092e00ec67485eb04b6205c42d84610af61884399856903a6339caa388fb19d7110c1804ce799ce16046754ce9892e00ec6fe92a91b9633a442b91f3268537ae9248e4f1c2237ac4a2c309060a2512a67c817100207fa6b6c15526713566098815c99d3017c05b922f084a0c0c6b68ce9299e35624fbc04113ed00de3b98036a8f300e4a3c47a7806a1e9a9bec03f26f94e3e135938ea6d712649b54135892a04d29a2c2612689545e24f9542a9df1294a9754dfaa36545a476c50711d94a7e1b8929ea93f0d8ca4f53c1811e4f029cac0412729240e32589029d63124c75841dd86ca0772a65c5052aa5035e3bd80d6a967128ca6f54b1806a4d82a31c26528c53cae1cf8f2aa29309f48a454af808a532aa2fc2852a31513e1b994aea72f01049cb541f80664e5a945c49525154bae01f92ea91c70c1447153c58836549a454c5b511514efe022954c810f0d9404353a18812568a985c4a329dd49fe207927ea5cf1a54aa552d5892a513a95ec3652965388e24d930a91b316e446c41b587ca06d26e8c79125cd183e1bb860e9b8b1b1c96a4d9b8d4a4af267dccfb1ba20a2405f8cef19f6366c6d0873d08f21874a4c85e51b7e159c23b8daf1b8a35f46ca864d0b32388a984c307061238962f582589c4712a418383090552558412d4dd18182361267dd3c51ba233ec711825d1afa38946d74e298a2254a26e5ce07272e372a711cdd119f6517c01d849701160c2c183830900b21e6c3cf879d10ae205c4328e231b7e499c703826d0552094a712d3a1261235da711d3bf241137be3df85eb2aa9374605f8da988f233ba6bac3070612) (q (ReplayFast.packedGroup 6 0x3654029926f264608742ec820100f228840779000a6470bec17f841b03b6144424881870dfa0f3c1cb526fa4de087496b9323040149be17d82ff2632045c9f0837324dd4fce14d82b92b7a42aa6cacd991b2e436c15c80b923c202ec0338a210bb20becb4682fe8c1700ec24b8d791af6422c84b82b90172478405d80670c16423cb0388610f8202744a2819f039a4d2c84491cb1177110c17f460b857202ec0df91e100ce007405c8d7b1af2159c51085610bb2423484882ff2a2e141c26e841b209a58a41ad8fed088636520a5c4972c2a56a401d80890bce11d445d860b0b06485cadd885f10ae2184402881b10c61f04b4c809d0fd6062c9dd93252c9e111c0a593f32ca6428a9f9cff52532434a305d08b1fda182c4edd299211d22eeb0a84750bce188c24b95a9007622ec2c192172b76217c42b88611182206c43187c1013a5a644ed96532ac64fcc708569b80ce110417f49db8316022486989db032a435497b9054ad33159c86e85611bda5a4687484dd21f522ee01d84972116182c84788bb2c0f580c84648bb8bce022442b88612c0e276c3e0850521220274826818b25ed182e01d84970112159c84c8561211a4244b07886510c622ecb02860b09fe1c0c47a55a9850656a2b0ac0bf092e58547b9969125323e6423a8f952d2e219442c9698ad2302fcb485699a7663e5ab0ac0bf2c2a3e32b4bc5612d2b3e5cb078f9aa9134a9ca0294892b45585605f84751f2a5a4407382cb0076125c2c1921710be2184402881b0f820274b4a8f8f0bd2078cade81fd2c2607fca638205044a0f1434d831d08165852b4ac03b242e160cadd96531f465a4e2b38f98ad2309c47c7563f861a58fab47c8630f6d5a3620d835b08860a5a3a9d2dd0ea55a2e73f93431d055a263c88120ad0f160cade96859e5e07f2af9c66d0cee1b0caf956838bee1242b40c5e70afa191c978567f8a3a1242a6acd4f033e5352b3ed2172cf7204c6f9552d86de54b2b3cc5832c2559de2ec82fea59f21649d951418b0615f48a04e23892e388c96792eaaceb160c30452c5905e4b1289fc5830afa44fab39c4a70fa959c642e87dd01fd59be2c19092a79f486c29653a38112141c9d193cea6ef0a6ca804d07a6ee4eba682cd071a0a0d6ab36c4f50da559ae2f386490c0959a62f386470c09181e329870f0c0d599e361864498571b2c61556658ca6191c8a356639d2e12fc74c5661843a577a9a1c03b092e4d0a0a5d5bd029607f2af0c5832bc2485a305c6490c15597e2c195bb8c9256eab2ed3992615596e0c5809c8bf717ec29253518bce191c9a8460d89ba1522290c08910be215c43088c10faa1f0430685210139596601d8497264e067ca895431a73250c2b2bc38b0326560ca6a414b843a052ab2ac2172981594e01d849710c21f0404e88570112179cb0385212c2559467fb84bf1ff1593e87989db21f5568e0d295a298472ae461584f318454f6e2bd93daac9b0634b1994d4ac970e2cac15649a35e160489956478326432a910c5e70c8e4882b22c497007615f423054db898e1404a6d55f781ba57dab21c70d23dd35de24f8d7696c317145b05641843216bab1fc37306b558f62c089f6ac77216490b511184ea098c888537d8a0a4df278cc08d0a0e3c62b1cd4ad0432442ab1bc4bf29ae580ab1ad239246158ce2528d76ac5f580c282962ea76700fc9d95631828a064407c562fac0e215aa5bc38b296d58b631e85e2ac57179c96952efa5de181ab14c1452b99589e9d788912c455896093929eac47141426381910a4d588614d9470ac3f0a7c2f581e326dd58762cc8a6a9c9f160412f8e4e907320e4463544d811e5132b0dc37f0bc558663c482c4ac2f10642265615855e20944195613892a1184b08d2430c19583e02989a0ac1b179c4ed560b837e4a9ab04c5a10c7d581e2f384a10fa958162f384a11071580e24994b0ac0309ec38b948e90e710743b445098a1221caaa0c1972a8153b6a76885cabff1bf41cd55fd898e131486f55fba1da4ebc7fe55f9a1be1c5c86155f781be076aafac18b0235353e0478d4ea61f12fc741473b8e764c3a305c5e70c151b5e36b85e2a8070684a0153b98ad64ee42cf55f38e8e1e62af8c4dd143d57be2f3864b2ba557b6ad9885ea8e351c4ade55eb8b0656ca915c655245557a60e788f6abcf215c0029430abcb137452855e389e62942abec3512af9578642f88c10c0d577e2c189f6abbb0b7c3f955db8b0615f4849538f8bd24e3aaecc58325e1575e1dc81dcabab4a6c36755d38082160c13b92f0aba30dd41f68326ab9f218c4d055cd807e131444155cb8b32554aae4c1ad013d571e022815501ba0462ae2c34f03b5570e0d18186ab8304c41ad55bf90c6499a09fc15501ba04fa0bec13702f956f62f4826b26f548ae2be85e904ca48ac00292f0ab77179c97855b98a0a065c2425305a1c612fc876522ba4564c14a2155b7883e0b02aa9c5eb2aa5243615e890cab6709dc46085e92b6647e298ac27b262937e60e78df9031156d601a82650442160c0fe51f984ca47e2ad9c81b100a07f416b937aab5f17a40fe88070c19523e2f3864b291d567613b85e92b3a563aad5c1a92b47144429f528b853e0994945559da60a4deaacdc8c10c19565e3a68ca4ab2706b408f4d77811a35da945cdf3260a4a2aac7c58304ee) (ReplayFast.packedGroup 6 0x482418082fb0bde03a4b3ed1d90bc53aeeb5c80e12926125c01d8ebb2d7e5b042bd846110ae21843e188630f8202740c584751d023a140ca819f1ce639fc06f82892cfa145c0c285df037e4dde9bb82faad833a0c73d8e85264e596442f8e7f10360a249048e8d279639e2b5fc0e11d76125c01d968d29265ae40708ebb092e00ec965839108ea15847408e731d0639fc743819329665a3c04e4ebb817e0382750cebb1d324f2c75056a9897e3a12b4bc6a30e850386070966388f23e72a58c2890362598aa2dc175001a09629fac5390c3137be0f18dee81c303847ce53d78512188439c93d681c303847cb53c1833e3e4a1c8d405254e10849fa40e1ad72524c24b803b08ea4f0472d8f9501c23e64b2c94b11f263e3442f885710c20a2440d88630f82583c04e8f9b031606547c180df0a2e061c2ef8f8f07120bec0f1829b04a5038624b803b1f2a3e6469e8d392cb252c47c9885710c20a2443187c1290e188430d960f013a1ce49ec8f9b031606540708f832b865aa40c28391047208f40e5835aa7834f0472d53f5a5960e5c42385f10c314f062b08475092e00ec7ca93c11f3615eca2d960ea78311d47ca8d391a7a125c01d92cb1f264f047d085ed2d2e186443285330f724fd404e809503263e0a9e0cf8f092e11d47ca84a10ace15847d18f9b2c1e13743a6886510d24f0444e85070a9a582c7c156bd85120cd2b5dc48b0a7d5ae60f38479015a43f20f3c0ad03ce5ad2b5bc29b26f55ad60568f9ead674e64a5956af8b62178ab31c73d25963854a6785ef27e2164274fd66304d23a7ab54c0df2412521c31095c30e660e441e982f905920d0cb544e9d9d2a09a474e56a9a412188416492032b6308642f14fa99f5209a47da5493a92611e46d054e7817e3a22a49c60728bf4b2413480bf1cf54b2605f8e78a4df35ec1348d829b4b486c7584d75a1de065482f47cba90e524a38ad0a304d2423a384d5b12129181e7c682691f1d1426390868a83cf02fc74541698cf613320a5d2c91d0902c625485070386539a056c0ad0296517cb548168815b052cb5780ad28be15f401d849708c2217c46088610f820274303847710ae218c40d808924de067c0c987cb0bd235d4b09870f0e121c541d994c704ae079c05887d52d66434c6d290df29ba52cc26d8508ad67159c2b090dd21d252cc87d526fad5e02b40a5945f0afa00ec24b846110be230443087c1013a181c42b886324de427486184a30bd252cc29090c70ac24312303cf93033e3e642b386071f455abea2f814b2d5202b486484970076576c23088610f8202740c5819f03260664876905d1ffa4a9ca0280df008a10842b096ab83be0d140aa93d4a8bf02b4a2f569da6863e5a9f9c41d0c8549be23b90c086330a5c17d42a385665a72056d6a9029602b4ad48169892e00ecaed846110be206c98993f32d0249bc84940ad85465aa40a595a9073e01c424b803b01120b2caed846110ae218443187c1013a0c64b578169253202b423b87ca815b118405688568f97427c85090a300b226842b090a482d305a47f740ada8e2078c056920f01da1e6a18cc03b092e576c230885f10363e747c680cd1f1e5aac3e585e903c64a64444961325e2483ca638653063225ea614c56121e91ba60d191ea89af1b2c26b42a381ce17e4b548455029656a41cf8071092e00ec04482cb2bb6118443087c1013a5aacb578c2902d3118442f881b100a215ca3885e903c607f405882a72c261f5490794c70dd20d8434d831d02d20a8a614c14b08ee00ec24b846110ae218c853909f21425a042518059261626848558597214a5acc2f2863f0c821d6c85686530d9630a466888dd146648cc1789454ad6700ec24b846125e2148432990a32d63159c85656af8076125caed84610296424c84285e925e2194c84c8567211e148425196ad88ee422ab55d5db08c2217c4028f9d1f1a03347c787cd0bd2078c0fe88312c26483c113804e85470a8c1c756a988f2052ab53c44706015a961ac834702b95a8e29d84cead4311e4853569f898a3e5ab4ec2b706b53a7e75084bf1d3d5a6622782fead1b15ec230885710c611d42b08e812cfb3a0ca598e86aca7472c17d414bacfa052c01d8e790506485c42f881b2d1a16ccb29568dacfa02a4165814b1cf203343e6880d242e217c40282830b0600ec24b8e7b03c651c40fe920f040a0d84119567dacfa052c01d84970112396c73c921710be215c430881b0f8202740c58e7b0bd2078cade94c7015a02c41c4879b0faa03440b384ff030e39cab3ec14b2c2b0a0c73c5607857242aa0a5c14b2c0e488c42f881b0b6600ecb0a82712ca75a049f99322ac9f08a40fe53f385724fcc84b56158076052c91196072c2a5a0442f881b0b6642149f99322ac2b0a0c8425607817e3e3405f922310be20142be803b050608a40fe8f8e829702fc0a58f9d21260a0c9379323a95a11ea937d21710be206c14d93f32cfa429a6cad2030dbe1a9c29f460b802a005ca00414b892e5854ad485f90076025c0a584750c16160c90b885f10c2201440d87c10f6a02740c593f3017648bc00d801100d23654025926f043a08f41008079062a050407781171aa635449a587eaa4df48bc0338011003602ec0c582ff24de1fac9dd9325088e15a26cad22f00ce0074008801b0176062c04985670ac2))) (q (ReplayFast.packedGroup 6 0x4034805900916b2405238ac715209940163f58097036e133c8029011203a408480d901916b312fc2cc8b58a00b413c38ac7ed0e293fae7f5856893b711e492493130c160a6c4ed4feb888e5b1cb5e873324aa31649b3460b8c1611e405692490e12125c01d80890ac211dc12b873d259638542bd85e50bde11842c888570d62218c944941504d2424c846908b21224f8c84b4fe184da443252dc56103b5182e305887788f24c4c14d80ad249236f2305c60b0e574bec98982b50ac257dc23c94b10e5604c40ab81db034a573a395c045267208ec17893d52bf614ec08e460b88f2125c01d860b05121cf49658e15299e15ec2f784610b22218435887c12cb614fa305c4770ac211e42b392fb26260ad414d803b01124924049860b010604c49e2830102ba076c1a3833f0a221d2447a922910c61cacb59900e8e931c9c39b861514b51cae24b803b0e561d2404e87bb10b64ecc846474983324222395c49700761cac9d9939721c51cae42f886110361f0404e81992d55182e2b0856726260ad414d92fb092e00ec044805f2492024c8c9872b26ae1d24288860b031614f404e88f50f7648a442d84610af618642f2937b202a4ecc89a4749892e00ec3a48feb205d1d2624b803b20f602743df87bb1036216c9d9908322a91cae049805f26264bec15a85670ac2464c23b84790536125c01d808924921cac288860b031614f404e88f50f7648a4431887710b61d249d98847226244348979127226e1664a7748479be64e5c8b14749a01e37cc802460ba6260ad402f80930e9208ec30580848e93339497d81c926260ad4158805f26960c9c93c8749072e005404282f11806364a395c1bf092e00ec423809d0f7e1edc3dd881b10c6216c7f0900f27661cac83f4fe19be64e5c8534847ad6a211c7f08ff2a327125c01d844f05ea0bcc1a2808503b6005400b85112802062c29e809d27b61882808d01104d2407a802d005272e407a83dc199031a41ea8b0c673257141fe8b091c720d51cae24b803b0bd63fa40c6964d013a1cac8974fe9a0fe5a748344c0d8d1219f46064fe1892e00ecb2b8fe12d3a3fa27f5d0212cae3faa7f3c6d9070e0cbc33786af26cd3f967f28193033e3f9a841d1672cae420a8aad12122aa37cc8c956c389ba11a2a0dcd6d283536f624b8709212a43f4b6496c29b7336e46de835aad8742a484a8df32205276e24b89daabf751a40b5862093b7276cb61881710b657eab64c813272d5b1e14496a6aca30ad4158927900be0e5cb2894052d8a0c0c6cf8da72cb2364ab62cd9d1b4659646c7565183b602daafed5fd2ca15b0e4ed8e1125325acaafdd3972bf5276e4ed8fecad7304c40ed56b5831a0664829474983921d240c356b3a00237cc7f756aba13a37cc866569dacf64e5a9eec85710c64f72a77c64d29dd47d62aa84e68e5747d46f940518e560142b4ac189030a0f441ed8300a4f319dc93c55cf80be1444ae7568d8ce217daae7c18719ca0e5c33b9358a7830ee459c43898712399a7d4d3c11f31211e82781932139079e35884cd0d0a16420e5c0ad03963ea4b5a81e721ca02b48658497007602249a18fff08ee436485480592cb243bcb468511280a4a9c21088470ac223d4ae790f6ad1b432c968905f2c8f0274b2b838b0f7e1edc057881b23e6524e0b78173001a120c12c52d1ac8e417a925d24b0d0a134a7d4c1cb01c202b424b803b03ce5ad4a4993970b02217c430880510361f0404e818b1b7a36e47d490ef1aea4a647ff80df295e42a49b281fd25a2440c10e815505460bfc17d843d079e26d4b45d46d030d3ea69cb885710c6439423b8fa921b1524e0569094a8bf0fb408e5377898a12fc82052d1808a078c0fe920f043a0c54042801b022d4aa60a08d4a9f5352cc2b090f69d77131c26291a69d4301649ca4e9d86ea4ad20e5c0ad0e11038607081cb1d3a3a847fe929921d93a860e58da09d3b072c07084971d3a3a847fe856121ea438c9d9885710c63aea7d2c867102d3aeea59847721ad3a8674e81cb29cd3a767ce81cb88f2072a748c35506860572303d22926f5095e12b826d04fe42120e5c1cb01c2181c05f8e911d3a4aa401d84972d19085ea60821706b53a760e580e128be181a748c0e10396181c05f8e911d3a4aa274fd6b327653a76965968b1ccd3a460e580e10c0e02fc24b803b04ba0264748862124121c0c74f845f10be217440d921b0a5e3a82303ce5b092e00ec7b98e9d0af6118430392991f32215c43184750ac25a547ca4e9d9ee6181c94c8f991ee6181c965969d1f253a469658e9081ef3ea4136827f1f4901d60fc800900ea03da748ce9d04da09fc7484389833239fa12bd09d04d242220e5c47903cd038624b803b29265ae40708ebb2d86095c2bd846110ae21843e187c1013a062c1c490ed033e0654864905d0512037c85381cb21ea353c87f949903a31ccc2b441cb9b6a36c428b818508ee06fc0e581d121ae23ec9bb4389831601142b094b12192064c82e80df280a4a9c21096aa84af125c01d92d121da095c982845e84af429c24b803b10be218440d87c1013a067c0ca90c920ba0a2406f94872412186cae190ff0bca0e241548256a5a315849658391092e00ec85390f5219241740e1850703260e2c968809cad873aeca7380e0ad8354a423d4ebb88f23aeab5fc6210c36) (q (ReplayFast.packedGroup 6 0x19f46f18dd525da15f412b4b5996b208fa68fc0ff008a010468f8b592626556c14d825d28e25a047054d1f8082028c989825d05365a04a388e0896b303fc98992fb2ab60ad4a3349db847e03fc0b8931325f611e4aad82b1056a115417889db1bd2379ca0d49db81fe37f492482b10b5e097415a829b248201140b8805f0126276ca338e0f1c9a3904249969c93b7392c71792ed0b02095e2cc8a58847f492412b823f00be3c4c0b88f6b16b248ba11fc9db01fe37f4924847926260ac42d7817108aa0a6c12b823f1e0e3c3c5f2c5990afa191c666423f8bce485ca38885f1e363c8c46784a10b32191c31840ff81fe08fc0b8825700be49247899143202a010c01f91130bd2346498992fb08f2556c9f582b5227e0bc41439613010a449438b813117ca50ec89d4d1980860974051423f81fe05c423c823f2ab6097484a8fed007e5a048494d15918e232442c886708c20004933467b89ba19ea11fc23f01ff03fc663c17124924c4c14d910328e2581a3f7c28705f503fe3f78043008205c402f955b27d64c4c97d847904ba0bc4143818b05360ad4042814102622f9451c942901fe125490b968128e2217480f916322d245b490d94d881ff01047ff8ebb01fe118c9d78cc58b0246e25f2ca5b037103fe42f885d10361f746f980ff062e45625acd6211e4d276e0b882571df92516020826b2d0d1fbe989829b02e2095c77694711df91cae68c8d1706b511f63a68cca82e353ac12b805f262602dc15a817108fa11e468a872b13b519ee5f28cc50b8e331a23ec171008a37f498982b50562017c05b894504ba53ac12b9249012611e439585af0496276c9768ddd283219b433c867b1a56348c68f8d270b2213342c08599097e32c2125c45b091218746e5861a82e305c4a75823f84ae3baa0b8c25702e2017c05b81cf037e53ac2b08ef71d961fb476e41718fde492402f825729d611e45ac847d08fe12046b8897f0ad24c4c11f824b016e06fc14d8171128935c69898b59092611e415a894529d6095c92485671fd63c7c1338f368fdf2d64240847f08fa11e402f80b7037e4c4c158829b128a0974a758257249236f4180856908ee48fc2d781719dfe05c47a18f4b1eba3d8c2cc86cb0c9a33620b8c25d1ae2226444f889b0fde233c4338dff1c224b2c70a8ed30e7a122c76688471df61ac429f818b02e2002406a92671da137fe1338eec9b7b124ca7582571ad7159c77b4b5988f24c4c14d894529d6095c9248d6b16b23bfa6b5d31308f2010415a894529d6095c92485671ad63fac77688571b7a099c79b8d4f1dfd2d6612e94eb0ad22d64776885f10ae099c2f588cf1bfe3b347698e111b793b4e39e92cb25121ac44234e11a19e384479d4ecd9dce3ba47728e118c9a31426ffd6331df136f679082671e7135b62c08f3e928b53ac12b894526264bec23c829b056a35b410e823b0e56276c6de8ddd1a2a37fc0f18df300821604a3249db808a53ac924945703923fac4ed4d6da626251423c829b29d6095c02f93391ada055c6de8ddd1bfe1cac68a969d0926349469393589bff017c6948d2b26b1377698982b5249234c469794189a2b4c4c15a8d151a2650626edc041286637ca6ded313056a346468b94189adf19e40f54d6990b611924a2d4eb04ae492498992fb08f20a6c15882b5037e11dc2d78d691dee124c77589451dd935a623b94eb0ace15843b48eff1ade11f423f8d691e1e3c1c78a8cdb1e1935a66b48ecd1dae37cc6b8889d103135a66de8df31e3a3c6c7908f230b0235a26dec041102e206442d889d1ae23d2c7ae84c50b02118a6b8c54b0e9a3c026b7ceed1dd659ec5ac4d6b88be35ac76a84bf1da535ae9d793b31e9135a601f84c509ba4f742314b598082117c9cb8ed9098a3d324a2cefb272e217c40d8df31dfd211e30e86210bde164238ad3970b024832305c18d20f1095e92480ad26260a6c23c8dbd0e2a182c98982b5092e00ec12b94f328ae211c6ee894516b21414a6884bf1bb63764a0c4b59a6260ad46b58d692831211ea2b94f3108e1c546fe860b08f24bec0df8497007649241348dff1c222d647f48505092e215c42e91f3243653c42938009097e45748b1939522cd2d66a2b94f326260ad46b78d712831095e423860b08f24c4c15a92491fd6095a423c7150c1611e498982b5092e00ec924884705123faca79945716b237744a2809d0f76216c230845f0af612fc310900920d12d669249313056a11e430588471fd6515ca7982890e2a0a6c24b803b16b237fc708809d0f76216c7f4c45f272e12fc8b14e11832a413a6ffd313056a38046ff941896b3125c01d8b591c22118422f93970af612fc80286211fd2402638195049c23217c430881b0f8237cc04e819520c12d665ac885f103638425acc4970076117c9cb9304908f1c5430593130536125c01d884716b253cca2b93411bba02743dd885b08be12fc89090692cae44326eed313056a37746ef9418908f182c23c93130536125c01d924916b253cc9a0809d0f7e1eec40d885b08be4e5c8028df3108e12fc8b45005a37612fc8d84b59a5f6025c98982b50c161c5402289db03925944b6283472831276eafb81db03760d1443bc13127a91c5643b860b099e11e49249313056211dc2d792fb037e0ad404b89db04ae3faca7981b70fd6401413487152022) (ReplayFast.packedGroup 6 0x58d49df423b847608dc47d9279260158de31596278ea21984b11c8d71211199e33088d5115e23ac2cf86670d9d588610a857703d5587e0fa909293d306b44f45607a4a60e5c06f851b2801577e1a783410481573eae7924121e5573e85f95cf1d1e00d4023849328920284831818b0a0a534c87455d7892658daae7d24121e611e4913d101215a393c84c51f98bd6193c913480782e2201c8fc55c98c8618fcae1c2190b5956fea9196b8aaef2ba454f85c715d555d69cc8462aacb03540c780f8aac3035401f818d24be54faa7dc1a7219d4eb61418d68a753160c9be52c180b2230a4f4c28d13d1302624a95de980b302460283c707823182602cc09182e0f146024c0987760efc1db8c0885770aec9a55269915e2352931d4fd0cc14506375871929f60e3a670c37502d51c7e8a091c48e3b1c74332871e98af0c341ba835a93c7106c0ef49c7884e4eb221dc5d1275110de21d8331086d26c64d883a907860f045a749b193622d0c1e38c5693630ec41d78b46934f0f0c1d88c4e93271a549609436931f1ddc3bc8bf685c349a493142d1931e0b844c982d1134d0b8617082cd13c5263e4e3898f05ae26c266ec3a3077a0ed462b4ca5994633746708ca4aaaf0d0c1aa81609d5b3ab4a8dc221229308ac8494ead9d5a088c74a4f2b9e564522651c74b194535a624b8d689c1f126470755158926588aa85c4932c4d38a604a8e28a8570864a8d537d89264df2481c4a912054bae12f9576a3db037ca154c038d42300a897c40f23d904fe223912e80c3018409f40d786de035a660c49325d512d609e8cc0827304e425a538b811e4e2aa00c095280123d604488f4a6df023c9b7531d80624c72a32c6f7092145c624f9464a2b315948635149a29245641319170a01f161c807550388c222442955451a3c2019c15c952f2ca547ee24c85e728a247ea727c2230926393a913c599053e489a9c8c63f256e4cea8fed2392721330e03c91fd2c9d33062aa93a4997f062c9f54c938e7e1dec5764c91997e3244649877f198532463b88779192132fe65f8c8f0ee63302888c27d222153c626284bf206553be0908116a9c3067c4285205aada481431854df8c9e166465d46318c8e16642f384a10c613c267a78f4d0afa195422a95151e1140b6355902d0b25536690682c0a9ab131425f8ed4a357576cb244ce399c23374653cce119c5328e6538cdd19c2328a653c7750ef21dc46534ce38efe338a670c7810eee3382651c7750ede328a670c77d19c140fe8d584c7207d53361a6868909cd52c63ba8779182951de6098c330ee630d26b4c03b1ad151b6a3695029ad335a404e546d8afa160478854678c7208647f4546589ba4c9ca708548a01b146c806410f851a043aa2dc1a72649512e0d69246a86756dc05d53158bce12643259314a8371a9c37054198e665262a0ac04324f550461c5958310860f229eec2150aee16b29edc25f2c3d4f5607f80e0a727129c26e939329b94ef62e39436a70b0dfc35293578f2e1b7a95cc0e702b549263be95d69dc30c6ca45823098070d8c079831e82d319b40b44b499806537c5a48b4307462d125a4c3b507522d22099c131026602da767cf371d9e0644770522186aa5332906d22f084a02da70fce1f1df547b6376838ca38f153c24851b18d4e1b7a5dbc0b905725a6c9174bb1976e0bb416e8bb0976f2edc16c8bd6a3271fdc40e945aa2db107420b8700a2d3218c98551678446393a8b1c035007e33b28aec09306220c4c22b9574a2ab17b4285512f861e0c34144912e80eb002c03a51438e660a3a89fc6170b2533960d38ce4a2770ee41d38c52a26f20040fc5131a7d2531a032c09100c92d660f1803d16b10196021806499ef06c467b4ce586920d341878313030651b4672512f8e660fda893c18b033606346d1901f1ac537c6381852a99ef1cf467b4dd39be237341368dd29be309a413f8df0a2270ae4932406586220c4c22b80649bf3145c6fc510d86be420e1d0907fa5d2215283dc6750d1213325aacb55075a2d2283cc1ab203d40be19f834d02c1408629d901f8a22339280ec1b30e7a0a3467b501982320ddc08f501184da5352807c5892785403606f83932b85402627390058d0251da7f5d3a50a7d3fa62ba85aa9ec71acc3454f43a9160c6a45cd68124420004adf88b89e7f1624a854f3984ce4dea78dc29b1be5095e02382569e1f06a4a1c8511002a06140c3842127093c1eb38845e9dcf073c05d4d699ad21eea772cacf0bfa2b2a564d41715913b5e25084dd2c1e1d34769c869113a151a726c2671c993b4628b81cf03093b3606f95c29c9b0e2c66347a180a612843d04e2f8a023896a25960e9c23488c9cc8cfa9c1f1c34b354e0b850e069c05248c38932023c4614dff86de08b26fec19d0e2e14ba6f4c5012a2d379e357832e9bcb00044d04de389421d346eec4dd0a9936f60c98851807255923e8c7d110a210e26b8c08f0bd6078ca084d2b8b2a07ac9de84729a3f02141a18d5899d717acab08df2936f26dc0fa89c2998f078c7124be58a0e063c1c581e30bd6099caab929496b30c5c0ff49db851233aa11fc199062e47b404e40ffa49203fc11f909684af0a1cae4423f81fe331a0b8c26b03f903fe11f80ff008a37f40b8805f2492024c4ed847908aa347c12b8b590d8a37945f28dd684af))))) (q (q (q (ReplayFast.packedGroup 6 0x188c3b692590596039c32282ff23a60874108823b249a091c1ae875512de17045bd496f95be589464747558d9e23bc47888d70f52198456f8c8f293e317a0b5c6c90196490412b8047284a1d142b2876d2892028c16580910b6611d43ca87870fa205ac311896f0e8e1d54b3b86448eab0bc43aa496f8dca52fc51a8a29082a589a3aac6230b661b24339868d0cde1aac357851d09ca178c92b86390d9e12444738a35143e4b7420a85450ea905ae0488047284a095c92080a328921d142b280cb0d921f440df847512de02ec0b582f1056219c435596ae92df0244023942504ae490405194490e8a159406586c90fa21e1c3ca84750b661db4165896f170619bc33f8b7f2c6a2de25c1d2310e8e19cc338851d09ca17dc2488a1f09de28725bfc6e5297e28d451489d5082a58da5bdc98716f602bc7cc8f9f1f1e3e3472d8499006656ba5bdcc3f1892310c2a2928e92df439c8468f97214204d487247d18e8a11d492c87950f0e57cc3e886730cea19bc33886ab0a3a25bc2fb8b79092200744b9922f03b125be2d9876d0596188c5c181d9172e2e245cd896d881e1bb4b1347d18e8a1e1c3ca87470de21f4432194bf057207644b947d18e8e1b9433f87450f0e1e5423a85b30eda0b2c0b581d9172e2e245cd840f2c6e589c3138b7f23b22e520b5c7470cfe11d4a5f9635003a25ba065d24104ae011ca1287450aca1f44065896d2482095c02394250e8a11d421686c92be6512492c80a301ce02443c3816b03b22dec3a396350cfe52fc00e922f23c22de25bdc5b306d61db433986750d1a19bc33886ab0d5e147436788ef11ae2dec2fb8b8385722edc5bec5d90c892dee23a85b30d920b2c5be84910cc20074311896f96f248ba0b5d24104ae011ca12874508ea16cc1b5876d2892496416580e701221e1c0b587470ce61a3433886af0a3a1b3c47388ef25ba235c4b784910bee188c3308c3d171925be4b7842b12d52de6178967c82d70dac216924104ae011ca1287450eda512492c80a30596039c04886f30de22e145c18b9d0d221b3c47788d716f205ac670834306820bfc24882c91302188c3304b7986d61a4436788e9105e23bc46b86e505962df4330862316f610ac9738b9103ea1024b1b8b78970719fc3378047284a164a5bdc6e50cfe2e1c2049637277e2dec8ec8b82973b25e4a5f496d81961f449208257008e50943a2876d2892496405082cb01ce02442c6896d0e8e159463181d9179a1a443498c53022a2e72631c0ff171d2f361b582cb01222f32629cb8b08562e025e6c6f10de612444c08c5312f125b60238257284a490433786af0ce21a34339858d01961f443a2876d2892496416580e7012215943c3851d12da2f346358c63085631fa635cc6d0b8e16ec6358b8b18fa2f240ec91d518e7550c8f04c6b88121db4165842b0dda2e044fc8c6b03b131b6204836b0eda0b2c634c6cf18cb526c479496d8ce619bc920944904ae011ca1287450aca147435786710d1a032c3e8836b0eda496416580e7012225b42fb8b7d18a717046298c55a9fa1b3a5becb7d085627f42484c53abb6198a5beca13092125b69208257008e50943a287870aca1abc356868d06d61db4a2492590596039c3118b7d11ce23bc47992dd11ae1eac4b68141023a10e462080dd0802100c33081db171925b662a90930cc230f462981f512d931562e085c512da30f6201842b18e21bb43a84b7d86d63104367496d97962b54041924c81971f441b5924104ae011ca1287450eda512492c82cb01ce024404b840708722134424884f11d64b743e788d70196033c038878712da188c5be85b30b1a2e3c91887470d1a1abc3688c3d188315f42c09094987b0dac203843910924b745e687510eaa1bb40e18c7b097e41625e6cc69085632125c7c6f30de25b025bec7450eda1b3c33086650d1a1a443a8963519a925b63a280710aca1db4048896d0e8e1bcc37894bf2c6a48e4b6085b30d9e1a443498a3a92db01c404886730d1a19bc338851d0d9e17dc2d996c08fa3490412b8047284a1d14a2480a301ce25b43a387910fa12de65bc82f116f91f4637786812482095c02394250e8a512492c80910aca1f445c794be930f261c7c94b8f88ae285c54084e52522294a5c2c0b7003a52fa3e8d24104ae011ca1287450aca1db4a2492590596024404b8b8508062f340ec80a9171e032c1b487d0979b02444c294be971f52fc00e898512564834b5c4b85942e52fa4b6d2590d1a1aac35186af12da3154640835f0e8a1db416580970f0e322c2b284090872213442788310f9e0c7c06581f501522f340ec82f1171e02bc620496d8d561abc35186710cde19cc4b68745012230f41d08c650f0e27fc201876d059631cc2b286ed0a3a31ac0ec8b8518da16cc2be8faf190f417c0e190f698db27fcb1386232d0531ae3b682cb092217dc31191e12c4e16ccaa14c3d88061aac35786a30ce21a343b682cb219631b4632878718e64b6c20186ed2b4e1d4461e86230c8e189cb378c6b08ea4762636c35f20fd25b63a2876d24b20b2cb2686ab0d461abc6688c8712da31b2b26c74501221d1c3c88a75297d4a462a29290ac6b1d1c941c67f0b2525b61af896c8baf175c963496d90aa0e84941896ca77f189cb135301ac4e420e31191d888570dac34a9082847703fc0ec842b0476) (q (ReplayFast.packedGroup 6 0x20fc5394c3f9a22369c0cf8d9286570cac20b8c3f23d6494a61fc4872c0d299e03480b686570ddc20b832b107f19bc1cb420f88de13a2105c377061a0d6c47d9221041e082c41ec10d14cd20861078c3e871b1bb441e92dd225e0a7ca5d42ad88160b3c12682ad071a20fc4104c839d624f244d04c818062130cb184c7f8452160403c935d08c531f691e8a3328a931ee24c93eb2ab6062c12e92ef0a5d31de30a87448c77122c2af863b18db109c2b2876498d7160411489f698cf131ca684c638c4a54f2629d2b7292d313624b84609893038479d4c478bda02e415c911329ea02ec32191e90c31310e36d922d0d46186261fc20b0055211634885c10d9d0f260f1838b28220f2416a9137108930f637b876297e317a4aaa4beb89ba13da5f4c58327592f362498d4e976f00ec0cf8894858f08341634b9d8126484a5cdc8f7016e019c2754b97ab22415a5cad281085207640ef933b026e061a5c6d69121b914263378681248e134a12bc53d07d61d12100c695286e509c47441fb83f64f6439685890c4107ee30d861d0b12161c2844005840200140fd417382e6445c8a48e9882e705cc8c082211d7105ce11182291d490326023942504ae49040519449014209740c580c902e62e325c8d4b32732485a0b9c173212a417c8548b0b21de1c44882856521ee078c8728b9126be47cc4458eb0972306fc0e18f9f01fe02ec47b8e8b053643641298b8f9f4a583a0b9c717265a428c84790590aca17a40f1838b21d6096428388171032219c3978173037e070c7cc80ff11ee3a14869960f2bf12e3606480470142062ca24924104ae50948659089218a414c28290c5093257e402094d2971315948674b838c562de25bfc45708f51e86865857f2246419c8928e95223e1264282808d0f4115ce2b981ea938f1554a0b496f8d0a19fc28e48bf8066593a0f9d3cf117d03264e380c9008e02840c594490146490412b9425012211545c3896f072a320c58581f318ce04540848971196e2bfc66b84f52186415c1c590a09617432c998905e83e712541ca8c8304ba2c2c1d08c9d05ee2fbc5c1838b16fe07cc8264b83a1422e0c8514b7f8bd2584a585d089161643124b7cb8708aa09745d0896f1712320c5c782f319a632745c68c67074242245bf909c971f2e8462680af01761f8a5c6c0e7022a04244b88cb715fe335c0938781253d2e2653295ff07361bfc248496fa196417c854838b190657fc929839b083e1bfc626896f015e3e7a5c3d5db188243f25c2c493170712fca99852e96ff17a457a4b7ba95a0ac4aa188f7057215542a884731fd254a24e3c0470142062c051825d28924904a128479138d2c2e24a921715ea217424192fe95eb0104b3c49c7938e2bd4851908f1d0a17a4019967895eb125457a885d243614bc29584bf0a0a415a57ad217211a580c73c49c7a0be43948778e8b0a0a575a4b6c76d0ad11bc62f4849f1c5d163633792828af31e5c2b4423b805207ac342867f0af259fa0b5c6850ce2133209dcb0b15da13bc57a40cb8262155c0ed40c9808e5124051924104ae509404887450aca032c064813b015207640b5823b0e8a1e543c886f082d71d14986858d02d61e5405481d905fe52d4378cc47015e2e620b5c76d24b20b2c17982f102d6271c5bd8791194232a463b87d112d905ae3b686230f221e1c6508ca918ee2f6464d86ed081e170cb13413b808e509412b9241261a032406587450aca028ca24809102760bcc178823b0b1a1bc40b58b7b8fca1e4464f416b857205aa378c58d0de20b2c3e88b7b05723e725bdc7450eda49644e38791195231dc4b6c62712d91f462de85b517a91bc63a28791194108ee3a284750b660bcc986876d24b20b2c3c887870fa232846548c77082a1bb49df96272106327a09dc0c90196490412b8047284a1d142b2876d2892496405182cb012204ec2d9823b0f2a1e443c387d1193e32846548c77082a1bb49df423ba482095c02394250e8a17643ca82fe8277011ca12825724821d142b294490b1a04ec0b5cfaf0f2a1e4464d413b81fe02ec917813b0f2a076c66f82fe826b16f45f640c98196490412b8047284a1d142b280a32892024404b816b0b1a1bc411d87470ce61a3433886af0a3a17dca9485a9026a03244b78faf1f3a1bcc17b8c990b76325a4b7d31f245d03263b682cb05e60bc437992570d9e23bc3e780c90eab01c423d41358b1a1d143b682cb0eaa0bcc17886f316f643f4853813521251d5605481d90b1a1d5484990fd214e04d487f47558de60bdc3aa85bb0b82325a3aacb97015e311211dd241008e509412b87450f2a08ea379c96f0de62fac2db8bf08de717142df8ccc84771bc49208047284a095c0b580cb0e8a1594a2492590146024463181d90de60bfc67086ef0cee08ec5c746f381221d1437786e50cfe16343b682cb05e21f94a5f8a35145225cc512841512de4efa378c16b0d92032c9208257008e50943a285652892028c04887950f0e57cc3aa87470d021a0c33f86f30de24c44ae447558d921d143ca95f30f0e188c2c6876d24b20974165868d0d5e2dec178823b0c8a11ec10894ad048e07643aa835d172e2e4c2e08b7896f7495c5bd8c9918be2f5c2e2961e96f72de42e385c117a92de693186ce92df171c2dd85c117d11d5635786ad0ce21a3436487452be6) (ReplayFast.packedGroup 6 0x2fca091c37712c2114c1a7920d19a2048a086c0bd03d225ec05583e107c60f341bb816102ba020c03f955b08f2040c170843d01fe0bec086832b1266006409a82491b6a253c1054123826a20fc799410d81fe0bec499813501c251b205ec2cb005225ec05583e107c60f341f2839f06ee05740b08453021a020c03d84010836107420c809f017a0c0c16782df177a2ecc5bb8b1917762ed45d78bb90d3a1dbc3018122860711e41818f011e123bec26b8efc86071e840608c411f2e30ac7d142d181823e62014c37702c2020c03d802883af0994781402981560f841f1837702ba043404f8103087e111c3b681e912f60f341f2839f0f1e168c0eb813505a200a424383031b6a5302181d093245e0cac12483030aee3cca014c0ab07ca0f84168837702ba168c0eb813507c6043404f8325020607a44bd83cd073e0c347668249074a00a46da8b670aee0b845948b39166a2cca2bbd093166244442bb43a599aa1c040158a4716ea2da2168c961074a0b420ebc0ab064a040c08683e1079a0f9418686c5126658fc10a8c9b19aa1c0452381d68b4702ac1928103021a0f841e683e5061a178c67389332c7e168c10a8c9b19aa2554ac081d783ae0b444b04cd5891e55a264dc48d090e00aa0f4d3ed08f207a25b3c41929812cfead68eea83d30ddc5b380ab07c60f940f48561239a12cc7f5457784ee3d920f4d3ed03d21b043628db5010604d20f4c11101560f8c1f281e9083a1e3c2b0933b0a7d07a6055837703d20c940ae41e981560f941f1811116da4fb4b5d897b07c20f341bb830d167e116c196810d29024d5c64d81e90836106421e807b0aed327e88882e08aef116c01580bd0aee04d4849883f1eca486479141e988b60c34b1f935303d200aa64dc8212c7e10f41214b6d891a14fa59fd34912a92cf6aef84528493092482e497b81560f941f0862082230ddc088815c92b3129c9d1483fa1721e860608f9c849309248764303860642e2305c2c101750ebe1ab94a2860709d45984249832a3bea091c165228102ae1bb80ab02460d3c225415f80e2057a092c3b312f5048e18185b300ae0c0c05581230b66020c124412386ee51a430581230f42049418189590b660ddc1d7926b0ce220fc2d6845719350ebe1d78018966f18ac16e9626860702ac1c68302926b017c05e48f98c5652ea1c6c79508a10c0e18187a101560a3a18cc07102c10c0e09187a1024a182c64f893501560c0c18c857b071a2cf447c84510c421db459b8b4f16722db412685ff22a12cde59a86031e563cd259acb3b166a18ac53e85fd2c4619724bbc38b229923e61818c9f0c16048c3d08125015624d418c838d167a0b3c18c83030c16048c3d08125015624d464f838d167a0b7459a438d8af642bc4b88b3f16722cec5968b29166e1dbc1c688f912ee2cd259fc621215e4cf4865431982461e84092860b193e02ac18c90af06ee51a459f82cf16652cc659c8b3116762cb45948b37162e1a643b7838d11ce214a18cc1230f42049430583030632333e1bb94689683176c02b4b3d967a2d041d88b288f431e8466a49b58b8e214a490d0cb1e6a0984792412386ee048c1818ccf08360ddc490460b999e106c18183770316182c490c9b502b9182e1bb8921015624d464f84510f2a182c0c58cd5999e4faca91460b83162534b5d86430c1651a49d8460b852a182c66b8cd5209e064c7764cd584de364c8308cd520a1364e13781931dde335477f4cd7a15e4cf484e90cd19ab192c14f8c0099a743bc865819720bd33469ee85ad08b620f2667c3770156112a64fc0ab06ee327620c844a857f02dc15f4c9b86ee55bc935883d0ce207aa64cc26d2cad325e20d81da96cb03fc23d40ab82122d941bb8161015611e4645d3d51df532169ea8f6896df29cc3bd876f16dd2fce081810d05e610641054b75929256044a584ef26ae255a5b8c5e308f52da66738e388b3f22bc2cf4109821255ba105c3772c7e082cb2a82fa8c174b4477e447188e22da47f2819b0c152da62388ece96cf040c0ae4b65a48e55ba5a5c2051bfe0dbc349952a96433bec82e8193219129ce5b68b710eea2dd24acc95914e62c842dd8b2294e7171c5b34959964a2dac2de8b6892ab12e4380868a926b1b0c20e963e9267106436282192c7d20fe03d81608de715ec41f86f28f4304248ee447188e21e8476481971da91e860c78ee288e306647f240ab86ee51a44b88471026a02ac1bb946900320bdcafd8c4088e324840da80ab2ade0424246853f06ee51a400c848f24d619c44b885b3061a11c417a91e527e64752238c10912b20ebe4aa85c5126902ae05583770b660ebc0418246875f55bc1bb926b0ce225c4a3485b3026a16b422b84712c4220f2055c37724d619b4ab78109020604340da897128d20c0c490830d015620840eb813486575a2c0c1431996ca2d2c1d88b3283af085419540ab869e007424384890a7e061c18c82f505ee479447d86190c82491c9ac81d70f4228344e1894f075e02aa3d0c4570b661e847d79335126602bc49e4319826a08642448619063120fe2e285c113511bce4d58a750b86298218cd247063104d63798bf319a204d4667432b843620f2181c41706ee0c3441f832b072e19dc5398417072e20fc19592530cee0ddc2259527061a0ddc181856503bd29ce9a99318907f))) (q (ReplayFast.packedGroup 6 0x94c1b0840d01b5335e23a905499ab00ec0ca850529a1334611490948e1356a43844cb1811659ca5a9ccb105d60b9c5a94cb196460bb458d4a87962e01dc5434cab860a101c8fb8c0c9927105c3ca83d3089d1e163c294968dbb0dfc36e4c5d86fe1e5c8d84c41883a4cea615c4252b81303634d83b906352fce3538fc897e30fc49464bed8d523e1a5f1c17907292ef6354837906592ece17b957896f722844194b7387be5182541c611092125ee0618e8292ab06ccaa24689802a0612107c85f2a7d04fe0a28317158d01964aa8d0d00ca361c0648d5080cb019467886750d12039c269834d00ca0cfc0b08955041e361c6ce84c5028a04fc6868675067e15942b086df15d625ec14580a51b8e2ba434186750ef61e045768adb07d61d0a4bdcae90d0619d46498e52827f0d3419f820f12aa0d2c1a48d0d1b72361c1a68065067e058433a868901ce134c6ce84c5028a0c34563830f15a20a2c55a83a91b1e04fc80e856892ab25540328cf092ab36744bd8b731aa22a0c6ad814512aa55845ba8d62950725ec6a8897b16e6356c5418d87092e00ec8938569027e54fc6e9951296e701945b9809700ca25ec5418d870092125c01d915d0ac235448938d9d2766215c43087c1013a374c70a90790bca358c6d58d771b2d2a0e107834b06920cfc1a68db892f72a0c008897b12aa019433a8349067e1a241a6830d016e058408d84cd2042296a5b4c059190525ee541818b002e004c008806512aa48bc05b829b16d211d44bd856116ea36746d18497007612fca6885051ac525ee0c5849700760d241a6830f03b650140d1817b1ba6124404e85e50f7e1edc3dd881b10c6216ca9f897b097e37649bd8dfa92f725ec6814b6980ca361c23d8b7b16d12a0e0328675067e1a241a6830d0626058408e81170a76133243cc53909991cae04785eb094221e2107cd870e5603240328bb319da0cfc1a5834d06922a0c68282472bb61a1c33a85f90b261a2437081611a02134c09a84c5041e55dc65684f319692ece032834b1b0e1cac19f8a83048e576c34386750bf2164c0649163092a1a241a6846110be20140b084d31766357c71b84c5177705145734bb38cea0cfc3708bb31bb235540a284c52aed2ece1a68689026a083c1148bed17be05c45f184ef1bf52a0e0328cf11b0e1cac1a680650d0e19d42fc859301920cfc344816109a62ef46ad8a83050e2eec5738ae90bfe2ad2541cd9d17662a0a5dec34d0d1211d427480c90bf21a0c33a8349067e53942b08d9d0ace1b7c3b38741089e2ecc5868ca31b8d2eee6ce8bb3828a3542541c5f90d0619d46ad874715ce2ba42fe8aec92ab01945b9472b9b0e02b468643118bce12a443c426f84de01f60f185830bd2125490b8af5241e217c1d68bf080cb0c4410e834900ca188c1a58d8701fe0b2423c867d08ee0cfc1a6807d01022a0c5d98bbb12aa1cac6fa8dcd1773125c7504955855225542cc8bb91a3a09a46ea4bbb81c234a25dcc5991a3a37545dac4972d392ece6848d451a8235345bbc49704d24842541c34d0d120194311847908ee13a41888083010201f41a4834b1b0e03fc16486870cea164404894eb2ab60324976825d09a62a0c5bb82a91a6a351c7d784c514752dde6fa8e0d11723822541c6870cea16444ec89dd13ae245caed84f12c910c46032862308f219f434386750b22361c07f833f0dc204d46a690931c1203841548d2928e253ac725406596ee361c2b086890cea1334032868706960d2419f834d08ee11e42d6859106222ecca758db8862319d419f84790dc21a1c1a584770b5a158407f868306220c4c0e580e10aca04d4040807d19aa186c5418618976715846978d251a5234846898d2d097e16042f68a3b0032471c31f40659b0e1a1c33a85f90b2611e4aed8065092a03fc1a5833f0dc236c423b81cb0b5a344c9cb81350082217c10e8d17100a05c2032cb771b0e15842fc86870d0619d41a58349067e1a2418680652ab603242b284790b260a1c26a86df0e7e113caed85ad1ab632d46588cb3196e31743bd868f175f16ec5bc4b7796ee11dc6cb4b77869a361c1a486870cea0d2c19f84671b5635fc5bb8d0d29d6556c23c85931af236e412e85ad0dc236c409a81e3092a59825bbc49701fe34e40708d9d296635e44328859272d2dd618783130a2e54c25b9cd39017e33c25b4c34d00d647846064b358a024e4a33dc5990cf52cce2fc82929663328c6718caa965316045d54b1982f6076a4efc03b2d0125ee71f8e352c1e38b2403c57f100d25863b78a3492ab277c4f092ec92734bac413c82705dd24d625192c082db05b4a6345598ab24cea499c6410ec9168e05f8f8c8aef116c24483248ae311e42c8432b8e02291a055c84708a900a601486b301560f841f2837702c20cac1d2c47908a90cae30e84790ae21642192c61d0b250c0eb5d958a855b1bb415642e18ee22dca168c41d0ecd082e20e878d08a504463f5820b1ded00a6088802884174a4c76541d785c209dc0eb41e98836106449a40bd817a42d2091c2d1216900a61bb802900ae11e40b0410d83e2424a081ce85017e3e6205ecef7018a3a1203dd5db223500a61bb8161021a02f401481e901560f841f183cd07ca0ddc041807f00f6027c0ae847908ee040c091843d01fe0bec1958933026a09246da89391276) (q (ReplayFast.packedGroup 6 0x8c69e8d390e923e642b88a1d12c31ab42664571897e3e5a2b1c5710ac625822b8c25d091234f469c828d0e523b047c68f8f092e03140f18e5b286a3e7430c858908b615c24b0c2cb051d173e390872d148d158e11f848908b6116469e8d390ac63e642498f8d1a5a09741458f911f1e078ca1a8f9d0c32162434589610eae1e642e7863e92c33e3c7c88fa105860a7c4ea4563847e115c7ca84590ac63e6c27295f11f2d08fe11f8d3512c23e4c7d18f91085e11441d68a0527f628d46a0c771145125867d18f93047e1c447cc8d411a6a3e44217845112c228141d98947051e06a43f149619f263e8c69a8f91085e11444f9823f12e24fec4b04d419f263e8c69a8f91085e114411f87111f3226ec13a83c707860ec4760894713e628140d4948117da478c4b0c961145934d67d18f93047e1c3c7cf84890c3a34a612e828b1d823e3c7c6849701c24e5c0f1858110c2483c3e083c510a108fe7c9848708b634a469a825d19d63e7c1458ec11f1e3e3401d849701c24e5c0f185b30b02218411f8a65176e1f047b985911f3221440c593f09a6b005c4e68d2d1f3e0a14697c0a31d8134b6244861c9a533e8c7c98f9108a210bc51847298e521ce45234ceb84ba3e3c03e8f8c98b7097c67548418926187430d87030af6540a3fdc58103f9156e2f4826528dd10362ad9536871f1a4462d41c5881a0e3c0e287fb108134962f68c42996314046584d218eda0772640c0d5190114260d485112872005492d94e9030e14fc2108509072d34763c687649a2f02647774d1387ce113a384c709167f2cfc7764d09a152097c84a4d05837e1fb2680c1ab28fd328669e94131b31229e289849084eb098c13a90848f5f122c9f8940a828f413c3d7814720a2097c82647af9a26051c8288ca11f06030476e8d01114e341483085ed0c321ebc82e814720a24fac29e904f209a393c82c4d0599423e0c684905509461ebc82e814720a2193cab6859910d6233c6824d0999423e0c0a3905108ee3402663d20d03b532863d7905d028e4144827904d044601042c081fd22ce1ff4240922926f60a6c9899322914f413c4538e731a123b7482680410af61ebc82e814720a222fc727880520b2217c9208cc708c5229e6848edd1a2641343d7905d028e4144021955b27d649ec309904f20a6393c4538ca08c0f120430387fc9a27417c82787af20ba051c8289463245639cc14d829d26263e0a684c7af20ba051c82880c5018239cc7c193130536342482f922b209d34260a390510af6031473980c11f064bec0df847720aa415c01d849708c2215c43a87af1a1241842f680b9250a18fc3a5855720b6127c6ee4d09892e00ec2bd8461028e41440628e7308ee415442f88cf0f5e4174327859909423416aa9904e9a070a749154ca1a0ae41740a3905120c655e462186590d9610bc6504d01818639ca676c59919d70a7c6754ce38a024e7c1df85248f5f1ebc8264cd7892a1c5cb0184bf29d9229e2b390588f63557c45347af99ae11e4739905700a6051c82882210066031476e87af00f205147ef92412896491c82c9053031612fcb018493209e534442f885d03c6120c402881b243607e412c83ad0a5d1ebe02987b10f5e21644319603134241642b0905a998f3f7c262905698f704bc0ae47a78bda38520a3c14720be1e9c0568edc8f4f1e9c82a8cc719c6219463d905699c741340a3963b20bd331e02c80531f0603fc7394c7b81923f7c826814720be331c82e857f0f4e41544d0905b0aca158483190590ca61c342618c7b08f5331e3d39055209a051c82f84791ce6415c2c180ad242e014c76e88570192218c7ef815b13420514262905b0aca15848319059099e1c34573902d15d9319e9e3885e8f4f11d482e87a708ee39ca3d3d04d028e417c2c18495008208a4a0f885f100a05c4827464583b610a4322820f8c8615d42d64147a09a338c73981471dba032414580a51fbe062c82b820f0b3a124c82c81b320a6099c827459d898a051401993b31e0e217443081ef0fba1ed407c800900f1083e7ef8e7320ae056c0a284c52d462ad20a3cce31ce641346339061209e09a40f1849718d6417423a8147043a083c17d96bf053615ec6ed420f99c639cc8268ced1f06413c13481e3092e31ac82e847520aa014c82b80930066319c8308d671ac60a24829965920b2159c2b0906320b63b5c4d084ff10c61d2447a414799c639cc826904f04d2078c24b8c6b20ba11d482a805320ae319c83085eb011200cc6b08d6513ee15ec68087b110ca01e4ab18ded028e05140a1859d09b613c410787a71036036c9bd840b198d340624b81e304d21ee43ff881510b202740fc8cc7264e0eac82c92cb20a533b667180bf1ce5338e8268c6720c203fca75847908ee3e0c76e905d17724152633cc67188e415c0708edd05160294a4c920903161c0c29e857b170a4162633cc471f0641346338e7329d611dc76e905520ae125c9cb8ce310ae416443185612966416a633c5b3188e3e0c82685ed006602fc76e809101920a2c7ef80a52932092c0c5853d0922416427f849318cd311e15c94ad188d338e0708f830076125c04485ed1ac2359495884bf1ce654fc42f885708ee201440d87c310c6415498594dd00b2165c2cd84df09b61904827829b2a02413413481e30b0207fc94c963d0f36) (ReplayFast.packedGroup 6 0x251c50e410b8a76042c2675037ab9e400a811c0e70446160482795d11345405eaad825d27d6122422d801708ae0324a12847908aa405c17892c72ba2190482a9023209e40fc8955023a09240dc45c904aa02f007400b8479073e0214919810920aa414c824901700fa408a82ad1c5212601f48b7505388aa413c8a295db20a329744d185c714c1413e18b858113f1413600b80a307ce0282822c00d03f140fe8a288b9228d40b62c09144a0430bc43204d2d89120a24696501d8912097413f82690c3a433c70b872887930e2c0f183c905ce0b640fc95830ff91b3634986cc9fd7179caed92f09fcb031485f4fdf802e0074abd4fa58d56162a4a3d03f098a12fc822491f89de13d448f46d1818242fa0a4c947140a0ecc5184127824e05220a7c12906e213cc0a786d09f0f0d1496c4b55a84613e25a7cb55165f0e841dc8b4e96572cac9e08b2e9f07025428893f69e77133c25c4f3589261404a9d4f33892654ea791cd6d250a18fa3c9c49329ae330236ec7930db93c262d68d6d2ab93c0e299853d29d13b8e26e8f4c9dbb03847e04ecf869e16b495b448d823a12344b84ecd894248d23d7c3810f5d2cde2098b369d930d944224ea581e6364a18ed2c5063939ce9dd8e731d96067477b4ea19dda099477743398d62492a0a8c68f25561b4419c81509ce74eec7784e53abaa08d2725d45d10dd38fe35885311c7312c42664e378836106405d4e35a5d210da717c6932cd938b60938407106908c61b682312916300a706c41905ea114a02ac69b03de0c6ca4580549c1317fc8654b7b86362dec8e84dfb8efe0ba42194df5827a47d26f6c8f30f5610da6eec84f19c3235c3314b7382f210845b943ef87de33826ecd4370b66090a6eac3db17c5374e1bd82f7089537361b983e1089534861be930708a60e7c6904d9786d610e49528844859b18a445492690cc1015616680549b270d8c0274c418a9e31024a7c937127e07d44a74d7f81de013a6bcc6c504320d6a6b6c63f0432190a6b3c2872ab535969ee85ad08b600aa6b1c5ed0c7d132626484cb265d358604684952c5d357e029814500f11c8639086189ab701040fe4d3dad0a4baa69ac0c1216134be989820d232d327e847928b21e1233612e955b03af075c64f8f25119a3c42694c03f0ab52ede1d68b2a83af327c0eb4749976e1d22675c3ed17391ebe1068c2a86071cf4ac587af060533661118d6c97d71b2c5f544fb8d9613ea60ac3450682077a18ec0f506392ede5db8c170ede30525dbc7770ee630da3a4cc3b18321df461c472784462ec22b1c73d06051236a2f811887db1434246900e85f3119c2cc955d19b108fe11f83ed1f2108fe17c823f002e158a17cc23f1f3e005c7c982f9039633ac69742f99f260b6c00b8f9108a20be4760872701450be611f8f9f04f60be42bd8495176e5a4a393c23f05210be611f8f9f05f23e343938f93050233ac4e14727847e005c1f68f910ac7072c760828701450fb611f8f9f1f1a485c42f804105f2125469a42f9847e3e7c2c18f8c847f0be476084970076122422d80231a7a34e42b1846110c21f0411f861b0c324edc12e872907d908fe2b182f91d82125c244845b08b234f469c823f0c3a1ca43558f930d161c9c7cc8f8f04da2eda11fc2f91d82125c01d856308c221843e0825d0c2e027411f8f91018a1d24b318e5a847f0be47608289047e159c7d447498b66125c01d846110be221416d848908b6115c7cb87492b9210b43a5878f1f46196436587828e9316cc22b8f9508b63e842d4864f2c39158e2bd82f91d820b6c2448d3d1a72186c30c83e90b9e114407085811f190fb67d4809c85f315c47c78f8d03c634e469e82db05160a3422885cf1f22097424485670c323e642bd84931c9e27dc7ce822108f2396a16dcf8f05f234a47c6804107da005c0f187490ac60b6c7c88d5b1d82125c0708461241e16cc430824b0f820a2404e83b71f25356e1f68f8d1a52005c17c87490ac60b6c7c8828b0ae10b6e0f1804105d20b6c0fe8d4d8c0e27da6a3c489051a34b23a4c26704d23e4c93d8ec08ac70be42438017004634f469c8563092e124c7608f99021e159c11f87491391158e7c681e305f234a41f689f7241e087452e89c90c2e29e41dc8f930512158a6a2c5e904d6182217ccf8f1f1a3e7c90b885f100a125469480412b6605c413594711f22087403e829b03963e4c17c82871d8134d6ad98f8e9a533e342c18f9f0b0215ec1f684891a7a34e430d86190e52173c7c98fa3085e3e44070828b1d81158e7c882e70ac515c600b80a28ac70bb44d4418d831a051a1f6c3ed1ee6158c7cf845b1f1a160c51185930d625a7c50e43ed9a6a3b0469485b30ae20e7c2b18f9f08b6039c6a281b11f323e342c18283144626ec2c983ed07e61a944f98a31145a1c344c9c365132535162b18f9f08b6005c0138f8d0b06288c2c986b10d66047a69ac5710ac63e7c22d8017004e3e342c18a230b261ac43598d352b263dca69ac5631f3e3e342c18a2308b6164c35989f30d6228742b880f5098e251c0d98f989a53158c7cf8f9d0afa115451145718ac63e7c7c98ceb0ae1158e2b184891a7a34e46948d2d8e521872694cf930ac615c64dd80171f1e09b469745638ac63e4414582891d823e4c7c680e11a52160451886171445158e2b1848708b2)))) (q (q (ReplayFast.packedGroup 6 0x28fc4d4892914d64444936869906ce1af41038a51142604a41838403074e20d441692cd13fa458c46e42d3a52201f41698e0d1f623f7c2ea8a208efb116435392310efa1332169d29100fa1dfc22d84591c1a27944c09111080a294435f812d195629746cd86a513523f249368367040a0b4c4948a13060e0e9c7169272995701f43bf897f135204841b3820513fa07d4655523188b214ec918526987b64fea931c07d085a498c38f818b002e009c9348bf30242047a934c18b002e009ca7740cb8852032a931c07d085a498c38f4fdf9fbe2dfa931d28d0316498c267807d0efe49a40c592631ff14a369468121252301f4216871ea51f1ad426a528d831601f4216928d24c61c7a946c07d0efe133c941ca3f01ea27f26a0cd41146149a62918a3ea4c7121c22c853f0d4e134a8e2c487004e061c8e28184a4b71ab422c84cca4af13bc48e9581143d1d0635786f507b21d02926c45b25f9444622c84572221492e38f807ca47b116c0f781f11402299491dc6b30b2548d6455864911b148c635384cca443116c352859285b702bc16d477d80fa121c00b8459004e256c29f877d12ae2fcc09086a7243f045c269521994ea29ec3b78a78a4270f9490f438f80ee13cc1c751f7891210649f951f58bfa270a0d1c1a103460694227923b082e350a8f2c0170141478e4e691d593961dec4e451d382ca051a8e2c5572501465e244845b08ae3b3c3209197089d46f632989c90c0729743018a78a0a31bcc828505f88b6115c1a1837b0b5a417a8cbc3430b5945be3ba8a60a2db1ab426a433393fa27fc3ba8a02846b290451f8775148908be11a8333045d26de4db81ef03e227e28b1c5db0e3d457651f88798d5a21e28a8c6c10912116c01186f5267e5a5a8a4c5d90c81451e21482c4a2830e0c901513793aa0bb44f2512f93521dd407489aaa24f44ac89389aca25726a41bd8a28a24f1dec4d5512588b6115c51292c71335448e22d845714b24b1c4d151118aa6139281bca6d0b822962767c48908b6115c76745bfa06e16fc53a507f8b6a16e44d450678d861bbc5234c0d86be3032831ca6d0eea29c2830d03f20bf29d453585bf8b7e26a282ec9e513ce1dec4f5505b89121874179871ea0b3549c1a8815ca0af1224243837f22da113a38fc71f14f229d43be8a28a0a7256c4a9877b12ad413e4e789c90eea272a3d9c7b30ef21e04540501d8eea27ba78dc5db14fd383670687790efe2a12706ca7b0ee629e23d9ca350eea28b238fc71f14621dec516471f8f021dfc53f46d19f6202da125c49b2a1a14aa03ec07d220a1b443d98e0d0596019412584890e3e186c2bd87b3007616cc2e88c4d01c2217c9aa881b003a42648569107245e407478d49c5a77e2712706ce0d217d092e03e91050e3e092a03ec7b3015a01f478090bf0da238360628e8e8da31b448744b8d8716524a4a5c37b1c191b463d9871f0912116422b86d10ac22e3427289bf013209d44a590bf0a7a03fc30e81ca8da31ecc24b90f30ad212fc66a906329e608fc368871f08f2092c0e5502d8a0e4e4a38fc07d1e02125c38f902d217e03147478479220242648b390aca05b0a240569104a02f121cac0855e9b9f0fcc24485d125c1321696186188e3f007480b8c850f661c7c22d902d08ae4764178903f01c202dc05682cb00ca00ec24b829b219e097424480231b9242b488391052cae418c84c81cf1bb6373c2b44c85a05a1ecc80b825d00fa0074917904f08f2321424b823f215a426488382a92d39413e00e922f0f66405c07090478b662dfa81fc5b308b640fc4d285c30b8e29648118a6ca05b405c38f848908b6115c8239053209e40b432092c70b5a0d0c1a79698a05b116c00b801d08ae0bc415985ad205a48cc82ac08516fd413e3d99017209e007482a50538f66405c00e85b320a6415691780e0a0a7405c2d987b3209f0ae407050478f66405c244859726aa19041789047209716cc07050478f66405c38f80e1207f116c2dd85bd0b6a26ac81189a2a06f16ec2de89aaa05b12243208a6d05e2171c4d250238d4a164280bc71f08a242fc22d845705da0bac4cd897f145a1ecc0628e8f08f24b1c81191008e3f1c7c03e8457217e11445148f0105ce031406089a91d1e3e8c041897f25f624a453a90e9138e578a38fd0cf00fa007438f922f05360bc44d48f0101fe097424b803b003a02dc22c8457215a3a3cb2b807720c624a40e79525171a294238fc71f04ba116c3d9849701c216cc11f90ad2132078c9cb85812c7a215c52e88630b224c2c35285bf14e91ece03e8f008e3f115c86e4571842216c2075c01701460284a12957880fb01f438f801d08ae15c412e828b051a42fc86790dd1d1e40dc84c90ad00a600d41108317011e078c06181f91f461ff4402922f24521e6c3d9885f05363ce403c848101d6117a59ec37b1679251e14880a280fb01f485f9099220a010424a8583242e217cad990ac80fb005c051825d050e4264867910500fa42b238fc01727d6556c12e9017219e359c93d81b3289642fc81f84790e3e11544a395db2059251e267894714751c7e8b791c50e3e46f482385e905da4daa81fd017219e4134a2593eb036640fa811c5bb1449405eaad847927d6405cabc90bf08b6426481b9101062e408c2c886b313fa0bb44f9504993e60eb4502503f899e) (q (ReplayFast.packedGroup 6 0x27323bec19d0ef90ba620e82e8965f0edc59747218be21c82655c0ff1a5d329e13094b6914f11644534941851225024d3c0ff1cfd0ef61de89a6989b1de46534c41892a4e3a606c03b18992fce1b88e2e9767107468e4b9586fa356212bc79504ad1b7635186dc89671e3c620440d896610325bdc41d2c3101563818054948f0d047f34521893214824f1c26b271501d60008074936f124c683491ba3e6550247ac03b11e922b604793da90e700fc783471580821c52416c49329a11eb624d90108efb1264a6d474f84da37ba368c6c12be5175e24a958e8b7f1254ace44d5891654621c7c05505a628c40a18a85059600748f084d50396444452a89ad083a12244f5864105f608142df85d50ba229fc532838f125a549c1f0904d140207d477545bf80aa0b4c518801d23c213540e589ad14f248fc53f91970b8e413477d44d580aa0b4c5188143150a0b2c03286c30912187430c8d2d05e619042e89196863f116c22b85d6841707d45344055841613540a1807d003a1d3c20e911100aa1dec52885bf0da227f418f944f1426414c8e291d313023ec42ab91e117291b4603e80550ef6050c105874f0efa24a48888a5109aa16fc368841d089e1b0c16580651a5a20b443984ef147e042c8e280cb1302414c0a381650f5a284a439c365073e4af4474882f009e039c0ad93d5209a3bd2416c489090e008c2d996c101061154828477d80aa0d9403e814304161d3c888877b14a216fc36182cb00ca135420e86d1089e34b41cf814109e61df441788e9257a16cc03e8489090e005c011801d2d8203fc82681cb010a3d3c17b845523791df60278ea501ce03bc51f96a320a51b4602a807d0286082c3a791110ef629442df84d506fa0dcc221892913fa13cc86183ad27f6284a2dfc07d0ef613540a1820b0e9e1074169845108a60e7c1ae837d06e644ac49489fd09e616fc94b92bd23c623a4abc882f1afe414a2dfc5b320bd015626a807d0286082c3a7841d05a61b4482e877d08a60d0c1bd837d224e24ac2df807700a916fe22d84570b6616fc2d68a6c8efb1b441058a7500fa050c3a784d509120074917877d10e618740e5882c90e701c420e82f7135601dc495837d2a4e344c98c87ad12ae47144c291d3142d20b600b91d50146180477e477d8596019403e820b0da2417453a84d502861d3c20e86c30912005c00e84570efa187430c8d2d05ee113ca9393fb06860dcc0428a1729ea27fc1d6864114da18a4757477d859601f410586d120ba050c3a7911114a61afc53a84d5083a0b4c00b877d23ca41340518d13289e2ecca93835d224e27fc4959269040a0c140948a17075a102c86588350ca64fe23bec01d0da248bc0e5820b00fa417453a81430e9e1354244845b08ae1df42d986530c9a3b1c7b580af0c8226142d6855706aa278a3bec01d0da248bc0e5820b14ea01f40a1874f09aa1224452870d0c9217f4530877d0c82174422a477d90e615847ad46d1841629d403e81430e9e135422d8017003a115c8ed8a6d0efa0bd4179905b135616fc8ea80a30c0220b445291e10da122960708e5908f23d92416c07100ee24ac1be81610266038477e477d8416135403e81430e9e1074169845306f60df4893892b00ee082c26a807d02861d3c20e845306e627fc34d845708b6476c53682d306f6449c103837d125616fc1ae8451073e29d477081ef23c655e44ab80ef1b2620cc40782eb0465015610584d500fa050c3a7841d08a60dcc4ff837d12560b4c1bd912706ba11441cf8a7505ae081402a823323c6202cabc882f0efa255a3d6c41d0df60e741e891c48efb03bc6c9474f95021dec53d420b89aa0dfc360814308b6115c1059057089e0d241a7841d082e47dc52381211406286c2d8868d0d4a0eb44bf86ba841713541bf814309120e7c7ef897f0baa176c09086df0c321a3433786bb083a082c68e864126aa0bcc0e5904d1dd61c164db89a3132e07dc4c846bb94f626bc5388a69140617f41b081f516f51a76102820713c1135692582d309aa27cc34d807d14523f7c4bf85db0b6617544cd8a23144a0d840fa82070bfa15aca428651277116160e1814689ab0484925411588b2045429d928e8957266403b891a8657147c26a423182ca02bc75f818d1ee1050e03e874b028608c490c431f86e6105c1e6844e85d312242438353082e0caa118c7750ee229fa0a1c07d05d20de41188121063e28043508142863f01f41bc82310d320ba40a1d23f270a16cc4bf85d5028508c65218771147d050e3a584890c7e01f40a18a6514f228044d68a6f06c207d431388d9226a22b4262882f063d050e3a584890c7e1aec3b886e713fa29744d48a6b060a0d840fa856b040e050cac08a5109561eb441688a506361c3c2c2414393fa0d8418284bb0d76005c013811d125203cc6018231202a402c416874f028620d2174c2d31a8201f2169d29105a6176c7ef42d385a601f45328a7906f2290c34e8fdf12fe16cc2ea89ad024229bc1b382e9040e28042b581f5045a521491a880886f3005c22c802717e61a9c8d8923106f2487a169c2d324c64a443be8cab00fa1dfc22d84571c1a28fc52e911123b61a645288a6b12fe1afc255907f0ad626a409089fd060a07d4606882d10661eb445087050b0932ae03e877f085a116c22c84571b361a949438fc91c1a) (ReplayFast.packedGroup 6 0x16cc02a876d08b6116422b87990592476c10385e30de649b49d586b10c46199c5298a41025224aa379c4ab0de5032e1658109021a01541e3830105fe11e42b3845708b2159427287f90b661a9c164820701951a9e2ea87e885930d9c02a876d08b6115c3cc91db14da1a3c06b8b7911e6188c3d593ab09c2283a065c10d021201542b384590b2e032c26686b10d4e178a065c597021a042402a847902b60324a91902f078e0d9c165830105fe159c22b84590aca13943fc845b01961bec164868d0d1e1a2c411c6c114811bee02a87e90f32290437d80d71046281a065c597021a042402a847902b60324a91902f078e0d9c165830105fe159c22b84590aca13943fc869905921fa4065879914a61bec06b8a09104723cc3d584e08593116c22c82c90f321b0436a868a8593165c07385b30eda0b2c22d801708b2009c361878b0ed61a2c2f186230b121acc3338297023e0f6c41140cb821a007423c810900aa555c0ad9523205e0bfc3f487990eae032c05b82c881971bec33b869901ce01543b682cb019630ac8068377104613bc86183b9074e27c2411ca17221a27fa3f4d52309121b643c581610c7e1fa23fcc5b300aa1224243845b08b229443fc86c10daa1b643c585d5099a18fc5358a3f040e01943458701083e04a449481610fd30d5409982c8825301dc27881290fd11fe6514836700aa1db422d84570f3229d48ed868f10a629ac47788f3040e203c3d5823300ee24a40ad80e70ff2187c50947f9a7f60e7c1ea899313f91bce1b3860f109a13843798a170f1b08cc94d80d689c30d9c27046f386ce0cdc1038dfb074e283a369ca2d144a0dbc06b82072559183e475880d01ae08cc1038a6c895701dc48e892b06ce035c47987ab0956138620183a71bf50f1e084810d09c20f1c4cd8055135216cc3b682cb0aca183c4d587990d1e0dac3678b7911e6188c3d593ab1332187e20183a70865183e2d980550eda1e2c2ea89af134a1b9c20493be878f01543c789af0dce111c4d485b30eda005c00e8b37132a0bcc4c880a30c02432c20583b1078e02dc4cc8be3126d13860848055021a122430e86192d8e17e44d485b30596183c270899a8c1f01543b682cb08921e5c3c782f328d226ac4d78995132e1a3c1b28b8289c326a42d980550eda10b427083b9074e265c4cc85c592e24fec3cc44e19bba10da1c7c9970772266a086c10900aa04345bf89a90912116c22b84e10c32183c81f85ad1e1208641c744e180aa2dfc22d845709c20e944d1905120fe1e5c4d295c305fd138600b801d09c104362e2810d16fe183e00b9425191517160848017003a0434270cb7f010a03fc038845500aa115c2b385652b02138445295db039629247a28ee31eb9138607f8455002e0324050818b09c2133caed95fd1475138622b919f1fb646e48d78b692381102e0e58efc821b042402a810d08161384215906089c329742de8a588857116c811440b82120154244845b08ae16b42d482190c860e3e3c782fe860f255c2e38952821b122422d84570b72170c3798a6b0b5a16a410c86430f1a0bfa084c9ad021a299418381092126170c53c4109860e0434532810914fe26b40fa805714010c1e0868489002e0c1c4e680a30c3e1c22183c10d14ca042453f86c1135a1224243845b08b20c1c0fa8a01061a1aa44b881210d160f543c58700860f16cc0868a65021229fc4d682cb0baa29bc103838f140225c4090844707aa1db4518830714310e3e1658361064a2024405880d1156221c426869f0596116c22c85d514f229bc45491d111b227ac324862705e601f45428a310daa49b442a8a18864b16cc11682070baa29ba183c40320f9071e2099636821b042453f845b0d4a164478d8109935a0b2c1b78109021a1db40e389eb040a29e417f85c7088e1124a348a01277a23bc40788d7046601c45bf85d114de18a433041c7821a26b41b786c90596116c22b8a790b8e071c1798a310f32476c2138a6f040e0c94477880f060e08ca192c9ad14f2171c3b6836f08b21b3c34686931486159c2664307935a081c2e3810d0eda04241b782cb00e201dc49685650cce056c31180e70ed64eac2c68a192d8e10ac6678a00838f26b453c85c7021a1db408482cb0912116c4e6861d247a0c9422a868d10a623bc4078dff0ba2081c537410d821226b41b786c90596116c22b807d05a6050c5188a85021a0bcc8ed8a7920b6273453785c7040e48f46ff881111e6122422d858d064a138434686b114aa1b4c2778a42821b27ac0a18a85071e50b450c840b060e0b4c518841d0eca19bc3b489ad040a04241b786b90596116c53c8fb10aa616444c48a55015e04b441186290ba229ba084c9ad06de1ae408689eb040a0424169838f028628c4542841d0ed250b42a08a19060e102c7d8855313122954057812d067a1fe40e34109935a04344f5820514ca17141b782cb0eda2384477880f1bfe08cc0fa8077140224b417f860f090e009c2238029021204c429f818523ca25344ad410d935a29942e286c90596116c22b810d0eda238447788d716e2080c1038a6f0b62476c3118a790f32197417985ff13992dc653289ad0d921714086876d11c223bc407836f0596116c22b8dff046607c403889cd05e61e648ed8b70821b29944d6845b08ae0b4c0a18a31150a0bcc8ed85e3021a))) (q (ReplayFast.packedGroup 6 0x1a2c346845706a21d7c276875d0846009c24384290312032c379878b0ae21db400e922f0d4e0b6c4b9898112fa261431485bb0b891a9e22b896913b22e5c37d90b0847f1a9c02a878f047d15c622d84570ae108fe3a986f30d4e015400e922f01960b6c2b28567047e115c85890b721662cd485a47e984221e362ec85ac8ea71bcc065845721621bcc35380550196159422c8457216e42cc26e84e513b11bee26e90b68de744dc16c82dd14511a9e4f586a7028629e416e86d38196115c8588565222242cc85b84dd14a91a9e3c7837b0196114a34cc3b91325053e079814e8d2f0834a9c46038182395a2e9c487004e55340c4448d8d361a3c4ff42d38b6e4922128d04d260d08e631694ba82a353641614149a9b248ba0a1c2d300aa28c2094c05502862a12065c0cb0912116c22b81290b664b1c0a48251208e01c4041823914de40dc53689250ef6054211cc5b30596122422d85bb0b6a29fc4958a6100aa11542c8876d0c3a1a3435886b305ee29044ff82391459094624480cb025216cc21586190292115c22d92c7002e007412880a306da123417a922f0c82072c7b58f2528da3b1c15489dc891b032c09485b308560524244861904a20db400b80a307060bf4106824701fe102a128c5b308ae116c96385d304a20b2c17b848c8ba7020c5bf448d802e009c2468bbd0ba60f1c53245d38b6a15f42c08925147a27ec0799012878f01543b689231476288c4fc831f8d3208e61b482388293115c22d80cb025216cc9638489002e29ac0a48a750856186452e857d0b022dfc07f91290396166478892f32042028a0a4ca7900aa1db422b845b019604a42d992c714d612242db8a5d16fe01c404184550b2224a430e86b10d660dc417b8a3f13fa05245144239877203cc71a415188aa16441b8861d0d621acc17b8a3d13f628940a4c4f507720542094c0cb02520f1c1b682f105ee052411c84890c320b2c18f80550eda15942f085d90f32042432093ab0ba617f451189dd14c229641b5862916f1174e02a876d1452279453a8a13080a0dac1d39482878f032c24481290c3200741e385d305ea48bc20545d3878e032c0a48489025218642f0871f00fa007422b85670aca102c05b81bf1dfa436487290f722e243ba1e3c0cb029208e424481290596005c05182f705e20f1c18fca7914ca28c44f582d30eda0c7c1668a6e863f0b4c3b6845b08ae0c7c2d88a7f0c461a442e2c36b16f10f1e8a480cb002e028c14382f705e21224094861921960f1c02a876d029208e4165845b08ae16c42e28a29144a0b3451145c588ae116c0658149047216c400b80a3050e0bdc17884890252186486583c700aa1db405082cb074e17843cc9269142628341668a0e878f01544ea83b9074e27442e289d282931224094861921fa04a40a495db14b90526244845708b6032c96383c705e2190400e922f05ee04a40a4876d0ba6299452c8a2313ba18a47ee80af12f2180c0708f668c07005c050828717c646541d38a0c8ba7115c22d80cb258e0b2c2fe8a6f059a27aa1e3c1290912186487e836d86da27348fa89c886db180c30085ff14c9052622b845b258e122430c82d300aa29e45188a6514de0bdc17a89cd13d619042ff8629238504a6065848908b6115c094876d05a601540a18a31150a0bdc17a841d0c3a0524963858b0c8219bc3b241498912174c2c68932825301f4065848908b6005c00e802708ae4954094833105ee0bc42c884550f3248bc35886b3284a25049fd847b1892020c2b3811d037a387c0a48b2f127d0cc6244861d08a904a62ef80ca821b0dac422410988b61a3434b868f0b262982065c10900aa032c1e3810d0b661db4165845b002e007422b8129010a1e5c3c78565066201dc494892b125e0dbc3478b790dce2cdc3118627122e4764492433188ae1164272836d0dce0cc45288a750d4e24a21b6c45708b213944978a810d4e295a198c0550eda0b2c22d8457166e0cc49df96270da6188c48388eb01ae279c8ec8a6c866301543b682cb06620cdc1b6823313ce204417988db1396180433146d380aa1db422d84570ea24efc31186d3285616c44f3820306d91b4e536892514961a9e2798e828253042402a80cb0f2e042408683c7019611e4094436d86de1e320fdc0550eda0db2094c0550f1e560422485b32632056caab8161069a0d64164801d016e01542d9876d0596122422d8457019204a417986430b6207ec1b6c66106da27bc2a2c62914e10db602a876d0dce2cdc31389e083f7235446988eb25ba035c4f38a7d150104a602a82cb08b207ec094840a859301543b68a5114ea29ec4c0868f10a61b9c20a85450ea6239a094c5b300aa1db430085fd12ce273c4e184150dce17444e240cb878e042402a810d0b661db4165845b08b2115c18082ff08f2159c2b284e50ff2032c09495230d4e1e6451691db06de1a3c06b8b790bc623bc31188d70ed6198c33785f90b2504a62d9805508b6115c48e807702521e648ed86d2825324741b685b30eda1e2c2ed85d5146a289431386f281970b2c084810d00aa0f1c18082ff08f2159c22b84590aca13943fc85b30eda122406582c90daa1e2c2ed85d5099a1864094892514b201dc2fe8e8a82530d9c10386f30c4e24bc52b812914891bce103866111aa22bc40688d9046601dc49142c986ce) (q (ReplayFast.packedGroup 6 0x2bc02a89630cb71d6c0ef4307860e24da0f6c1ed0662032c6c3857b03160f9c0a1814f08aa351c777825d05b7125c01d889483db032c0f682db087d174e0ae8757287e047a16dc0cb215e01ec084848908b6115c2e990610b5a16a41aa834f043235b43ad80b9260e077c16d838f0b8e29e44fe83b914510e3e1c789ac85b7279c16d89848ba7032c85c443f8212005c00e905483db11440a1407b821201ec0f686a5002e007404285db17a507b603d85db16fd01ee03d839f0212032c244861903da10fc14c85c586da1c1488d443f8196005c244861900f60e7c4a34325864a07d44fe85fd140110ae53289f90772288a192c9ad0bfa26a20f6c10900f60e7c065859f1316174a03dc1090196122403d861d24420db4382911b0b3e1e5c02a83251fbd01ee08480cb091210ac30c81ed135a29e45008a65064a0bac0fa807a83db122421586190d820424065845b08b2115c02a878b0f2e167c6c390af0b8a07b4345868d0daa2dfc03885dd0b521aec21f89a3134a41fc2fe918a887f196c51289f30fa210fa32dc6e700aa1db41b384091bf6212442592dd111252ac38c86270bfa29622eec489002e008c00e802708ae35b46b2863e83db032c2448487002e07b4380442b8bb610aa2e2c0550eda26a44fe8a7b14520d8434d86e7081210cc426884b1062222418d871903ea17e49108a5c8b3f167c4d482e71451167e17582ed133510fe21f869b06c2015452c82070f161e5c11986bb14462034204884d1bf510fe0fa85fd22350c9608489ad14f2280453282eb06c21a7c0fa8f4306490f1e963843e85a727241e189fc82a300740a8425188320942163c45b247508fe22d8459061a3d8a11cc01703db0f6c0e3c0a10525053e36086c30f31042611c8055038e0834065801d08ae08fc0a7847b0bc21e643618427021240bc3d782be8213122411c805508ae053c23d85df0c32178411f84590aca13940e3820d058e0874065824106ea042453a8a51125227f452e82d309e607dc0f68c0921c90426244823908ae053c23d85df0c32178411f80cb0212298451685fd05da42ea084c1c7041a032c0a7824106ba08e402a845708f6178424485df0c32042411f8799084e16cc2b385650eda1b3c47788d7078e48e43b5862316f2196c2fe82ed14450f1e474888911de235c0e3820d0196053c1208375067e08e402a845708f6178424485df0c32042411f87990d8616cc3b6845b08b21adc936868b0dca0f1c2fe86630e320bb482443c794460bb41e3414f847e115c22c823900aa159427281c7041a0b1c2b3876d0196005c013807108f2020c121834106ba0e0c1ba8799091a167c1d28c5903ce17e43b5811d0c4617142ee814f18aa196a2eed5fd1481053e2dd8a4b13f628f40a789248b8b29d4528892913fa053c51f459f838e0834065847904860e0c041823f058e08e402a8565091218642cf8423884610fc53a459f88ae116427290fd2bb6297451184ed05da45e2276ca61124613cc524443f884629ac2db8a5c85a729ac5148a7514ba0b4c4fe4423a06e16d42dd8a60847f08e402a81c7041a0b1c065848908321e3c31f82c08473071c53c842305da28c411c878f047d08e60e3848904720834163863e8847122411c81c7041a0b1c31f86d3047d0b1e22d84570f1908fe4a581428473071c22d845723b229bc53c82390c4e2a1411f865105da01f43c78a30847f007406581c708b6115c8ec8a6f14f208e43138a85084e0b1c05b86d31f6108e60e3845b08ae47645378a79019608e42118a7f0b7613b411c8a79038e083406582ed14620dec2ef8242847329e40e3820d019608e41769539146108e653284890c32032c8c785832239071e244823f0c8615c4094876d087e108c2e28489087e108c30c823f0c8615c406585d30de6071c53d8a7113de1d4c53441c7847e12243218571087e108c2e986f30c3204a43b680cb0dce17740e38a6b14ba082431682390ad6463c483857d0b3d071e0658489047e190c2b8843f084618642e986f30bba1b9c094876d0c56463c2fe81c70b66411c927805701060f1a2eec9e513c2277431386a68ba71e5c094443f847e04a424486430ae2032c3cc843f0c32174c2ee8a7b14e227bc53482dd0ea718a435345dd8eda17744f289e113ba189c2fe91028bbb1b9c2ee8a6b14b20b7431586a78bfa463a2eec2090c5a08e448388af0bba29d4a5c8a5c8bbb08e448388af115229842dd8b368ba704a43b685c594f227ac5378a6505ba16d4166443f891208fc3218571019610fc53c89eb14de171453f443f847e1db424486430ae2007491780cb0bba0d241a7840105d2105c21f841b0d661a9c2e98a7b14e2171454045d38ae2174c535897d05ba18ac37dc0af1f89174e373837b0c5a08e4483890911d620942e98a751bb227f22e9c37b0ba60b742e291d7215e41dc1c58a168d4f27944f789e713c2274431394ab0b762404a1b45dd8eda0dec24486430ae217744f289ef13ce278431386e70b76112c1cf904d217a0b944d98dcd13a22ccc10045dd8912190c2b885dd14d629d453d868f0dce18b411c890511120dec225839f209a1c642fc90bd059e0a4c4e445dd8ae20b742ee86292179177616e8a710c5642f22e2c2dd0c5216ec276c5df2319108e2ee842a847f08fc20e81430d860d2422d84590eb2) (ReplayFast.packedGroup 6 0xcac38e41fb8212021c2cf80cb038e16cc198807b091a07b407a904d00aa1db409281dd286e23a4417845b002e116400e89a905aa08840fa89e514ba0944042892919fa33fc7528a3f0d62164c34585f90dca080207ac12501ea07ec4d482df051e27220fdc2e505d60a3c4c84125932e0bac4fe40f580aa1db44c981dd024a0f3c1e887050aee174c35880f525060b944de4125891204941f3861d03ae264417589c8824b04942e941ed93560bac53a4125804e121c0c380550eda50dc4c988e901ce2224088851f0e3604943c786e7143505669fd8dd5016e0afc6b682c2810f07b40e385b300f604240658087135a26a44cb89ab091a1dec1b286cf11de23c446b87a902b207ec1cf83c5075a24dc4cc8417260e244c22d86630bf2164c2c686b107322674a4f896283f704244d689a90af6032c6c385b308b242bc8268d8b1dde07ec37286eb2586266485d83cf0c0226420fdc77b13260d9436788e911121c6c10086011c4505660e385b3021201ec04389ab135226b43bd899706ca123436788f30f560e3c21b899a810f07b40e385b300f6021c53a8a7f13fe015424683610ba21db40ac8a2d077207ec03880771256056c0738e3483f701543b6860f109a10da0acc07b010e071c0f685d114da29d4065848902b22a0431f86272179056603d808714fe1e3c02a408783da071c2d9807b01960dbc0ac807d0492123442988ef11e6203c3d5808700ee08cc19b820705921e3c10181ed038e032c24481fa810f071c2d980cb00f607b40ac8249091a214c47987ab11de203c1b7808704660cdc10382390593174451289fb14d60ee46fd4239838e16cc1b780cb00f607b40ac8249091a214c477880f010e08cc101807d09121e3c0fdc5d10c7e054434e4087810e071c2d980cb00f607b40ac8249091a214c47788d700fa0dbc244807104721e3c2e892450c7e560498c955702660b24a5081fa8473123403e85b30f3201f42b2815b2a46039c11c89fd0d3228a211cc66316f217e4311858d0ed5021e0e385b3019601ec0f681590492123442988ef11ae203c03e836f010e042422d8459123224a40f785d1122a24941038233060e1e3c255891d24da0ee42c48239215d0c1e4928929125e189c3304249819601ec0e381ed02b20dbc2d98a7914024ef434a85d111de29bc40788d7040e08cc0388077125a01f42b2866316f2548c2fc86230c4e16343b58a8482b316cc3b6871f00aa04a4500841d22221a542e88a5514de081c8ff892d00ee13cc94e408783da071c2d9807b0212032c0ac89ad140229fc2e88a6f040e37fc4058811105e23cc0439437073e1db4228871e82b307b40e3807b02120c1c02a876d02b2071c2d9807b021209244d489ab286e0a5667088ee849301543b6807b091a05640f681c70b660924a1b88ef101e235c6ff82070b6617443318a6a84930d8402a876d0b6629d42e88a6d040e08b44058811105e236c18d865d073e0eb43138a1727f62a020acc10900f6071c0f68249060e0a543b680cb02b10c1e2d9899713fa28044ff80d711de174440789fb040e37fa0acc0710b6605644d58a7f00ee0d84246892b0ba229b40ad820701ce54820acc0710b660774a1b839f11de23a4407882f25ce039c183838f02b2244c0a290b2860f01c42d980771bfe081c0ad85d112490a560e385b300f604240658055028604a44d68a0114fe107403b8d21125909262fc81ed01960e9474941ed8212032c244861904920a440f680cb0212092403d81c70bc6165c244861908b6007422b83e702861e648ed922f1b9e06cc0d681a7052a0c1c83690751f0a597490b430788ae02341839175204e460c8a68fbd0082485c06a81e300b24e32183d50b1fe10a5683291172a16401a0f6c0cb0212092400b80a103d9092624486190b8907b624492e0838f01ec08480cb0912005c0f6861920a2424c38281c703da0424065807b20a2092484984890c32462c2c189a314c2299452e80d711e61eac38282950856288c85784e107b6283214ac0cb00f604240f690512126122430c82950e09092608481ed00f64144849870509121864065859f04920a561f382908493042400b833100aa167c0f6807b20a2424c38284890c32032c24380270142253c14a83cf030e159c12441ed80f60424244845b08ae07b42cf833100aa0c1c83085ad0b521e3c6b64331821226b41758a78860f07b403d83070212167c00b801d16fe02141be80cb08b20cc4225954d0832107480b91cd0cb626a41648a788cb70bac16e899486630f9c19845d3926e0bac4a94307802e0284084801d03da2dfc04285650ace560422b83071eba3d147a684dd133e0bac5284307803a115c3d090e321ae43d487680b7037e45c20f6c0cb217207b40658d8700f60424244845b002e1164013845720c20c1c36285ad0b52086405c8d6d0ba629e402a865b0eae1a2c358811f25063dd22e9c5d30912116c22b810900f641842d685a91ada02e436281ed060e032c6c3801708b2009c2e3869b135a265c02a87570d161ac408f899d01ea3dd22e9c48908b6115c084807b20c216b42d48d6d06860d5436281ed002e032c6c38459004e29fc02a85d3087d196e2448d6d01720d3c1aa8a7913ca02bc02a865b13011a6e244845b08ae042483085ad0b5235b405c8219069e0d542e389ad132a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56602a879507d614f412b80eb037904560e385b301960bac02a879500ca12ec243845b002e116401381b5022a07b44ff836102b2080c495837d2a4e074c649904d07d61b0c8f481890401080e03b8c03291608ba0e9c0cb00aa1e540e385b305d601940da811503da27fc0e9836102b2087425d848708b6005c22c802723fe549cb4a904d07d635ec100c957023e07ee028811083a72a040e989e706c20bac032807d03f620cc407822d045e080c103807720c624ac362837d185507ee350831b18060e7c9e2892a83a71a841b082eb040a104c315822d1012202c40f882f055e0c6c60180af073e24ac9e2898482b3116c22b834f080210648fb841b083a279c2d88985040a056405781d3045907b608a80cb05d60154032821d08b6005c00e84570d5e419c0a18351069e106490691f7083600a44f385b1130a02144958159015e01dc73241438f2a484a08ac05501960bac3ca8065038e16cc0da807d06de1dd40f681fb0d5e419c08a8b4b0286106490941fb8f2a280c20e949723d219a42a0820083db01543ca807d0eea032c1758065038e16cc0da821d0912116c22b81ed0d56178c0fd825d0c36095c10591db022a257c1e088e28417005c12e80a305f6075a0fdc5b30f2a08740fd841d16f6525c334962d0a82082c277891f137e0df41f4844e84171a4c95e8b4b2a5a239c4ec833b24c2228a0fdc07d022a273c95e8b4b11d207ec0a141ed8f2a01f43ba869300ca06d48338115257a2d2c0f688e90286273c0fdc82f08320bcc60191ff125d045627a811483db419c3ba845b08b254b447182070752418c50d86c50dea1a2a0dac79500fa116c0da81ed03f61aac2c990670c2e0ccc0f7904e83db116c4ff81f503de29844e586ab227d071e06582eb00aa1e54032807d043a1b7409281c7036a07b435581fb13fe07d453041fb836a1e5403e836f0eea07ec20e949723d219a42a0820103ea25e4a838a48840325aca8389f483f7082c19941ed88b6419c2c8833303ea45bc53441c780aa032c10e82eb00ca1b74849812588b6116483090510d8a04243559276822b24bc277958114ad042622d84570bba16a207ac45b08ae1b9437a8b37142e279c20793008197122422d845701961db407a8109022a0bd43f48640822b47dc1bd845282131db425d805516f615c408481150d2e050c0ac84bb0eda042408a86c900aa2dec3b68125209e0fa42284125859e42f208ac6c90ae201545bd801705960bdc17a80650146413c0f6814302b2370c08a8124828740744f241098ae201545bd84bb002e042417b82f50146050c0f681c70d8229b454089e7142e18b41268e1283db1bd420b83d3072d071e17b82f5059601942b88b7b022a071c4f289ef13c2189c09241c78ae22dec092815982b2151453d41598c5618b45354143a282272a092c1251aba3c4c1338f26824b357479e4115890e116c00b8459004e0e7c1f283eb00a2047c0c38111127a254c4a1895112be049449d41098d2e015408483e907a60e7c2b88b7b022a29d45368a8113ce285c4e581258c4e0824156411581d20152084c57100aa2dec1bd801d2c2e1134917841b01d229d45368a8113ce261431382dd0df503d602a80f5135e47a44b18669133e04b420e80cb0eda525c2a086ef0d86116c22c89a9242603a44cb89ab06ca21fc32c905100ca485207ac0cb225e015206bc5cf0521032e02a879500f9021e8bd8583222901ee2c0858323150156043814300f60154065845908ae15942b384e501ae03d42fc82c7024a42cc0848115025217f452a84ef14fd04a653a84ef14a1049622c86b50999045652185fd147d042622c8a61149213b427788c5147503d604381430ace159403d80550196115c22c84e5091242c485d90b3216e42d425f861909ba1acc2668a3681af035c0438143029e01541868489090e116c22c86a90f161a2c38083d512e1035e043814300f6015406584890c3a035c3cc8b4106da42ea06bc4890c3a005c0518087028615943b6807b0212032c3c580f5022a035c4a98d171391035e0928991139624ec4dd80d7077e37b208ac0f5010e050c3c584890c3a005c051845708b2159427285670eda01ec02a8109019604540948991139627244df89bb137a0d9c34785c71e5a13bc5bc917b22ee45cc25085e70bfa303401d8520825301ec043814301ea122430e85650196049622b845909ca42c485d90b3216e1804af240f5810e050c03d86d2810f01540658373010e10743c78452810f122402a808707c218741e68027090e0f8c0c3807b0196115c09487010ace42ec1b6924d047e11e4a7c8e211ae6387470d8cf91ac23862043c05506e60c3408480cb08b6115c2258351069e0ba48fb80290d661aa42d885e3087d01ee02a81090196167c03d89a905ca196c4c884191b9901ee02a81090b3e0dcc06582df05d60b544e489e507c2327202ac1090196122400e80870b3e0cc40928055073e0f141d685d301ea0bac16a82d3142601ec4f240f58212021c198812500aa0f142e983ad07860e7c2cf80cb091200744d489911332196c03dc41702b101560848087024a0cc402a876d038e16cc03d81ed286e23a4444882f091a167c065845b1326077407380f5209a07ec175865b04a2244c752899d0402432c192937f1345080602a876d091211642fc86190b12) (q (ReplayFast.packedGroup 6 0x1994634410986d6527207ac0d7034601543c387910eda29d454082ed0c4e102407a89ff0212285c376958d10a904260d180550f2203d43c38a8101ae29d431382ed0912165c31f876d08b6116418786f503da0f744dc89e702121a2c3558423059a29820f6c6f5061e27fc1af84090eda122422d845903da272c219884d1062473c53086ab0d16388471589410b2503d602a87870f222a0406b8a750c4e068c176876d08b6116418686af01ea285c37a83d90d1604261a9839681eb1024376875112161eac21c836713560fbc4e583a3086d035e0d180550f0e1e443b680d714ea2a0453682ed021216cc07a80550f22035c53686c508b611640fd89ff061a1abc34541fb80aa1e4406b8a6d0d8a068c53a82ed0f0e2a043b6845b08b20c540fd8a17061e1c942e7868b0d56298410589b903da38244e5420b81ae01543c886ab14c2068c53a82ed14da1e1c54080230912190c4f385710c560bfc4d581f5223907ee204845b08ae2154376884925ba569c3a8908313cd035e0d180550f0e1db422d8457045e29ac53d8109081216cc11a89fd286e239c47488f325ba20bc3d5823901ae0c3c1a58a130b621bb439a40d780aa27f43c386c503461db4244845b08b21c942e7868b0d5629748e789c90416284c0fd89b90c8615c406b4239834601543c38a7b08121db401186e50dea1d44509862310aa15c42cf423580aa1e1c08485b3034629ec20486c506d61db4011845b08b2115c18686af0d161b94391823511ce23cc96e87ab0ea210e431191d90de508d63678693247228fa117c1a300aa1e1c3b6822f046a08e411f824904a2280c20485d11b2e27e2128c5d10eda50dc474882f0bb208fc12481a300aa008c00b825101460c0438281dd25ce3c141da83b7253224ec29e911684a309240d1876d0d2a0dac22d845701ae4764126c62316f1035e36280550046116c22c82ff1b0e1c9406b424985da068a11fc1a300aa008c11f81c78b3e0fbc0e3423f80aa1e1c0d186c50d5e116c22c830d0d161bd40e9836b0eda319402a86c50d5e116c22c830d0d161c8c0d1836b0eda211436786932472174451d4239845e068c1b580550f0e1db453882ed081210e442688eb0d9e1a4c0658a3c846b08bc0d1836b00aa1e1c3b6810914e20bb4204823113f61abc632876d08b621143678a590d26162c51e873124b508c61b58c65286d08be02a845b0b6617042e38dcb2245068e02a8791004628a451681a30b6616ec2e391248347008c3b6805514521e1c51a822f0f2228b411a845b08b208e434586f5140a068c48388eb0e4608c43668bf324ad08e601180550f0e28d43c88a2d14521db435686ab0d5e287451189f31d92239c47788ab25ba22840d18a050472289445489d5137226ec0fb91de84731db401180550f2228b451486af13e61aac5118ec911d220bc1b285c10d5a287434682390b3e266c0fa8e5318064b9c03892b9123908e602a87870bb2042211ac30d061e27cc50283650d2a068c48388eb136a1b3c2d985bb2249068e376840f08b6115c47c875103462752117c02300aa1e1c51a8a2909121b14a7c8a250c4e08bc7218e3b0046015425f8231a4b62872117c02300aa1e1c51a8a290d8a289431386c7143e1224a7c8791145a14e450e84ef1c7508b60c98146841721541658290840308044fe4151841a0542103c3b7086d0806501845b08ae23e43a889d10c46189c8ec89fa83f7008c02a86f305da26e450941ed93fe0ed44e541d38812100c50d41c785c60bb44e441a38c46189c8ec8a2481d709ec68440298d2216dc367402383da068c20d8417003a48341a483530046005c07580a10052015422d845907ca0fa402881fa8347008c00b80eb01420154243845b08b2009c0f683d307d2061c0e38453068e0cfc0e981a300a2044449d41fb92c2009c2438187002e25244ba811f140e26f411881650132275c76f92bf05be26720f6c023071a01520e9c017004e4d3a0d1c3470e52075a0a1c34706a6112a011c0550f2a0b2c032801701d60284014805508b61164013802302b229144a486c3083a525c8e28143023e07ec2b0847082b30154065c45910f1008e3a582cb00ca01f400b80eb014200a402a848708b6116401381590eea008c1f283d307d2061c0658051034631746e88949023a04420d1c4590345032e3ba874b002e028424486c50d8253e48318957209e189c04c8d308047015406580230e89068e4b08234819700a402a85390195008e165806500520154244845b0046068c29c8823267d068e1658065002e03ac050802900aa121c01381a3148225246e891510232061c23841a3a4b601520acc02900aa045622c915c81d7015400b8459004e0fac0d182cb038e019429e825702b203ac08a944f2a4e258408e41c78f2a01520d1c05507d60e3208ac3eb0912121c22d802306a6105c20d933f1a85032e0748a40805312ec02a8487002e009c3ca802907d614f412b815901d606ec9a381a2805312ec02a8017004e032c957814302320d4401440cb802e0454065821d09760074013811f038e074c0428017004e047c4a98929250601dc73341d380aa1e541be9058838f005c25d8027023e028402a81150196121c1e983e9030e06d40e381112506116c22c8d551aae01420e3c11512a506d64fe81ef1391045602a80e90229) (ReplayFast.packedGroup 6 0x166416944038f46120caaa440183c600f406a838b29960c5c3fa8805103607e416b825287df010c93d943c87db063c06a808d03c60e2c3cf87f125290f962cb8a0a874714541834231832e08c2164c5150bea0c1a104c5ed04120db4a7c82c91e7e0e8a1f0c5ed276107ee2f694f903f50f7697c9313288e55f40ed41438286053a1ecc1e91ba50f4e1b9832682a7023c0e38152879b037c1e3d1ed06390f0e14f9442878300d40208e96877753e4905830687471cf430c42d380b20b4a15bc18f028d071615b82fb05fe10f414b412b8f3604ac0e24017802e2a0a1cdc01714c50e6600b9386842f005c10b438f802e31ea1c6c01716cd0de600b8820825f005c097436f802e20f21b6c01717390d9e00b93ee86bf005c8e34351802e403a19dc01727850cde00b8434820b005c0824333802e20da198c01725d90cae00b94be8653005c2854325802e530218ec01728010c6e00b93d28613005c9034307802e124217bc01723cd00ae00b802a832b06540a342e98bd23bb216ac4dd1df10b4e15485eb1d990b3613393648593005c5ce83ed051e521a163c0bb00ce10a40ed42bfa72e58f442b85bd22d105b6020816c855f131c29342ad8a0a00349b7427b802e4be45ce817b27d5096637f839a84a300f418b83c88493010466c423f8ffa48a412c41ed834e07b211cc23d117507ee00b85ed173a02448aa81fb07da168430c93b118a6358a11ac1cf1bf2299ca1942318bd614141c591930e5508be0d3814684371b14b33420ba3c2004405142098bda444ca7c85a103f5081e1338b58840b10743c4949684070994684415383c609ac2f481532b7908060d0814683f7005c2f6809319d64eda0fac1bf039e4e240a341ed8a0a051a0e9d449028d071e184830b0f3506d610682f10481068e358932a82db12542f481e3242e217c42b881b0faa05b43cd415981be011ca01818523da077c60a813127c20ca408b4151982a21dc0ef4129a9121cf4ad141258716051a084c017042a086c01540f5802e4ceca32876681e714049ad40d793da051a065d51b230e08ac1149118813302648dc91830c9e46fa04cc0992302191c8c240998c9619548dd407d9d764ddc81e4055868a4c6a014cfe3215e065c81340278a72133a011d1871fae03047ae401da5aa490c2eb40178046009c5148055002e00740138a75013216cc014807d00461ddc53d9067067e0d2c03282cb0486167a04cc5b308b6115c33a86ab078e0492013c01d002e16cc014807d0046015422d84570cb21ecc0329067024a1aac9638422803b005c2d980291fbd005e04c802900460154013801713e6288c00e83791ba2287448e897f0b3e035c4cd401d8046026400b89f3060a032c014807d00aa12243d98a2d0dde47a435c836502b225cc50e9111143e04b443f84ef0a824af4959876711ce10042138ecf256e20d44ea85d9040a266a00bc02701960264014807d00aa1e04176806501e647a483381590d1a1a8c52089ff14c22614182835f080e444452986bf025a03d40848a6d022a279c00b81f7139626e41788a1707420c7485783f312ad005e02a806520ce1a8c00e91e9016e421c0708016822b082431492a0802f298402a86ef0052005c21382f10eca028c4e592090bfe3c42084c45b08ae1fa207ac0cb005201f43c080550132009c07991e905da019483386a3130a29844ff801d016e008c22d8457135607d484985e323b6279c17f80af1f4d03ce176802900fa1de401180550f6629a450183791ba22914497897f01ae26ba013c0cb013200a403e802300aa122422d801708b2007401384570d5603d403290670f661b041bc8dd1250e366c345811d0c7e021437a81090ef2280c522892f135e286c079820300ee0e840f78e691cd6163414489ce8213005c013811d146a27cc50e891d144a266c079862700ee39c207ac0550d56008c22d82ed05ca44fc4dd40cb804628a402a802900fa032c53a877714f647a44c084070dde02644fe835f02b228fc8888a51025204b443f92bd0a8223cc94087670f56284c21383a10de610c2065c09913fa00a4011805506f2374451f8929019629744bf859f1352035e0fa8202819701546e8892900520de451f86a30d8202644fe802308b611646cd859f13520194101868b036a185c2c64099805201f40118055061a1abc8338099145229ec3bb968914e9026602a86af061a419c014807d00465a243d9402980aa1e4406b80290d5e045406581a301ea0dac3b680990812042421c41158b2e116c2d985910845042642492dd109a23ac0d1840901ea0dac06b80550eda1b3c33286930ea2189c08a40cb8052068c02a8023038d02660d180f506d601543c3876d14f60bb404c8c6501ea035c02a878714f616ec0d1836b0eda1b3c34980cb1489026602a80290d5e0c340d1878708b6005c22c8407080a074c4c689ef0dea0f645b989b90d1602844af89cf01320eec68d402981ea035c0d180550f0e1db40148a7b140616ec176943711e61eac42a8a1b0462101c4c68b73040e257a014c0550052008c2cf82cb09121e1c06b85970c7e054437940298346102408481a3081203d41b580d700aa1db422d81ed087221344758029286e29742d98dca83db03d434a81a306d6035c3b68627175d04260d180f506d6035c02a87870eda27f42dd81090402))) (q (ReplayFast.packedGroup 6 0x218c4d085611eb918be77e8ec11dea3b2c209c4950e390aae47086310942191c2cc85e70c5e104c2be8495242e4e5442f805900ba23046a282aa91c315f424a8d148e3b1c749d948218ff2208246cc2d322d5235e77d8eeb22ce3bb2469c2691bb5231606090b891772f940a348ab808222aa457d0b518b6428a455d39708be3d3425f8f569153160443b48a5a4ba105a451c2872d4d228614084c7033a1d8227cc4bf09f1225633686790b26339a444c0c12169221e3ca8300815f47cc91480af2b0521fe02f80b703aa48bc98b8d1f058121e69b28eec90ef0b34797820690e7051c3d0935e90ab05147f748538a2e0c1a156c26105592146abe85dc87db14041f6484da1ce0514800484b84725022344c1a90a221a24a1c4849828a5582422c0490055029e0d485110516029c0c2947f0842197241ec583040d20e628881a5079920de2208a5e906b222c6f848339d0a1e8473f482f850259d2412c70f05025782411c0910746073ca2d8df9281e02ea410d09521963ffc87b80752151204622f92171fda1314846469d84520a0418b869c847f08a4133823e901f13140a288729017078c63545d380d623dc2ee813d0ba60e62404c5eb2149201e848826921491fee5668adf07422b523f4c7e9028d1fe6019803120251fa68658fff0dca1df43d490948d731ae43b88775186d1f6e0a287d1ac1e13745aa47b386aa57123d4c0d5031e0c5c98e47a3839e37e4a2d80bb083e19723d0c197028d1e5e85981451fe11e4e395826928391bf60cd8e6687b31bf41ec478d828a3fea372c6e521c91e265a48615085119761cb86fd0cb90ac603594ad11ee0ac40e48d2a878f145c1e3477d99a243f23b1c5050bd6023c9b48e4c8dff0a2ca1280a5008e06e21ecc6ff060d07a602f83d903d202123b0c7170926160c96a875f10be120cacd475f8926535c96a475d80be024ca14944526264fac1f782c1262e4ce410982f68eb751343db95888eb303543abd4b32842237a3a9c5992bb91d46150824900b216642408ecc82334f8471c81188d3b160c34e46a78e9a1a9a39ac223100d1ca6150920488fb137423e47258a0a059e416808b00b2117c42f88571036059c3cd46f580821bd2391c03f28dd1c7e2be82da855b17ac14f82ad26891c769cc956c8e3721b43e395008de7069437947198002320a382c85d241e1f7407dc00d01f51c0625f8f328df7513442b46f58b0657b496a401d8bce0072379d1eb23da571c0ef46ef893e38921f2c3e50a8d1bb624984bf273652ca375c77d11224eba372c1451ffd1b76a0b8b9a8dab2f0c5e583a117ad10fe21f8c808da713745798cc909ea32ba0f4c1e9260d1b3618386bfa8ce11ca2e4c5c927c51aee3f0852c8d7330cc3b78c308d6f00cc03a46b584da2e32357cc3d0ec61be4183430385120c0a354cdf31e191a9e14f86a687db023c32884a50bd60a7c41c8c5080eb0c5c133850707da0e2c0c792950fea01d43f846a78bd64bacaaf86328d432f5c4c78bfa8d3f30c43bb8c128d3717bc2d8465d8cb6494c04a8306859f198c16790be841357fc32e41fb83f60822211c4990845144e32795ca89c71264adc40d7812e035a181ccf706050f2612f869a86d302344db42e3892e0b8a0d1c6c70345049e1b48126875f0d2c1d7430b8a26138a17cc261079108ee31182f881b70c2c06d4021804208ea333c5bb0ccd1a760209510860706c4181469b8c9e33b234cc0311abd0c4604583108d2f126c66a43af86aa0eba349c6c916dd1a46338867f0e850b262f6809105911996212890c8cbb4fecacc925288532d3c5a18b47074e2d12172c42901e90b8e01d930885b3037c6f58186859f0b6417282e3059e311216cc65d18020b64609465d85da0b745ff46439422170450a45c7a27631bc1d08c88884b10a42128642887326c459c8bb716590ef621c83bd0b8e2d821decb6b0b862d8a1d4c65d181e0ef463083a918f1198e6518b31194a31343bd8ca88cbb10b466e8c0e87fb1e543c78f2329fd0fee1fe83fb06e649d232dc6ff072d18b69fd9599072d01d640287db00e918aea8d90b88c1f011c0d0809e8c1b06742b843ab87560eb4aeb423f8082078c3fd838b047d177666380b6855f124c15745d7808a11622e9d62108e50abe6608891055d173e26387928a7f09fc29f45c5881a11ca2dbc19d1d61167e13f89648b1b0a742a2c38b0a8915ce0c985728aef14042b8457384da591a2b8c4c7007e20b22a2c261032e5564b25884284a3063c128453f833e2592285c19f10a248749cf44ed98b210d43b38f2289cb141441640af815e524a1bcc37904851386b47960e899b1884a4394728807023c201425184be0942260c51106d903f62638317208a03f2201c03d03c60e2c13383ed01aa100a25ed6032732583a129c5732c42178a0b3c16704a512ae19786b50e6e14fa1ddc28d2b150b2616483ba8923127c306448d893e5b0a244cc5912de1474243c6730b2111c63b087570ad1116e37787870e85116604a80df0055115e020844d897e20b221fd3e5271110f675690ae88732c8c58f85c1164910d61a79285256d10ce9ec83068863132ca05442ba54e50140e68396884712fc2be845c874717c41d1441b898212f444b44198212359220bc0d5031e03f2207c50f060d10263ea886318c5101e40e872a880b) (q (ReplayFast.packedGroup 6 0x7203ac0b100ea03ec7c88f951f2e11e472d92411ee615847cd960f10da1ed434c82211f190be601f84c501aa497c23140fb88f215843a8924102b61d5c20b80fb006a255492084c50186051485890b7215e421c17c84dd062e051c0d485110d1212ac5644417a4821d5c4aa8e811cce3a1c73e8e7f1cf200fc26294b305420c5c432886d0fb21f1c20b9501028e06fc34447578ea60b4e07d80c3216242ec16990b68ea73a047338e8709f63a2a3a8ce830c63030c85940fb81863fc203ac0b10192158403a8f951f2e3dcc7cd84dd08f2396c0a2960f098a2d5203ac56129ca032423c80fb051650940528567005a062c0d4814700ea3a048688ff52182104c86a40758c623a0c7fb908d21c2430c03a90a08c630f043948e671ff618c4801472980b203543ab8705a18e100c85243c19cf242447f68413211103eea7280c901f63a0486890d91fea422c8608033028a172c1408317092a160c262870481f7539407d908d21ca430c1e080990ace43a207dd4e5019203ec84a90f7219652cc4328815059a42a207dc72901f62e447fd40fba9ca00f490b8b910b06131442f885d1d0e431c40287dd028a0a0418b80fb03fd1ca673c909105a63fb2058c0b11d811c760618eee816311e472b803508ea3bcc77a8eeb0ac23be4a59886510d221b440a8859113a1ed438e8ecb0ace3c040588de32c16051a38ec4c50d32118c0f888788d3b158477c46318a0e3b5a2e5c495298513ee24a8e9e8827051426282f981aa063cab293e511bd0b4ea598031098a50c204cc583050256ea011c02301320b4c7cc8ef7019242d406184771d090b4e011809924823b0477a92411df63bac2c080410952159c2b08f0108ee3be432686cb1cae1d3402682290b9a22cc45888b710b221d43da941f08c601e423f84f10a8d0266011809905a611dc26782f901863f447e6816304563f4432782cb048a2f8217cc4cf1cda3adc2628eb90c9e0b2c122817317c10b4e16582f908ee056c16980c31f3a3e5c7b9864f045605141228aa685a7399c7448e83098a104c745895505a5104e327801d1cf10be676080c308ee395a11fc81b194d049e0618e568133008c04c84771d0a3fe47cc90ed21be423c0188145009a131463f4099813211dc0938ff11cfa42e47c890b3007e1e5c02684c518fe421a093c15b29ca049c2b0828b014a029c29e853b0c4218749e885e52bfe08fc7fe90e305f23a2211fc14702b60b4c2098fed1fe608fc7f7441385f23e5c861908d1152428217cc1d9098a05145768a97158e2b441d6898685a7396c7338e7f1cf222a473d41278ace539422a8b87024e43f486491012126192441241278ace53940ad81271ffe3fb47f990030c8e2092093d4e5024e3a0c87290c3211a0aae24a869c824f00fc2b394e5098a118c42f885d118221f4093814509fa1b2c57d86472209049e74586471d1639fc73c85e7092a20ba04ccecb1df63bd42b38f010d961934262847702b6395c0a28ae914662c1a011c0230132049c7cc90ed21a6193c2cc82d32145049e9208ec11de63bec150805924ce21b43e39501037e4a9c2b085851df1026601180991dee032485a40998046039c9208ec11de63bec77a80590b3215849338ef910d621a426e87a5110a21f444e85671e021b2c326874d09f6378c2e5878300ee033c3e687e7024d008e15580230132434c16584a121da423c3278599115d026604c895508263e547fa908b2182030c01e83171d024faca1d818b028e0be484f44138c623e747cb8f731f1a193c2cc803f098a104a318c955018618bc8498ffd1d124324020831727d650ec0c5814705f2429a317c64f0b320b4c3a890848133026477944138b02088c45a846281333b0477d82a100b2193c2cc926705a63b34432848110b23b2c9d98f1c80470aac01184130132466c7e5919d2066030c2f3803f0c5e3aca04cc2cb0c46026438e863121d91c76165862301323de47e98fd1007e22e424a857d0ea518c61508599240a2362209cec31eae3d643948f4080470aac011841321ae104c7ca90d91fea030c2f3803f1d0218be68c946e8827104c87e85e70c96574c84944138c9e16642098f730c5e3e7a209c2a12ada481443687c72a0206fc3448561190d008e77982cb08263d947628ed91e9a12549d9885710c652cc2b080228827193c2cc84131d7a3b1c317c03f117212542be95dc882716643278059054255b4766920510ca120476d92cf1e9d0aae155841321a6104c77b862f1f7a409c8c095fd222e55b401f86308827104c38e862f21611c767798413882618bc85c862f1fe23e448599087007e1314318956c8c5f53ac23d44139d823bec77a8ecb0ac255b42628ef910d2159c43e8beb1e010aae209862f0556466c8ce90330c8e00fc7f58d1908f50aae20990ed082618bc155904100fa3f4c01f956d227218c643285810e390aae45c8e1104ba033caad87c91d32207c155462f9d863d5c76a8f591e923d04a6a88e0882718bc20990d7216253948608b8721b23fd484585e70c8e00fc14092f08827104c84990fd21c63e745c88c28882718c47f890bb1f22104c85948e1807e50c4ab64631a9ca2e1c31890e51f3e42547ff956d00821314aba471d90b2118a318c8b91c220974aad8e79050239fa317cef30c5e3d947628ed91e9a125402c93b310ae) (ReplayFast.packedGroup 6 0x7b62f3830b00e201d4064815b0952022c05480230a3e1264267828103da0514261822f05060a1c0528ab503161672141c4c3093200d440881f710be140446090c711662e22117d089050e0da411780a483db03247f98fed097e0a1c0fb81ed01490a06064851f099e01c40ad839f0e2e0a040a284c305062bb428087450aca228484842818e2e12647f684bf05010ec62b28f0080df0254037845884af095c56d425b90be217440d921b04aa096c1d880aa86170c2c03a88b108f211d40648e671d0239e401f86890fce3a1c42f885d0aca230440d921b1d1e54540a388b31d160a2c0528e7b034e0b3473f48b38b06383a43bd2c327ad118e8ac90ce86170b2c0328075019222c428f84bf0926133c43b8463051650940528015005a117c0c5885710ba218c90d84bf09264e7c0488cf51cf23a2474385812ada1594740831b1d1e0c2c32686cb27b232cc3528cbc88c73a2c73c8e8908c609ac73d4877819211dc6b394eb2ab609745c388b321263ff48538877219122ce24984bf08ba217c42b88c110c62704ab690d880eb02a403a48b18152008a457d603179a215a442c501097e221401a84bd105a40d40c5819d014a0a1c86548859cde1a2475a45d3892a52cc74f886520562164b2242818b064b54140961083e7126498a871703e5104604985d283d30f9c0f440fd833a03f20b6c26b02d904562088114882700d4209475da9d61d720acc1a102b121e6018937083ef12540fb483f8082597a417c4991bf91d861408760904b301459548078dca3a2a35ac1930d691f9e24993608fc3122c9c845138942144a1d7c343075d1cfe28c953482a748a40a940fd807e03f20b6c08d02d9045635e811481e7127c07946b189325802296c08f2261100613084008493193c1244503899e312a097c32b0e7d01be097806e8507130c141431189320c42141c4990e2e067429687d5111501d603a8503050611943f087e7100e1ac423a80390dda34d2403c46520960a0a3f3c7e1212200ec376847521151f862d980e111111bce06190ba8d63030485b44658506140c0118eeb1df20104376838988ea3bca0fbc4a90116179c0fb42838a0601d4358828308ca4b22141c2830fc21f9c23b8039071243d437690d6871300e406083890a1742dc37690b08713126c01c84a901160e242808581097e3ccc2858e4b0e061bcc2f2959487130e2486a47e7911211dc40347e1a11e424401d86ed2d59142e24d850a8d63140c0118eeb1df2140477d84a90116124c2c084bf1c9617ac77645038d62140c82584790721140e2a084a90116008c775849300821f8472b804d2c06217c42b881b0f863bb4095c2a90bd6078c79c825b01661f54282850302551f8623c86b08e373a1406190b48d6301d43f087e70d6211961c880e10072207c24d84bf017e160438d8464903f02fc74246b180ea1f843f3881f1112126c41f8039018216043588460903f11dc40380e1093600e41c4858108c2217c40d93cb213d201e869849707111f9e8479093093600ec25f845f10ae218cab6908b08ee4b22141c1cb05051f860118eeb1df6124c25f80410b02117c42f88570f4a218cab68ef308ee395c1148565279a3c023ecc50519021f8429247c79026580a3c1c0590eaf124c9ca468989263a7a297c4dd10d221f4ab54529893653821c4c059272a03820fbd58525a902ae297847f0a5101d628f8075017e02ac3e3851f00ea030423c8e7c815702ac28f807503ee20fc05f86890712125c9cb80c110ae218cab6875188ee42c21c8c0bf0f050a0e4628689018242ec141846283ef147c03a80bf0a3e01d4070851f00ea1d5c0fb839108ee125c9cb871b90be206c3a843918a3e01d43ab81f7092e4e5c42f88571036218c9e5956d213d07de8498e7908ee158484590912ada219442c8c0d0af60e442c29085055207da1c4c0c11d4e1604606885f10361c6a055c51f00ea02fc28f807501560e243c140ab81561f1e2d9851f01c201d2058c6490e9a02c21c4c4790157147c03a80bf0a3e01d405583890f07030473e471ba7963a6a1c4c0ab0a3e01d4a7387570156147c03a80bf0e36147c03a83890e7a0a24a678e7b04d24f2c91488f487130e242cf8e7e8ea34f2c73d471b8a3e01d42d18e788157147c03a80ab0d1220fc28f80750182147c03a8497272e1ac642f881b2796426a344c0c1210d02ae38d86890eae1cf4a3d828925961ac405546898d12147c03a80e108ee1bcc13f896503322ee47fa471b8d12147c03a871b0eae051c3c18ffd0ac2125c6d087508f071e0c24b85811fde0aa44694783828e063470a85e50ac2259424b8959100d1d5e28f81cb00e91d4647690f48e371a2428f8075028e11dc07086f30326167a379cbb921811a26849851f00ea3fb4262953f10ae11dc431956d21150f2625083c8895708a455144638c8e01047f542f9a9ca032478741f78e3655b20f8c6630752433a058c9270d5e2c2204cc5110de5008e011807501623e6404c90b5018611e47424099a1be11d406490d3211e3fe402c84cf2bfa02641438d67014a3a140ad818b034e051455a814701aa0be40f881f72639026606495fd1ff2423c01e90df218a026487794eb05163a140ad8145156a099c85140999722026420bd0eb0aca43ca07dd4f1003902c677b8075804611d403a401d8c96)))) (q (q (ReplayFast.packedGroup 6 0x125c23b90db2966219442c9397212d070e0e18339015213b42d980e1072113b619c847b0672070ca738339038613ec2768391017e1e9c73f822d0b3e39e227dcf8309db0e44168c0a90395070e2b081c309da051c19c856a8387158419c8e570e3a0ce472b84ed028e070c77c858509f602a40ec8efb0bda159c6928f010d96260c5d195290736143ca4c8ba505a21dfc5cc41c389da0ce40e18561028e15ae72b8ef90b0a11d427dcef90a0e545c77941c389da15842b381c289db0ce472b80a9072617b477e81a5092a3b2ca6184c5028a217443e85670ac23c0427684fd08ea1b2c77d4393812a1444183433988f215ac27d859d0ac20ce423b80c1028e42dc858858520590ce62f681470f4e11dc2b383391a4a0da4183839324b200649ea85810c8642141c590888b3b158427d81471df21614283847727263bca2b5c4790ac216742b584fb0182125c0a390bb217242dc2be84a70a0e303442b944d213516762b58efd1df63bbc6818eec8ad713ec05485670ac2072c0e1c0a903b23bf477d8f011df216140e144fb8152025428883070bda069423c84fa8a073fc485b8e9f216106960d2883889f715842888095060e17942f684fb0a06030485d90b70ba61d42281cefd1d963bec7778ea10e4513ee2888095060e17b405484770ac2072c276cefd1d963bcc27d8ef8821b17b449883071626159c3b685f90596197c46a88eb0912186458887950f222c3c0868b14899317b4048830712de12242b495c90f0e1862256c5ed0aa2155c18388ff28d50a8e2f694f90512482479184350aae154c1af8061003e23eca5782a305f511962f684ec88631aac2b78590884b17b40488535060d106e2f68091060e159c3f0839b0bda174430c44098bda0244183853527d50e4e7918435292d0b4616882f328d50da62f684ed0c310ce628785ed062214cc30c43119e461d9c3f0834f250904a62888095060e10c409441518bda0254183851b06ce037c0d0862d2a8e10940a842ad8bda53e44a0828927ae1f84a4c86ab28a50a862f689410ad10a0e25f86f483e7125437a41a5a0f215840d241df86723e94ad541c38d96070a0d2c0950a22069406f92a7280a47b418e81df0726543c1ac84c90236568c2b38740838715f43298ba3245a2e7a0e0c5e90afa010413581e3057e4bc20d6c4bf0926359c9f584792bb6062c22e8b8510ba369406c40fb8aca42fa06cc7170e1a118a059c24702690036054800d0166008a03ac271213500360068075035a036407d804308ee49ec0e081c303e60a0c3179093214e010497588130fcd0a0e84f90c1211622a486b41f39fea3ff43c18fec838742c484387832171070623c80fb80ea0a0c73384c3001a39f473c803d092639ec975881710b6117a06cc1f3035a556c9f58075001a12a414881a7028e03648548fff0bd60da206cc00d00ea07cc0d6847727d6556c14881a7028e0ab4150850504ba062c28f84a90116179c325849901f658148fd8311291e21bc96987c5118e15ac3fb87070e1a1c4c35e950112064b8c0e181c12b42241420d889701b2136c25640fb81f6422a156cff12176426c8588935210d07ce311800d01520b0c03a851f050639f47458e670542192c2618502835b01d40d681f301823b2c776849308ee3bcc9d9885f119e11e42898efa83e706b400680751fe23bbc24d847721624ecc42b886308f255b485c41ad850600340d641ed88f23bea0d6c6031cf901d6254807503da06b44f481f327d606840a385050926102415688ad2111102603a81f308ee427c31796a083e707b40d689e900ea0a0c25480a91cf639fc08c8493055a051a0d6c1ed00ea0a84254840927d6556c0c581a1035a09740a38505092612fc0f990cb213a179ca2695e726dd07ce28282ad03e642a2204c1ed05063a2c73d81d30952138ca258e7e83db01d406081ed1dd9101623b8ef283db0a0c72b84791df6193c23b84051de501d6141800d095239f403a93eb034206b40a390af210e426c249876282b309b417141198c1e068492089e927d6102406f81a1008e056408c95232a1e07b2204c9e9078f068406f83c6861706bc9f54283801a12a431180a900e2013401a840901860a0c0ad8ff10f2e131405f80231dde147cb0184930122133c42b886110c61ed403c9087045242e423a8ae9216254f474f86290c4e42dc5618aef074631b2141c0c3081200340548283012e27a401190af2c06217c40d830b210d1026038800d0c4602a4061840902b63fc43cb84c5017e008c28f84cf0586426c1548ac288130034254808b015242ec2f384950812025c011960310ae1f5428281d28813003405f8eee86170b3484d4283817e003438e41ed8342037c0c2865b2a8d04ae6f59528801b0034059c09700e90036059830b009a01c4254808b0152008c28f81ed05160324052815b099e00d40c584bf0926580c42f885710ba206c3e1921b1d620034140812b1fdd0a060a2859d1569003618580b30152008c0f6828b019202940c5960310ba1f7425f84a91fda421443c85eb0552003412d822e83db02a423240b3861601d406481ed0dca01c40ad803501220134254808b0152008c25f84932c06147c42b8861099e1f0c43187b500f21df423a8ae921b2221420494c52a7a43dc27f84d90c52189c0598ac315de0c1c0df86f70c75) (q (ReplayFast.packedGroup 6 0x17a40e1858303c651c41358c092c260a6c10e87ef01b1070e0648fed211620bc251822e82e33a2c7338e791d1e17a401f858304d61c34b094127815e0324afe815b059600340b88569009a00d4b01876d10be215c42e88611036218c43e87b503864354093909121ee128c2368ae909fa01e413585e903ca089433341c38926129c280944d110906b60ad8e891ffa11545c38bba819f57f40ad90a321de033c847826f04d643141438ab481f702bc23c93eb08ee43b4853818b21ae016464190f50aca440407d94eb282a0d9c85c90c90b1a051a07dc47921da440425f955b04ba4fac0c590fd295206b42f480ab2172224c4609374800703b405785b3000603ec0b6871b0386030c73d8e4f1cf1070e04885ed060e13fc73e909b2c06217490d885f100a124c25f85250e06421ca4c858104ba22fa0b6c0910bda0c1c145942508f64824a4c8011086211cc31f92b70f0e156207dc00301f605b468180c31d1505b60618e7a81f703b400181ed02da124c73e90bb2136580c2be85e910be215c65888c1216e070c07d41ed8b6602bc06484cf02b657f422a8b8719662b9c40384950ca6117442b885d2436033c0b28565024e14042fd8cb082cb3a3c0a29002824f1e3474340cf9d0a05147fc400381da024405793eb2ab6062c12e80cf0bda0a2ca0a830709fe049c0b284bf092615c4416852700060104445908521123fb48f994cb04010596851908f053a078c8b386072401049e85a8457210d033e07684772ab609749f5818b019e05b409381652152427c211857d00b2320c42f90a5118215949c090ac82cb393c6819094824f05b424984772176426c85881c1210d033e05780ed08ee4fac0c580710b66025c00682cb0192359c26795fd08aa2e1c65980cf0fa6236c09381ad170a432c388865e824f428c87790d3211e12540e040ed81da02bc0b281ed024e00ec44484bf0d2e051c1b380c1217211d428541279dde3bec23c812683db059407681ed072200ec13884bf018211dc85886ed216e0d9c151c697028d09c6057888883db16cc0578ef7092603b446b8eee82cb03b40b283910e3a395a0b2c0ed02ca07b423c88c483db00ec0b684bf2a7e030485d909b0afa09c42f4852109461d420b6c0af216a428c68190ee82cb03b47768efd1dde340c0f640ed82da059407680af103e4b2425f953f10c21f0405f85291cfe0a241698703293105b60b285ed01da02bc77b8eed1cae3bac25f8493006a580c0f1885710c605b46358efb08ea3bcc25184bd2a7a3be42cb83670c82051c14d872482db0974a4c87030555059638480a901da102c16580af021e072c24a800d0116342c6878eed1cae3bac2f4804d006a580c0f1858318122bd4137947110ae31ac90792f1009f087c112870d054e1e6c33088d510620cf4069804e821f02b477b40ed81da043c23c84770bda02bc25f816500761a5c0a3809506ce0c1c15084ff105a067c86086ed218d059624984bf0bda02bc77d8eeb11563bcc02088570dda1f0c4318ef9261615941b385971a4a3c040a386410c7e4adc3658505053611c41af839d105a54040b28a14821f02a42058479015205b424a80a903963bb477581c1080903b61658065015e022c0548ef7211e428c24b803b03c609a4087847708f20384869858112ca01649cb920f0316215c431879b296603b48758ff906ce0a8c9a042d3807612fc79a8697040e3a1a155ce57097e00d479a8f331df21414103c367028d070e38686530c0905b60708efa821f072c77b40af8ac2070c92080af001a43e40e19001021e3a340b681df818642f20b6c2f929ca425c0a390cd0d6e42aa087c00d015e43e4800816d2206070ca1d804327d611dc0a3810f0316436c394909682db003405781c3092a3a7c86d84771d1a030c85e94e508ea425c86682ab21fd02be2b081c32482070c0b685ed0726051c1dd81df015e106c103416d838649040ef80af02da0ce423a82d28673030c85c416d83be00d40268071015e070c17c94e5028e20841e0820708ea05b43828ffa82db129c5c8816d213d081e87a8ffd082643220efc0af038602440ef85ed081233c467a8e89060e3cfc1f093b70b421f820efc0af038649040b881c3287611e49f58477028e43d47fe818b0eb2435a0b8ce8908ea1d4a057c1c3248205c405781c303be17b41c983bb028e030c85b8ff1082642ba0efc1c3015e05c40ef81470186022c85b909b1fe242ec25385070bd213142be84951c95077e2d983930be6077c061807102b616cc3cb90bb0afa0914255908682e302bc026807103860be406494e5028e00d41e08171084a4f9a0b8c229006a16cc3f48b872446217c43088050f6a05c442a8078815f16cc0e18207015e11ec0e193eb035e062ca1d81470812081c05783390a063fec8528d2921ed140e28190d90eb23ffa281c4951a063fbc74f909e867342ec24a8502815f11dc19c85ed1f060eec0a39241015d0ce623b8e7d1d16340c73d42078b66070c05482f9019253940a381d90ace02bca7593eb08ee11545c3818b040e42447fd872921a9081e0a385850a0e4e4c5cf90d90ca64372057ce791cce39ec73f8581040e063c133838b015e1ff20e1c00d03863bfc19c856b817e3a3227dc47921fd0ce62b0800d03860ce487c44ed818242f219cc00d03863bfc23c90ff001a) (ReplayFast.packedGroup 6 0x30624583cc812b025409540bf818202fc0018e83000609fc868847921c601640018497272a423213fc06f0006439a12ac64918a108be1db83b9164d076692e8c80834b141c377418789360224ac29602821b0514297960e81b71f1c97540cf84fe3f8204fd1151d4608a48bc406f813e01bc060c477000602fc741409f813e0304001897a818311dc037409f80060aac859406f80de033c04f80db000643940a385ed0076158448790df0a0a030405f90b31d064f54420908d04ba259204fc0cf06ce027a067c06f012e188c00180a901b6439406781d9172e061c48780c1017e42cc741856908f20a840dd810c830f051c24b803b0bda000c06090b31c2a430c2b990a0819f17b40018d9d019e02a404a8187060e437c28d8519018242cc15680e1211a14fc8614187812a069428885ed060d036e2fc809f84aa01be067800301b601bc13880c92482512c2b290b321be051c86190e90b1a4282037c09f01b6033c00180a906ce01bc7a7409f81b6033c00180a904e24904037944b21a2437c0a390c30946138c850406f808e02440d080df0a2e214c1e393eb013e061c2f983d5022e555c0f5806e81b7033c00182ab01b609c49209449045e030c8728e83044f11e426440db855609c411384a3019e490400180a928922e5c24a8003045e438486f90a10a02036a155c003019e032477a429d844a4822140c5a11bd5093e249936282a327a4023815083834824951949881b717a4132829d26e64dbc3e288fc819f070405f81c101b601c400180c31dea033c85941c183820aaa112c4312931070606d800303820d9c2b090df2a16051a0e0c1c100063a0c001847721a1070606d80030382089487090df0a02066c2b8422580063a0c0018ef521c2437c9f58501031615c20e0c5ed00060e4c0e08497031a051c87080d512b223b48f8824f214107060018e830006102477a40db85020aac0e080bf03820b4406d800304e2542c0a3908d1c16228486140db81b6158411240db8556036c00190e081b7036c15742d1800618c2157c2af04490afe37590c2855f140425384950006428437d93ae844b000c86f40db838202fc0e080c3055608bc00190e1092a000c13894e521860be485080db028d07060e082248557000c7fb41c1838209561688254844f000c86841c1844e000c0e082ab207a11e400190252076340c80d42ab8006439411382712ab609749f5818b08f207041558003057e42cc871803f0afa51bc24182ae857f11e40019177234a340c8af41c18556000c77a955b08f2359c22a825d099e430c15f9039207a40ec818900b203612640e042bf800646ac15f803f092a118442f885d100a486c16984c7105d0afe8d39133235e3aec8cc91650926078c15f8cb285a744b441e915e8557000c1558ff7000600fc23c90e321ca42cc164c55b21410aae00184790ac23bd400180a901224fac6b382f9074a46ac29e90c302da07645cb8ba117160e9c1d68b9307a62e02153c4752bb50a0600190e484e3000c77a4255818208be00190b2844f11dc112c0031d05080634086850bee229a0ffc4c5208507b6791843501e907963568e3883bf17b42ea85db1ac64adc3c28618838f12fc17141c38bda18fc95b8ce8835b25dc838416dabfe0964183416789861aec64040fb8a0a065caeb40ed8afe08a41358cc281b7141c253818f090903663b090c6815f1b2c6a580770b99013e3399378801b1c342924003801a000c02780af01b23a3406d8eff03be3a348788493097e0a2c9f380c9212e062c267900102b60a0206dc00d000615ac06cc04f015e003400190f101b23bfca7590ab217a425c72784fa81b3003400184ed007602bc006800321e212fc6e0808b015211dc86d84a300b2038499386ed10be215c87c881b10c611ac98584db09be166c34b8147012a214c2f290ab212e16040f1826916ee388c3cd8255044e0a9c06d404f815e003400190f12206013c77f80d91d1a077cb01885d0fba032484b90011142320409390cc81b3003400184fb01b216cc057800d000643c488184bf0afa03b474680c3217a032422a84cf02b6213457340ed815e003400190f1093211dc85590970382436a06cc00d00063bfc027c00d000602a40e584ec800703b400180fb009e033c0d680ed000603ec0278091019e03640b380c32c06215c4318035009a17b485c84752162142c251846d0b2e0d7c6b1416781da000c07d804f012217b418384ff019e036424984bf1d1239e473e825f0082078c14e84751d021bb4743836702ce051a067c0910bda0c1c165828b02da019490494990b12161c2ef85d105920c043ca87e0809f03b400180fb019e013c0d6ce7b0186426a027c1ad019e03b400180fb0386124c25f800d03ca580c42f8857118220140618035011601340e385e909263624843858303c609bca38826b15ea27dc304804f03fd079673c86f51cf9070e3798e8a835b033c076800301b303ec057871a819f03b400180fb015e032426780cf01b242a47f790851142542c84e81279c16051a06cc0c9015e133cafe81ad08ea124c0ad81270a8215940b8804d006a580c42b885d10c2218c43e87b501b244144038fff21b22ba444184fd00f2542c251846d09b21b243ba877b043a051c2cb8b0d0276382c2f186ab08b50366b01885d243600d405780c92bfa))) (q (ReplayFast.packedGroup 6 0x5441838c470412551493d81a70022147425680b68413054405c8c4701220c1c27f82090a3a12b41af80b711ee4be431f801129ea028430c818b0e0639fc86295d7218508260a88c47215e53e413d94491b1e064430c92c303fb422484e90c51c9e43220c8c15b1bce0c2405c8c4729f2064423d85690e5a1e1cb04868a832311d447b82450ad24d2c3c88795070d0546104845703fa17b41618393032205440fb84ab033a124c1db83170a490b0e10481fd012217b40a880e705860ca41d181b90c5a4f9c22b852f03ee051c218856b076e098c2008b4c858708240c881510956051c22b841b076e1adc218420983fa17b40a880e7051a0eeca4c92090e0615ec10481fd051a526439c9209012217b418394f9061233946f5856f038508262c681f68323064423893eb0316054407384770812082420d81f7094e0f54afe8584844f17b41468de727a21862104c40902a2039c1b383ee82a308240fe80910bda054419481f682a308240a8850324820f82104c151083607f41b384fb13d203241db84570412098c3d084310ad6089c23c8e4f0771089e13185ed0122229ca7c83a305a60c1c27f84ab0442089c96184a70c3209c638195d6844f098c1dc8245179619642b284a883fb0644238415182a213ec92081f682a3064423884fb0a82147c0a881fd095600d44f484570f42140422684a683fb11dc113419184e20644064828b03fa0164a7582c30ada13241e384df09b6131c18b8267099e301a2b6c2c303fa06449f3818b08ae0edc0fb83170926149640784a68587064406484fa83fb064406484fb0322382ca7281472a1607da0c8c1fd03220eda0fec52504c506462c482630ada188c16181910862088401a92eb04be205c40081fd0af6300419a8651095115b62b681910b12098c22b8623058610c414f826109f60edc1108317174e55445fe459b8122024c294458d828e141427d8371028d16260c8955b095515b60c883c9808e028a0c8c19104c611dc1db843107aa0f2420a4191876e0a3422b82630322088425541918322149614f8430832312ac0198431011e17ac9758817103a200404d831709f64904a2481f7028e1514254856508361294127412b88ea138a00ec01d09f603242928262803b0edc01184c70256007445082631c16115a095c0230a4a051c28284990bce098c06484fb076e0644263812b0ebe215c38696330952159420d4525876e4a2c21841d983b2172a011c097004513e60a3808d0d61105623c83b884e3025c13843ed9122108a1b8c1910b9d01769c1916d0c31016e24983ec800f137424f84bf0a02124c42b885d10c621d443e921b134211a4248854709ee13e429280070012016c02e84150dce1a3c1b88a2b10e220ec2b6866a8b0b140438c882c852b2a3c4b88de7065e4f445488a930d1a2a341de86cf0bfa0a5204dc267013515fe1ab8d6e81ef00e4ac44003800603da0a9c00302a515ce0018edc8ae3000c650456b80061f8a2acc0031f5114fe0018fae8a5f000c7c441638006058a294c0031d81149e0018d488a43000c7e1451580063e7a289c0031f75142e0018f808a07000c7bd44fb80063dca27ac0031f1513c60018fc089db000c7da44e380063dda26fc0031cc5136e0018e608993000c72e40cd80060332063c003018d12ae0018e5a8953000c7d144a780063e5a251c0031ef912160018f7e88e3000c7d0446b80063f5222dc0031f8d115e0018f928867000c7d9443180063e3a212c0031f7d106e0018f9a8827000c7dc440580063f5a1f0c0031f9d0f760018fd887ab000c7ca43c78006397a1e0c0031f6d0ee60018f9c876f000c7c643a780063eaa1c8c0031f590cf60018d3a8673000c69b42d3800634e2168c03b092e09d404e42cd894a194435342af855e2adc61284f518350abe1578ab509e63072157c4f109de2af2141c49905050ab632a87348553107c05d427f8036004408b427d949e1abc66542718a3e008a131c0031f21046608c90b500063a1407f8f9884b7137476989a082333a1408c847721a5046623c811921da43ac327908f0792160411185c922bd030e02f920d2626010c65582c107ba030c042411988f243b40fb81190c461d7477b84970492423a08cc11921dd07de0018f98824f098c3d88512823311e408c955b08ee097487688b921a504668768ef704fa277a061d4491d2102fe18b803d114a4b52054c8e51e2d029e6f38b488007000c05f80a9004609fa045ce7d01921584a7280a71cce3a1c45d8e7e80df04bc195968c80b3554419383730601013628a86f7060d000e001908d00060164871827100de439c25484930116010423c8e83214201342f581e30186051c28288ad10de0abc3cf80d51fed030e001805921c609c409390e52142078c03790e70bd60aa423c8e830082124c28f80a9023257f406190b327ce382c861818b04b6117a093c2710a3e000c13f82ad055e42cc7fb95fd211a22840fb90c30a0a049a156c00300b2438c23c897a80b309fc156805900061d5c84642ad80060ab406190d108ee3a0a156c27100060ab4157c0c921650ab624982710a3e000c7fb90b32bfa00fc22f908d10be206ca8590a1028e0b3470590c285430a84921922284e302fc13842ab8ca2565a12ac5e704a90a862be96688257160c660401f8626007c0718deb0865) (q (ReplayFast.packedGroup 6 0x70c73d81711d09070e0a381910386159c742950b1cce0a06a2580470192251a0e1ce570386159c0a541c39cae159c74281911d1639e49878be8836b55c435a419189560db427f85ed012639e40c887030736010474287011d05064673c84ab03220db42f68619065212dc0da831109723a120c8c19109923a220c8c5ed0962186c30c84ab06da33d467881c306da146428d84c10bda311c14794490321070e1b387390502070a264ce791cf612ac2608e85188e393c73e44b189561304742836d0a32146c6238e7d1cf633d467892c3096239e225bce87096e12ac1b684b90ace3a1225cc51f091112de2bd84ab19de33cc67881fb1d0a39e474184751d02124c020800708c10c46255836d0ba21f820dac4ab06da1f842b78e8f188e39f42f6809319ea33c499f81fb0a1e4d2474483110d4a39e412286590cca088c07a81b4865339ec2f684ab01260ca474288a70746311c73e8cf519e24b0c258ce4f1d1112066778cf308ea3a0c740847f800e4c9a093c12700163b320e3c47f038e39f223fc4ab0126093c1d19457087a33d467883af1d0612fc171869704ba051ca978e071bf20d6c1cb9543047a276a127c24f1d15077e3b281d503bd109e741849b097e54fc42b8d4f1cf5093e213824e88db55cc74041a19d0e129492381af289606847428e7f1cee13e2127ce87015a39f4252849d0bce0224236824f2c1a1f0442b82d10a4654fa236c0ad1cfa09d428084a5093a0224a474427884e071e13a84ab087a071c741443d8316065497b86fc884f02b473e4409a83211949044407a9fe0db207ed3af10be217440287dd01f910060a8801d07b90ff6062842482eb035401f95650fae1f748f9885d02ea11fc22f43e180e2056a1e3c3430291096e24f825a86770bb45e542718bda0ff20a1d57d016a17740a48177042600aa048c42701e9001604880050be20cac30c80050be202440a88143060e1be428d832b0746316430e85db0ba20a2c31f82d30ad201a43cc8e370411050e002867f0cde1a0c340867701220cea002c00502a2255451c856702860a2c07f8c4727ce0ebca1285610a7a004431080b70bba10ec562813d00da0c042ef847a828705440028955147249040a1804300be102443f82d2828700140a889550ac2431c2b390cf147202440a1847500aa051c28390c11cfe433476b90c280ab17b41b680b90fc20e6c02a4143800a05442b3895508a2158485790cf0122091421e81430bda0db43f08bb1073618f462186628287054400289550ace158451c843d048a42bc228954310a22ec2002c143078e001406181fd215d030e0a888230dfd00161e38143000a43142f685ef218e14040a880c300d652b447b87e508e604f427386730b22430c0fe90af0516269c9f3818b04e21882061c47b02a253ac06143c78286054423c8475078e208c86390c506b2430a1e3c00508ea050c2f686ff028e431428290af213a433484490c125d6124c20343599cfe12f486041f9a92a1dac0efc4270175050e0a880050bde17b424589e92a8a49ec0d38015002248bc05b81430bba0d341ac813d2afa50ac23981df1e7621da0efd41508f5050e002815124f6004405b922f0bde17b40a184750fca07462aa84728287054493d8011245e001405b81bf2a8a069cacf8015282a27a4245814305961554267847b0972051c03288771aa61fb46d341b597f62fdc3b78bf88287054493d80110bda05241ab834b0286054493d8011016e00544f4828d0c42155439c80270f95050e0a885ed24f600440a48343016e27a4146861124ea159495d83f6800b02441838143114e14640e886ff218a42bc1e381fd0d0a054405c81eb01220c1c25b84b10a32229c23a800522c21f8402ad4f50c3100160a890c708f211d40ef85b3215e024418384ff0eda4cdc00280a1014a004491780b70bba06fc1a28055036a2d4c41990c12a2e430a002c151218e0f84048830709fe062c0dc80e7008e028c015825d0096019c0ed80bb0536427420080330442001418a8993023a491496b8bd905da2fda002c1e303f200143fe88030af648a490d861926f61c0c240852a88033aa46418eaa87c33a5489084bd223d001600281e31a990f1e0a88091060e050c45386730a32074437f84b709620f1c169801100d202840dc82090682548c935811c85a72144917427b80d609ea104c14900ce076c30541d1851a074430e414381220c1c0a182d32189050e0488151060e082416983c709fe0f8423a84010286186438184c90eda15943c884630a3a4334252846d039a05ec0508011245e052498b95b088db02dc05d8a670036012cadb82c10306577c0c585e30b2e136c432846d2181136e44684930a5513260a88475078e15a43a186910aa21a8c05d8a6723b20b04aef85e282870824048830705a6132420086170bb6050c86784510ad20d7c33141439b1e050c96144c9880202440a88307014a028c30d861d00224a8c906922f016e1594abe8b1888030a2c30d861d0bbe221c95143e1812205441838209078e0eec1f0828b284a0ebc23d80110c3610ec2e288f687c3054416990af07c201ac47b96390b890f8688f91911c9e454a1e3c15125f24faca75805f26261d740bd88508777119c23d42d382a2551493d81a7002214742a880b68587051c3f68ff084f758e423942098122) (ReplayFast.packedGroup 6 0x54bc2f8824707064d9a127c32b242908fe0498306846717b434d422f8cba073415441b58076125c04e8c990f7e1edc14d881b23e606d2102c0a50a7a0ea20e3c4cf151502fe26280be838b131c37a41ab875e06aa0e1c2290456421a0d7c47b0357024c03588f70aaa15442398fe92d810686005819188ee0f52057c1510a52126c2d1941f0b02217c42e87a510fa11c425384bf0aca12a432680ae82cf14140b3412f979e2f141d08bda825b0dec62b83a8822b0b9c1758c8e81d324443b68aa701d22ab408a8aab0ef61dfc5548a9d06fe12cc20e93850dbe0c1c07a8aa30cde529c2ab85fd176618ec2f680bb0a29045655380e9155a1db448891e9152a04bc5548781153a08145bd8669096610741af8aa1066e484c31b812d15322a6c55282dd060a0d9408a412faafe1a8c1a082c5292e15841af85ed025d03a63ba87710ef22aac55480e91539061629884b50d9905e6114817902ca01c40ad85b3095206142c08aa3245a2aa4049847b295a064455285bb154d0646a3395290a6a15a20bcc179095201c42d98245188e06140c892df00e2024c2b4853508f6550c18388f708e617bc2438df4832311ec2b4853d295a0bc4310417989520614049816500e2056c11485b308aa16045518245075e091c1a2837b06ea2b74565847b2a86559c47b85dd02ee05e4158802b15a601241d094fa830b059411485b300e206442c081851e022ddc8564199a0060664780418582b600141cf818527ce11449e880a5048a2a7454d8617045d06462c085b308aa056c0c2819082cb01c40b241918b6611545518245220a02b4780418581420294008922f030a0bc4122418582b62a8c0b2c16521d105be25f847f0b0a32fc294414b89a24d3207bc35500ce0522045c1d528f900e64538c848017002c07b8e8700723a34741808b0e9a3a3c2b38e850a02109c72b80051cf2183425f80411cce20b40c5924681173a0c01c8e8d01ee3a1c25284ab02963a2423a8e8109ba022c2a68547037e13fc2808507017602dc7428147003606240c2841f03561972045ce8301ee3a1c005814b1d1211d474084dd09561b7401c8e8d094a226444d881510b2219c4d084690096000491787e705363a142b38e8f04fa19443128e791cf6022c9bd82691cad052e74180391d1a03dc74384a50956024c2d9814b1d0201aca5688f7053606fc0b8889f1136233c43d816f0b2e11cc26c840d2d821794319864d0b763a3c27b85672d5105c62a5854d09fe136435f96c082df12aca56829b00723a3407b8e87094a18d42f58e7a8297129426e859927c621ac43488cf113a151c2a68483037e51d431a400b9d0603dc7438e8b0016395c0a58e8109ba00e474684ab0dba093c74280ad0ace39f4747864b0e9a09f20a5c0391d1a11d4744961513bd002e745800b095652b414d8e7b28e239e2005c097018e1f344068e831d1603dc74380391d1a3a0426e9225092a002c73e80c91cf639e473381e304d651c42c195cd1812483c15283630465002e74584951d0603dc74384dd00723a3425281a11cce131401f93b3273a217c73d800b10360f0a07bc0391d1a03dc72b81c7029503de01c8e8d09561e8c0a380f7014a491c050825d1cce004473c80b7245e06fc14d8e7b1be6206439793890297158474240f7831612ac3d1814700723a3473d80f7037e052c73f838b02e206bc73380d502de1fd440d8e4d1cf105c60a38e7f0716062c01c8e8d1d0a06e49af80c90fea08fc73e414b80723a34255839f289606cc0028e791cce3a14745826b2712141424c87f50fee206c395846d1be503de73d84ab0f46051c01c8e8d016e23dc008804b1d02028c250825d0ac23a1407b828d289639e474588c31ccd03de01c8e8d1cfe124c118403d81920a1c2b081b8807312ac01c80f70f4603dc01c94491cce33bc6798e870296159c7428e83007a3a2423a8e81000e4eba01ec0f70072512473381911d1639ec01e8d291cf9052e0c88e8b007a39f474786571cf617a40a540f783223a2c73d803d1cfa09942558e57093a03dc74481711d0a00ec0e2809d087a070a0e2c1711d0a395c07b8e8903223a2c73d803d1cfa09942f487bf11824dd4747856503871204743417183223a2c73d803d1cfa17a42b38e8f0cae052eae98e7881ef06447458e7b007a39f413285e9007651ba01ec0391cf6064474585e9011e12ac15c922f2ace02ec0258e81039e3a1c01e8e85093203cc741403d89560ae49178011007206447459439015a395a01cc1910956070c01e81711cfa0ae491780bb00ce00e42b081db144207142ec8cde807312ac0b88e7d2ace3a0415c80bb075e39e401e8e5700720644745849d03863a3c73d826b028e17a467a8cf11d0a052c282870d01ee1d6c8f787b7093e194c48d8e871d12212c73f41719cf200f472b803903863a3c0c88e8b1cf609ac2f4865702e23a140a5964282e30644745803d1cae127473d8e7900720ab474481c31d1e195c741831110d611d42b081711d0239d4743431183223a2c01e8e57093a39ec73c80392bd505c60c88e8b1cf612ac917829b0b7d00f60e18e8f1cf2051c0c88e8b1cf612ac1408e6701aa00f40b88e7d0cae12542c185bf280e278a0b8c1711cf2064425582811cce00f40a380d51cf6078c745826b29ca478473f804b071614b20b8c1910502))))) (q (q (q (ReplayFast.packedGroup 6 0x2a069c515094e002406c85290192034a06cc1cb0a2a129c069c263076e0a0c21840af80120324108402386520026124800909f602bc069800b0046056c25384cf030e036429440d38012034c27d8565095206442638493077202bc25384cf2766542c42e8147243602ac07c847702a20d9c1ea8529061211c42cc80130bde19342d68cba81f3145438684a881a711e405784cf01a6056c00584fb01b300242b28151015e129c25485150986051424c870d15d21f645768657028e1d14705826281a70024011800b09f614a40c384a68013129c12480d90012140c23c800b097a04aa004c0d9059e14a412484a7015e058c01f800901a60b12076c4790015034e0c8800b021a0f0a004c5b302a20f7423c800b03b213d4004819d218e382c209842505060e42004d60310c21ed442e921b10fa1f740a883dd10ae05142008527007e124c40788790012034c03c83610156335c27e870d03ba104c110821f02a503661678529094e09240a884fb007e02bc0b184cf066603b406c82c5080a156c20940ed858a0f7206cc0af094e058c2678249059e14a427d833302a203b400580d909e2109416e852081b305446b3853f1982217490d8eb1076e03641ee40ed807e0544b01814510ba0b143ee840507ba03e400483b701da104a199c18b033a0644199826329c6115a199c00b02a20b2c22a853f048a546c5ef42cf89f60924253819b00760b1494c839104d2104a137c1cb08ee0a242044249815e07da0c8c18b03364fac29440af84de06441248561015e054429480e106c6129a137c24902a214a40c885ed0f4e0e4c22b84fb031a129c2628159086109260c88515042253941db845704de10c20c8c19104c508de23c83248323064428a8191046e158427d84a7086217a420d84950e460ee423c800b2986215c431960f078508de131851504ee0eda0c8c191001608560a883ed0a51064623c8191077213ec2b0841b02a214a424b84a7098a4ecc42e887d0ace2fac2544211839614a20c3c4c51092051c1b381cb07d905be19c833d07aa106c23f84a680c70f54013c3b900c6098a00cc663144e03d2009c47900320ee40098263092e00ec0138515020b156c21840278772098c23b83d5004e018e2388249076d009e1a783430ace34942f68d6d0952114c2b08333292e289a009c01308ee00641ea81cb01c215841b182b324c9006600c849700c607dc99388610f82009c131827505a206542eb81e1082a50d41db402783ee11dc1ea932710ba21f419c833d08fe106c25f8019008a018c11b93d50aca021495484a88033058c27d81f703360edc17182690861004e0098019092e018c10a85d708f2165c23b83b907aa009c0fb85610836137424f818708d1009e0a384bf0d2d0066022821100c6166c294810927d60404042401388ee0b3c23c80190026009c0828e9104220864031834f06aa159c2b084eb01ea021402184c502de128c27185030a16169c369864d09090b3e0138e910026006423c82110432018c1a7835508ee04142b3856109d603d4042804302de15d42b7839b0c3214fc65a8ae709e632b20b7c5290b5251ac0e588cd05260aba082c3430ace1b8a013c1f709f611dc00c847909860ee41ea8339067a05bc20d80270aca12a4365950b028e0c2465e85750ca616a42f68514804f0d0c2b286e28027004c108834f06860d2c1ab8e9126d9006623b8479042208540318027008a0214082848f00320b3caae85a927ea05aa167c479004e08440318045010a0854082801904320b3c91c81e7091e35b490486190f0e1ab43a1927107d20ee41318727076d0066972853f00310b3e2d384cb0a72123c2c880190c3214fa013c47908ee0d0ca0d821104320d3c1a583571d22133c1e0936d0b52004c02185670a52009c2b080f528d6072c10c834f0686114c14982ce87831a1433884d286cb0464235436382a214a424b847108364f8c0c3c86510b24e5c1db40af834205442948071003b11c4005801d06c602bc2b384a70952125c365864d030e0eda1b1c00b018a098c91280e0803b00740fb41878b0208a4633941e8207072c13140af88ea0ee2011c01d08e2008c2948561020500761b180af003a14a40568262815f002c00e852908e202bc28084a506ca03140c385eb0865061e0c3851286cb0d941ec828908e202bc252850100160074294802f07fa0f040c394910e010ff623880af094a1404005801d0a5217ac0c384a687b3007429480af08e2002c1ec802f0f5a14042f584a5030e116a1ecc0af003a14a4005802f09da067c16283c0815f0d94057801d0a520f6400543ed818a098a1ecc5b3018a038413143c388ea0f52057c01d0a52002c1e183fd001602bc1dc43c385960074294800b0ae602bc20d436586c6148400e840a86c700741928528803b0544238801d0a29071624c81c4865349042944325818a002a188d20d064a48ba183cadb060b0bb457442dd87da3ac2162c50108990ab62d7964100d248ba0edc4210302076a000c00700021f9a107c66f2d1903ce2b283af057202ec5108557041d000600080f284ab001c21141718e9a1294049806b11ee52b423a81bf053605c4465825485530f641ce42a58be208fa093c64f0bd60a7c2cc812684fb09a414492cb0e7a177c47a82fb24525ada123c3af0e660a244a084472d8e) (q (ReplayFast.packedGroup 6 0x159484c4139806204e4851909b19020884990413981aa00c404681e327d256f2019cff11fde3ffc7f68221006628bcade4105828a3fe40a28287051a3fb43cb8fef05061b92014c00b005205147fc80af028e04ac2b281650a0a002c01a844d0e02065c3868005100d00a60018153025600a4aa294e30142004405285550aae1594267815b020a2cf495d83732a9257f454f834306ba0dfc563813b15d62bbc574957702921a543b782eb0499041609581530052538c05784cf037e056cafe8adb15d20bb416190b48053002400180af025607540a980a1002248bc0528551047e0aa42ab856504ba133c09c815b28ae150463b80290dfe0bc417991e119a6061c107832f070e1b6c2ed92510322118c8448c91107e12fc08241918b8e2cbc7724029800607542288291095a001498b816f056e00a20a9c003025602bc0dc81d502b6133c2ab8551047e57f40a9418780060ebc93c85f70cf21a1c9ac416f82c62b7c1738aa682c70bb41758a9c82a72bbc2b28163073e0014574897f02a62bac0b790bf167a0bb456d416f800600241cf80050a820b2c14382a901462b44008927f245e4784485894b00de1eac56d8aed06d6187a0b1c39f000a2a7c57482eb02a642fc1438ab506020f8c1f58ac715da07bc300914482a71dc43bc825715d904e60ad95fd038d04ae01b94d5000604ac2b29457015e06dc0888037099e04e40ad815d23ba0e141c080ff25f62d445ad8b1d0aae0b9c5af8777217d04ae0018565015e06dc08880370256002c07f92fb0aae155426794d516ae13cc5ad847912fe48fc7b68b53192242fa0a8ceef04563bea09cc4cf29aa2a2a095c1451d95048e3d18002806f000c01b800b29e61fac97d80ff2bfa051c0918d051fe209d417141238a82046400e90f0806f025c0388037017a3fe40698099028d00de0628497007657f422f885d0fba215c8f980371fe2034c1514037800607d464088f7028e00dc07cc0d301f102be06980af01f104160ff91a881f308d400140af815e00da054cf2b0152248201bc003020a0af428b81cf025604e40c480372a9e0e5c340945709d100de0048003020a073c28b8123025604e40c48ed101f2025c2b094f306ce034c97a8b7502b6133c0de839f07a20f6c1eb81d7183e0cdca2b940d09d20d740278151157e2acc5608abb006d05460a8800a8257002400181050a2e073c0954151818a1e5a091c0030012041428b81cf024604ae19b855e8247000c2b094f30016145c0e784d902723b4409186e9034e3b2c77b8ef5092658a2091c003020a073c28b8189057a1972082cee7000501d6750827500e903e61ef93b481a7034c001954301c1034e06980e19c0e000a069c0030a2e073c97a8b750036019c0c4808b23965a5411740afabd2000a04cc4c51091008e0048200803b00742b080228127438c8729463214100fe01f94c31ffe56d47f6403fa1ca56d48464023a14a008c24b803f216e026487b803b0ab6024a04cc0031b5607ec87a91672121024e11b90f4807f000c62380ad21ed009e001826d0369008e001802301fe0ae48f095670ace02ec033847b1442325cb3b402380463be485b90a50ace43ec92090f704063fec32b803f212217a4aec40238006311c0a38ef9216e001492090a5212209447fd401da1d6000c0a3801d1dee159485190f30046002c04990b5004e43bc002836d0bda423c1cf838b085e09642a8854f0442114447b863f178e176423d409380064784064820b00220186143943c804f17a432b95d3211d008e00190a301fe4c4c0098479216a0a6c877922b21d9007600e90ef0046002c851800326260a6ca38908e804743bc04b8071015a02f200ec003188e42d419280138006311c25692fa8013024c001c00308f2000c2d9802302a214a407080ae8007000c013802302a214a400e807106ca129c1dc80d308ce004c0b784710b5e15942cc83b7020a12a42c086cb0c9a08ec6664003894e034c0138467004605442948003024612fc07c820702dd000e0698467004611ec2f694f9094e009c0a8852900120b2c032800304de0a24a4c9209053a3c8c21a81e70c820d7c2ab8553056629dc030930280070ee4013802302a214a42ac800305c6259425f83a680c70e6c30c40278ac2008c0a885290076125c0698467001211ec013809900c6058c095845702a61edc04e826d0861058e01180090362158a031c56101a6119c00480270ace008c0a88529092e058c0d8873d05125aec5b6861903da018a0b1c25d0ac2034c233847b0012009c04c802302a214a401d8497025602743db815390c6008c0a88529092e034c25383b90836051c9f185071aee11c42f281028257008c0a88529045a115a013c5670ac2034c01181510a52002425d953f10ba21f4095825d05c6009c41c84a91642129c5f5841a804f008c06984670512009c2f6846527e9009e01181510a52125c01380d28257008c29c80090996211a082c057001248cc63e4103893e1374431887507ca1232069c0d307860ee207cc02302a21a5c29440af815e002a069c02302a214a40d083b704522ddc21840af842a008e00480d30652040c01180af0829008e06983250045034e06981f6815f034c0fb80af01f214a40e5851504c603e4294803b020903e61858008815f002400580af04c6031419440d988ee) (ReplayFast.packedGroup 6 0x17bc7f48473299a37142738441063a19cc0c5859102a60324002828b02b60cbc1808621246e1c0cafe8183015643b47fc814502d102ae055888f10b6580a0c1d0e11fee15dc86f41698ff605a42da85c1160905a655c8acb076a2b720a9c18b02a605a477b90c50b3e423a0b4c003188e000c07f800b006a05a477c82c51de905a60b490c321c242843d690e682d312fc16282e3218e09b48524153a60a054a0acc4bf21c5054e77d90c902b2429a09dc5711b5a370c66d8db48227000c62380ff048d041e00180b5003e030647b8b64816b000c15a81cd0175007e069801f016a382c0a985df2d8e15a41c985e51a2214446c1827d1af502d600180b5016e072407f801f068e05840df922f01a611d436e80c1020e49bc00186c10cee034c07f8187072610aca5282af05e2184c67341078006030405a80b7039203fc00f834702c21b04917829b01a611d436e8c470016041c0b48113027606440cb8267055e0a2c0c14197800a346a0c8ce05097a37da09dcde1097a375a089c6c11a4e38046ef828b1c4e099c1574107803e0be468840c19b3e007e0018475016a02dc082922f053607240698c47075e03fc005835b2396276c117813b003e15a40c884410db2430c52f825d032e094c22c80c1070e041c1e684ff0a3607e40d0879881830c8c08983cd01820b6427f85870c3206863818ef5092e059c8d4915f225a35c425291a282cf067c0b3419782b6291a00fc009072604a42f785f1046601240f5802b01c6007c96186d68323000c09d80b5016e07241d78475037e04141ad91cb13b648bc14d80d3188e03fc00585690882297c12e8183030f002c24b8187032259641ac41918322062c9dd83cd09fe545c8694191805e02743db88630313583c8694187a18e59648754183830e580c42f881b03063c843548f60830712f4779413b800602d405b81c9075e04141ad91cb13b6034c51c828b106e15a2082c2cb00c902d616580b500ca04ea05ac0030022509407f800b068e19b433b8183045e02d412e81891ba6113c67385670af6184c61f823f09fe00d46d3844d05b604120c4c003068e19b433b8183045e02d4360801b01a606242b48f03003237220c4c00304ba03fc00886c30d82509400585670f3230fc3818615047e13fc6d381672bae348a05ac003003606242ef8621099a3c0c3a180b50f2a0bf20c4c00300360c0417d844f016a1e54a6781888307000c00d80d30512054c2ef96c70ad20bec28880b52d29054e14492cb066a15a209dc00300ce0ebc1ad91cb13b608bc09d8011284a006c0698475188e03fc005856908821b6417f8a5f053602d412e81890306122c27f85190a36062c96185e30c32165c38181532bae061c0cb87b9032243c20cbc02f12b90646432956321a5061e7aa8f1f1e823c2c79b8f5b0bd62e3c79c41538006019c1d7835b2396276c117801b0276034c2b4844105fe02d40c4848b0a36146496186190e06060c0c584ff14be097407f800b020a054c0b3c02f0495054e0018067075e0d6c8e590df0277000c00489db045e006c06984750dba0ebc1c9851128fe08cc0c4853b016a1cfc17f83512c35041600894251de9033e87290df01a643840568ef50192382c15f8ff68187158400740a7abb6331489c403d838618aa014c0ad2205004e05690d8801f003c385800f21be000c007801300524c94872870d028e14147fb908d0b060dc2014c003001e004c09c87a3005215940dc8287014600448f090df21ca423487490e72bfa00f445940298052004e00180130272208c002839f0371004e00180a71c6e159400780c3019e0414063845300160d0c98980132a7104160018e3728ae0ebc2218d9d1b3e0d6a067c00900064c942b280c30222515c8ee8e370746003c2289333089e0f4c07f8c4721860dec1bf800b020a0bec21c8a8725461a4406783bd2856178c7a64105800638dc2b2844f06fe0dec22883af05e602eca568551047e184c11983bd0bc6438a061d54527ce1142053c0090006003c0538105104600141cf816d0372030c05080a5002204ec2148227078e0c9a09dc2b71fed04160828139815e06da082c0090006029c1d18565001e4c940888105018e133c005801303be57f45af8b5d16a21dcc87441058012000c99283a30aca022c623839d03be0414310861d07f64f443c490c2820b000c07f815b00160b2c14490c3085255441938bed06ba198c0b28294814f002400183a30aca515c0078139020a03fc06983af0116056c0db839d014e0a2430a8de70e8608fc33686750d4615441ad80bb05e20e1a053c301014e3a741fa40a7814e430a09cc003104600141cf81b9014202940088615016e154411f41058006003c2b280c700164beca79801308f2451c08881b71eda133cafe90e916be2d443bb8b5a818f42cc0628ef4807b22f442d92d48053003c0144037a34e46ac9be4033a0d24204a38906a80630bb45f040299fee437c87290b3211a0714850400f800600242a08037015e04ac007807101fe4bec98983ef27d6556c02181e903720fcc267887f08f20e94afe8b87196e323406387c925ba4e8465c855d066d003e00180af0256002c01480bb053602dc00880a3014206e401e8105051a062c0258147011a00cc01880d5027243bc84a90a91902078c00741398272423c24c81670e1a))) (q (ReplayFast.packedGroup 6 0x23405980ff0016125477a82e90ddd06460098146830f000c00982c7245d060e00183af00260ae48f080bb00ce191205fc70d09320a8400540b3817e02ca0b5c077159e2b5c1d08ae08167000c06485f9075e004c07f80c302d64224a72828700c2004491791e1016e17740bf8153027a01b40c381832126115405941838006004c06480c302d64224a72828700c200442ee80b7027a48bc8f0817f00da061c0a980ff02b6002c2d985690eda111c45185df030606444268147211e422c6b0908c8323065c0ee81908307000c19692b50cde060a0cbcafd157a17fc5834191955e2b2c2ff8acc830f000c07f857908f61784180418383f21e620bfc003285615d44b7823e82d705ac24a8003002603fc005814721164214848908d011a17a40d2416b8012000c2fc8013073e05b406483af00d611d4ab388f7295a177484984552bb6054c09e806d064e50ac7f4823f12de14cc2b3966529ed02fe05f817f0ac205aa0bfc0bf0192003c0b540618192004c03080a282d7000c13581e3002651c4604829b043a058691782ff0176019c64b40bf8192004c0b080c9002653940a38fef213a02fc8504161828e3fbca8590a282a70d149ff413b80121dac37b840e821f23dc001410d8012093c33140d3a95a000a067c493101500a6800874d1ff5004e01480130ace0642060d0d921ee37a487740b5800603fc92292d705fd02c606790f8812b126c877401f812a007c55285c315f102565818aa70b722bea00fc5b50b7a2a8a009c00301a60584009806b08ea007ca66867d08e5007e0018013003e059c069802902c211d4a5688f7282601ac2b380b5075e11041ad809508e650aca3386710cfe07e4058838318ae0bc43cc823f02761d1a058c003002601ac47b94ad003e059c069802902c211d404a847328ce0ebca098441087650ac33f856702d60c0411f817f0b2a326c01681db02f60974338829b01fe002c05880c91c16056c3a3832f0182576c087810d025e01dc57f410fa11251c48ad968122ad043621483bf078a0ecc62740c18dca4ddc8658ac715a20eb457640b18006004c03588f7295a007c0b380d30052058423a809508e6519c1d79413088202d41ad8567060208fc0bf8595193600b40ed817b09fe097414d80b1052e0c841fc87030e02029c0608f59237e46dc8b59139092e04162528d70818302b4b0985e71eb502c6001801300d623dca5680d302c211d404a847328ce08fc0bf8152812b000c0b39413003e034c273846f0ce61a1406080948027000c07f80b1002603240ad40138052159c069801f002502c6014856701a6007c08280c9002702c408680131de502c605890f6821b000c07f800b2c1e219442c800301fe002cb01810f21dd041600180290ace034c07f800b020a05147fd8ff5097a3fe2082c00301a600a42b3801f0dba041408690f709ba4362086c4cf2bfa2b92082c00301a600a42b3810501fe007c23d816102ce02d41d7810d1c16060c93c835b0cf2225436885f705ea374c11f80bb02f602920c1c449047a291a086c00301fe002c0568ef71df23bcc0868eca82c3000c0148167016a0ebc07f95670572086c0828441239211ea014c2cb00ca034c01481610ad2000c15c8167075e086c05a835b0472514400f82f9052d05866398002820f1c4438690ca819f440c86d90ab21e2126404786f08183000c035900908e500a600f8029030e034c2b4800301fe059c92280d3016a056c96b8161280a0bfc180838513720062014c0c1016a034c3b48167003e060c11e8197019e041c17c847509d6068401480b1815a3be2014c003034203fc00580b10051068600180ff001643dc01490d90e9a13745f3807715ed00a60148efe819f007c06781970182060c11e80b501a61da400f82f921ca000c07f800b034202c40568f4a834302b47a840b18e9a02c4324807717f5065e00f8187830e46d40c882f9015a3d4a0c8c01f019d061e06980c121f615a400f82f908ea44140c380ad1e8d061e00180ff0016583c4328859015a485c78a41838006007c06980b5020a059c1d780ff00160d6ca09818321f639547198e3d015a12f469982f91c89060e0018167075e007c06980b50ed204141ad86c71b72367c2b88dad1b86192423e41678006019c0e480b68183000c06080030392041c001839301a6007c1d780ff201202aa089c1130c9a194c8814113a1fe192487e410781a615a2055c003072611ec7f493fc803f000c05a83af01fe311c00f80d3020e02ac089856907264b2ca3d90790bde3fa40d1847b2a8611ca09dc17b03b60fd2083c0030a360a92055c0090006060c62380b5003e034c08380ab0d5e0ebc2b483931fd204ec07f883902b60be40e4800b030e3fd486e90d72182435486d908b02ce0c5c326874d18ae31c20c3c00300d6000c06980b5003e311c2398dc502a5059e7fa90dd21a2435c845814502cd060e00180b5003e05a607f83ba82cf08a4074413b827637220a9c003001203fc15888448157000c0048107016a007c62383af01fe159c23d9543295a0a6c055823f09fe05ec206817f27ce11cc21d85950c361864015825d0e0600b400180ff0016054c0b481670e02430a0b4c7011de9054e8768ef7211e428c5da90f08157000c07f80b5003e11eca0995430ace08bc08381c901a6311c1d7800b0916) (q (ReplayFast.packedGroup 6 0x2fe004800302124e9c20c40b580260d0c1a784528167002400182e5012202ea056c013018d026677a8ff70336437a046c1451ff9022e00180132412450c20340678026019a036c0c51e01019e7f28f00807b004c01e406180263bba02cc2d51de500ce00990b2805f452c009c0030026000c0178059188e03fc0d580b2805f000c23a80138066004c017818d01fe002c0a380d500c24344850908d00a6125ca3c40618006004c0a3802f006603fc04c800a805f000c1d78059188e00cc00982cb00ca01842b094570116051c033802f1b4e428c878835b00da08f484789db0e9e4312036c00300c22d94033c00300b2311c07f8475035500be0018013028e14140198195093603fc005802f00cd0186030800301fe002c019802f0026051c28281950166126c033c44d0006016462380ff001600cc01790d121ce42843c9908c80c3000c0598013028e016462380ff001600cc017849708f602d403680ad00ce054c11e80bb13b60a6c04680bf193201842f590cc817f000c0098147006603fc0059085213e42742708dbc815b000c01984970166004c0a38059188e03fc005802f056a54bc05d825d051206fc05680610326027401387b7214a58cc85540b58006004c0a38059188e00cc8738d9f1fee428484690df0e9e0c0c8614067800600cc24b80b30026051c165806500b20ebc62380ff001601b41ad8067245e02dc14d81bf011a141ca8b909f21b60414845408d8006004c0a3805901fe002c019802f1ff642948758c99011902b600180b300b2311c07f800b090602b4a8b880921f102ce00183af00b2311c0098475009502b60018059188e427c2f590da80db000c009814700b2311c019808901fe002ca098dad1b32370c6c185eb034901860018013028e00cc04480ff001643040d290c680b300cc056819100b201842b390ee80c302cc05a9105000602cc0358061241a0b2c03283af11ee34fc2398597295a0a6c23a806d0066125c88190a9022617ac78c40b580060184165806500d6504ca2c90f68167000c1d7806100b20b2c03280b328ae022c1ad85611c8102ce00182cb00ca018403690e500b203fc00580b31c9238c47288e410a0e3b5c2b38e548167000c1d782cb00ca018405a82b506b6019c05b81bf21ee000c87280ff0166002a05ac003017603fc0df800b21ca43dc059c5072a2e4362036c003075e0ae4ab380bb043650240c1818716fa0582030c05921de002400180610eda0d041a280ff21ca00cc04b80130ac2054c2ee80f5173623dc05d801b0022550c15c823d0342056c1c2837d003214f429c901880c301842b3910480c343bc02cc003002600cc0ca80ff001600bc0a390e5006f14142264033806e000c01991e100220ae405d956701fe032403080c30ace065c23d4037800600cc623806d1df900ce00180b500660164059803700da004c07f800b00c2004491780b70bba06fc09e817f08e6030205ac059006e01b4881800300da016406480370166539487b80ff02b6002c372856700264414004816d0d5e1d345858ad881670324061405980da3bf40018059075e03fc0598389035d02ce0598d110012000c165806500b200cc2b080b5011615941d1876500260aa4a2b83af06b6472c4ed80bf0d221d0c951942b0dad02fe0dd894d01e602fc78040f383762534090837f08523bc205fc69314e60b845b540b382d2000a02cc003075e004c07f805908f6012e025800280b311d47798003006601642b3801301fe002c77c8eff028e141c76b8f00811b0c0c86340598066016423a8ef31df2000c07f800b00c712f477b4059800603fc23d8003075e004c025c06b00c500ce77a8037019200cc03680c3235900de00480030192004c00293e7284a0a2c06180368067002400180130a823bd40648033000a4f9ca12828b006f0e7c00881b902da016405b8567158a0812019c0031dea03240368013236600cc05b80110096028c14390cb226645948408403207900ce0df8ef50066000c064806d01fe002c3fc8013233244cc8b29081207a014c0f1808f01aa2f943cf90cb0fe253949c490de8067000c77a80c900da004c23a88f7295a06fc14d9133236600cc8b2903d006e2f94a7290ca80c723dca56806308e604f42ee4063801210ec7f4806302fd01b605980bf00da023407980b5053606d400180b300da15940798495002603fc00584bf2c06217490d81470a0a003478040b5800604ac16580650116515c1d780bb016a05c4688940882e3000c91783af00260d1c11e823905fe06ecb1f827e81e702cc77a40bf81663bec00181a300da02fc05994ad0536023424a80f302e203fc0059351054206c40dacf1f28e23c2a0d8c0b30bf21c3479441a38aca01b205fc06d0aca02cc77d8003017e01b4079817101fe384400540bf800601b40798171011a02cc07f8f471e8a02fc7a040f38006559c079417181663bfa036c06d02e1065e0b085d9144105c60598ef882c3000c0098160811b02cc34e806d8006002405983af002603fc2a0819700d6559c47b85dd02a604f403684750b2e10ec7f485ab0ce21b840d185672d8213fc0468f671ea2135c7b7408d800611d4a56829b002603fc25281711ed23ba4323808d092a58aa0d1c003002615040cb88f700d6177409e956700da05fca56419781663bcc00181910a0e) (ReplayFast.packedGroup 6 0x124108808b0ad1012606e8075005e069405c806b015206c4069863d0b4a01c423a817f0322043c2c886171c7e1acc352809f26320f9c08d80bd00923e0c144409f8f32064a017c07501a618e42d28239006a019411584ff019600bc04f948d04221c0c0a5409f805e032c002807501a618e411584ff0b4a11d40c885911c7e1acc04f848902a24ca4306812a805f01d4069863904561694038847502fe064401785911c7e1acc352809f09124ca413f815b2bfa035a04fc07500d611d42d285910d4a03740658617051a034c31c81910482043c7148567048a2b1400c402f82d201d4035824101ba032c146865d000a034c31c822b2c421694038847502fe08e4032948d04221c0c0f2802f02e62f7c5e495fd035a011c22c402f80ea034c31c822b09fe037412e8475006a01c4249870121c6027c908802e82d3032c03a80d30c7208ac27f85a508ea08e401a80650af6523410887030296160487187010369052e0b8870102a1032e03a8475019601ee153807a819701d4140847501a618e411584ff08de18f4038819104fe056c22a807102fe00d45808aa315e2032c3be8543092a118442b944d034608a40cb40dd80ea034c31c807108ea064408781bf03be11540b48281014a08ac0c5817b0a6a03740a595bf04fe57f40538ae683bf089430d416980ea01c423a817f08aa1c240b495db007a2eaa0b4c45500e205fc0fb81690efa2ca20e8d09303ee31040d1407b80f605a20e7c061048e067c0ec404b88ea043c3d9804a839b155413d41c98dc634941a18234832306440e2c10f0aa208aa0c8c0d3021e01ac31c81d082d7159c29e82450372006206ec0dd039e1fb40e240dd806a0b140e6843f03fd02f603884cf04fe056cafe80bd015a580c42e887d09fa1b2406bd57703d9022600d80dd04dd01d606b8075011251240c8816b0aca0764280850503fd05ae03a80892896512402380a301ae05ac0c884ff047e57fc1238071048a06e42b48c77047a01340c98121297a25fc097871103b1064e3318244809b01340ef419182d601d4044804701460974923818b2896091ca2480d7006a0764249844d032207140178231039105ae03a8089248e062c06b803502d6092427f81d9089a00ca0b5c07505020222097c16b025d03e62a78557045a02ea03ac07500c1035e03a808924820182044c1e903a901d60f481d500ea0632013c193004d01d603a808903ea0a8c019960f10ca58ec08b4089840a014c03a807100ca159c0948245028e02240e5856103ba141c3a6825b0065022603281fb08f501d604b8071031a02f4100820700ea07d404480d703ba11fc05640898112051c10784ff0a02092407c81dc841f025c01a844d0159022624b8089006a141410a885710ba218490d87c1013a097414b81cb09421f542f28033097e083a14bc5ed1081085604b9603015901d604b8071017a02b404b80352c0612f443081dd0f82035c03a958681af062c10a80d683d30a5c15082a501ce003c0f442a585420a8e2b081dc8543063414c8032853b159c1224299898a1f6a14bc51f01ce003c0ee93af031a0804103800700650a5603481128413122c79f82570c3102a612481488027004c054400980120b92001c0130412000a0a1c013000600240a1429380260b4c001427b802609ec001422f845e000a0efc1df0005024600480908293004c0a48002847f08fc0014039801200e204fc013013d06160048184852300241d140558006002402a404d80120132037c00900dd0a3e36e80028517004c256416d801205b20d6c01303590a262088002850f004ca9c42838012004c1bc427f80261e5a13ec0090d5d09be2ee800283f707ec001426d8982000a06bc01301ad032e00980ca810f004c043407b802601ea03ac01300e9099e009931684c7004c7c340178012005a12cce370005095e004839a84a700241cc42178012085a127c009071d0936004838c817b004c05e424b80120dba124c36d000505ce0098172848f004c8574245802642fa121c2bb000504ce099800284834834001423da8ae000a11dd54f000508e6a098002846f004cabe42358026442c0014233aa86000a116c009066d08ae0049528844f4c4c001421f9236000a10ec0090661086e004832a842b4bdc001421180124eda107c009063502e605c800284174cdc001420780263612102c0131b1508060098d8883ff004c839406980d2000a0fcc013230507de009918a83eb004c85d41ef802646220f6c013217107a6009917e83bb004c85b41db802645320ecc0132169075e00482f683ab004c7f841cf802640920e6c0132051072e00990bc8393004c8be41c780260b020e2c01320dd070e009844a8373004c22841b78026114a0dac013230106c6009828e835f004c14841ab80260a620d2c0130525068e009914e8343004c84d4197802644220c8c01322e5063600990b0830f004c12141838026090202fc05f000505fe009824482e3004c88a41698026446a0b0c0132231054600991168257004c80341178026421a015c009005502ee05d8002816f02dc0014113a45e000a084c1cf000504160098f3080d701ac0014095893a025207fc01302a103de001827f022e57dc05b40f5855a000a079cc2921d903561c28c2a8193000c0048310818f000c00980f68183000c034820d245d)))) (q (q (ReplayFast.packedGroup 6 0x234076815b0632008c0348287003e11d4010828100e2003c26780932bfa192c00f816f00ee2f82049c0b121cd008e0ad80a1018e02dc0a4814306ae048c01180c905020392046c169011a017c02180b72872033a046c16924820084042801f2a3611541f08b871546024c0468145013e3fba0b4c28102d6003c0b4801f2a36021426784552bfa2e1c5ef417187c2133cafe8a9e82d702f422a81af0146010c0b5801e82d3017c02180b704820284056954a8043008485440cf848202b452d40218042033c2849241019a06bc0518169008505aea8d8085170e2eaa0b4c0bd07c21b945858ab0826306bc05240cf8262033c01090cb21de43dc01a816928923ffc0ce82c521c905a687780cf0042432c05e8147043e215cb0190e48263033c01081230aca03ee86590ef028e4394882810701f503a601a844c819f0084021807d835e028a010d44b00fa017c02180b7014206cc0d3800f0f6609bc010825280fb033c00f944b00fa0884a8d9013226644e423a91290532158489e407d819e04c4a25807d01d2469c82084cf028a0f8454f40e98262512c074407d8262512c03e80e98ace0f8437280e9220904c6a2580c1010a01c41a28347067e04c425d807d026f11d40d9856101420a3c008814904de0e4c944873f0e7504c6060807106f60e0c0428475289604c426785670ac21b9405985390cc646d48d087d121f504c6060807106f60e0400f944b0dca0c1a067c0bd026211d40674131a896147c00790e521ee12f486c40cfa12a033c87e40bd8e1209740518043003e02f413b8265210903c602f814b019103be87c90e721b63bfc8788dbf1b8211fa056c345026e04c4141800a807f1db4014805f0482055c13381491d22002c02180ed02b61b8c05a803f0cb2194487f403f8eda09f401f86a105be02b40d28c12815b1db4609801903621cf42b4403f85ce1a82014c01f018a030c014842d05da0b9c01f80ad1dda3bfc77c82cd1dd502b63b6827d018e08cc2b48113048209bc0ad8267035214446ca86a0807f007c061802905da10bc3b6827d018e11d427580ad02d203bc87c90a5007e431a077c0f101de40020b4d0c1213e00fc86d40ef81de03c623e90c3007e4282056c01f018a3b2c0568ef88053007c06280c70eda09f4014865102d23b2c7768ef9053e17ac628805b1192234477b8867105603c477880ad01fe3bec1778cfb04063bcc035827b04de4e94a3d40ad803e031423a8ef3053202b2078c76d073e06e40784169803e00a4328876d04fa05a401f81b901e2431c8488261053e088449c403f873e0014101803f21ee20fc848403f8bd60a7c32882cd18a2425446384950ffe216401f41698eda429415581b9073e001484295ef215103c6155801e8053007c06280c71dfe43e48008029031615dc87881a904de01ac86d80ef8532439a014c01f018a3bfc3b680a1212e004411081130292083405a8b1b02b608dc0af801f018a1db405a820d0536062c06195a501e204ac01481691dfe42ac84b80a50442251454e910301de0a341938bbe82d319443a690a521220884975825f104d03c600f80c301e23fec7f79001059a3fb2078c01f05ce056c11b815f041a03a4078801f05ce0bb43b680b5041a056c06195a50eda1a848d88be082572f7403b8ae280270d1c05c805f008a052c05b800b002606ac1ba812b17c6209208ac16701720d6a018c1150062163a01bc0af0ac200dc0ab829b0aca3c047768ef71de201842a28146806f15844a68ef51dee051c01a803682b70d0c1a081c682af017c089407180e2060a042c07102fd002e042800a82ab0554005414b82ae002a041c08300150206040800a80ff01fc00540438086002a022c0450015017e02f800a827b07f4123412d87ee07c200cc76d003104ae1a0812c8003124c00040bf8d8a02fa084c18f02e9037612f8d3c81af1254af5400d89320032044c0df01110136026827c81ab1b0406a40cd845e05b2065c53703c902f668481f4815747e400f409fa8c6007a045c0c5003d021602f808480f701aca84404f803e0332020d47104d6160c0f1849513ee01042f495d905ae013a02bc109028d013e00f800b0536089a025c06b08e500be1bd81b6803f01d400f802f039a043a017c02f0096007c03a806b0482034c08780710ac2159c23a8245009e11cc10c94670fca02ac12b867104de1b6c1318018809f04f420684e7200a08aa025c01f00ea01ac12080d3021e11d4024804b005e159c0c28511039251ec13d816b1b8a0c72024c47501a6043c03585550d7e0712017c1d903ba00cc03a801f021e06fcb01885710ea09ec26c8549094a072a00fc07501a60a6c0358475005e043c239840d049201240388191027a139c027817f003e04d2024d09303ee51c40d1401f80ea01ac017847300e211d40c8810f027a139c3398bd300921b6c3b682410172019469f837f00ae1034124807b009e12bc0bf801f011608a45ef8bc1063e2f52045c07500d611d40c8810f005e11cc09e84e70ce61b6c2b38bd300ae12bc01a817102c205440a282c52bea04aa03dc07508ea01ea024c07501a60a6c035847500e205fc017810f08e610341248191027a139c339804f0092074400f807717ea2fbc2da8bf880931c0c0e881350f221b6a017c0750322034c11c80650b4a18e406e802f034a) (q (ReplayFast.packedGroup 6 0x1164127802b2d4a0ddc0be817701c62d4c0cc90cf00a20fe201cc275167d005e022800a8007159c01c856121f600fc00b8003073e001477a873d00ce017c076815701b209041b48f692c823d1c1478f6f04ce19ea01fc03900060e7c0028245007e01b4011c0ed0046055a01fc01903f6349201cc003073e001400b801d0eda000c39e8038802f005c3b680030e7a022c01cc56100be03b40ab80d9048201f402a80b5038d005e14e96b1002e159c00c80030e7a441c2b081fb291a00e4232401780060e7c002856700da03b406c9101024e4372001c003002e00fc05085610ace02cc0dc90fb245a198a050c003291a00fc00b80a90ac2028477c40a98a1215841198292807f005c00180a9291a03b400f80ab0ac2159c01f90fa8157028400e40a98bb602a200bc0ab01da007c00c81fb0a82005c010803fa48200fa055c0170ace06e42a0800300fb02cc119866302263494011c15b0dc5005e2b380190a82147c12290cf1b9243a400b802300fa09e49a190030252051c01390ac804744049208233213205e404040178ace150407684750045000e2b08533049214f439b8731047e005c30a80ab0d82480c1a183410cba135400140ab8152482430d87370a7a0334063823304de05241ab84d48153159c00c81fb08ea02ac2b0828f015a1cdc29e85330a72095c00b86150bc60304054801b29d21f2c1a98002815b00640fd80ed0ac206e413e8663004701d40368075215a433c28492410046051c1289002815702ac00c847503f6476414a85b081571b1434385ef041208fa050c561214a15840ee851f2122125c062916701da03ca04fc005073e08cc12080b701020214a8d87550126054cb5c82890386011c0b18165028a159c7fc40938a1251247fc814502e1020608980b7008602840a180ad049205ec137407d9ad63c0203dc6550c9e16cc24984bf0042017c05b80d900f6343c6858efd1de63bfc14585ed04923be402c84ff000e040c22e88810b8213da03dc4bf0042036402f80b702ae147c00c803b04ea596417182eb05da062c0ca80e101de01942f682490ad253e427f82710302090c3808703291a079c09e8bd106ea0fe2032d0f71b6e36ec23f90d880c70e1418c4009817a005400488dd0db61b8c1bf8a330d4a3db41a08153251206ac32e83a92196433caed8c2f18221dcc616404b81160072024c259036d00be12c802e808300d426281452aca04243ef838b100a443c1108273062e547c3d4403981160362010c0c5003b003400f8ef9003a3bcc02980211dfe3bd44d08865102a3bac9758eec80433bb40108efd00823baa010c01d1de6003477c80191dea018c0fd8754803b007c0068eed08ea3bec04f8efd003a092477d806b021e034c206807b009618f40108ef7005b393c7754021849217b4688801904da159c108850d04de3c0469282630219007677684751df603fc035800d1df2007c77f864f1dea22bc77b80d3048205242b3815b04ce04ec05a8f010dc61a82006c08b001a00740248efb1dfe3bcc0558eec803b022c0068eff015e051c00f84750ac23bac7798ef70942124c28288ad1dd9003604580af028e3bd46888541006a0074b018505097e217490d8021005a3bf400683b0805b006414885ed00721c0c380402181163bd42a080af003a580c42e921b10be1e9425f81470a0a00d400f856501fe3bec78086cb0cb200342e687011dfa15ec381948c803300b4341867506960d2419f834d061e0c342b085670ece1b7c0db801900be02ec1378511203e41e4054853d035604b200ccd9d005a159c1a48561067e0d3418c81b70cea1b7c032830d0626371c00c853d0a7200846a88145098a0c14544402d8162062c343867506960d34049807d00be087405b8045027209bc6d1817b0152164c06c805f043a00b4343867506960cfc07680810dc216b409a90e3058a391a049c0bb0186004483d833f069a0c341898319023a024a061c0bb043a011c04940bb80be010c10e40b1a0f61a1c33a834b067e0d3418683130042024c02f80d9043a03b404086e10b5a164409a8db08127003c0458dab1b46354468685010c1a0236002801480fb022c68640698c2a08fa010c11b023e0c640224015811a03b423a8021002a159c2b280290082485c6be8d81213e42848518007214900a6845908d211e12f48484015811a03b400f8475002a088414080c30045005604680ed08ea008414080c30046005402090ac8047422c7f6908d0532424200ac08d00460a0406180b30ad202e4076801500e217641c1837b068a0d1c19f83410c7e00642fa853d2a3a04dc0984015811a03b400f80210cae0a0406180b30ad202f45d681af0366028400a8011016e00a41318c97079e3402014cbfb17ae1dccaf04023811a03b401080230022011c08982410536056c1338069009a06dc014405ba10a425c848805b211d00a6063815f003e01f4049802902c9024e54e8163155a02c43b987771556480c554407d803e0884014909880d302340768023008e031c008811302b6057c1208267003e11d401085670aca133c04995fd0c962f8403b8ae88047008c05d81bf01420234076801f004201a403e944b034e051c0678c9f00821fb47f640cfa10a3fbc9d490a280d3028c03480a0816342642df90ac8047028c050802300d306cc0d74023818e) (ReplayFast.packedGroup 6 0x43bc876855b214500b6001803b012a008c13a8013005a00bc0ca80e1006e0b2487140378076008c17382ed006615f42ad87f30d7a42946be847f213d00ce87a8db31b5e11fc86b402f8e3e0564171402d80064a648728fff097e019411d8d7505c500ae001811921e1009e001801300423bdc01180ed1df600b477640238012004c1cf8437109e1f3c0274021808600bc051401b806611fc0c64013800600240098245003e076402f801b01da159404081dd00c2073c01d82c50065006e0018247003e07d400a8061039e0a14076871f03d9004e009800b0036000c011802721e200848734027800600d4013908f2146437c11092eb01ba205c2c0886721da583c23a90d2804f1294249850100424284456908c8047008c00680270aca424487080db2149009e0048003082d008e00491070aca43e2010c5010045006e00980210006002c009800d0aca006c00c80b9002a033412485ed0416009c86f908f044200ac0a381150a3251240b3809307023fe402e95fd18ae04fa015c003002a423c11090a321be092405c838b00820cec7fc808500e20dd42ef804701120e04a4680cb0239009e00a824909fe124c3068023214242347fb82610442078c4fb94490af61e840a3948d043e20d2011c03501d20efc380400d8006002401a90f30ad243a40068123097e1e842728146803700240018da70ae237242b28d9f097a36b2009c003085a002c00d8023004e067c04b805f048202dc0ab80eb0356004c0a48267042600ac0de82e7162d00ae02f8045002e092c22c81d7072a2d22009c003085a002c00d8023012e06ac0158027033e055c14d801901d60b443df881b002606ec70140138006002402280b900be09040b38459002607841ad8db928821b4470b402b8006002c00d8023004e067c04b80eb0055009e001842d0016006c011809700be090400c80eb0232369c87881ab2146009c0a38115002639cc015c1bd1c05004e001816700be02e4022845900264c340f540238006008c00a8ef68047008c00a8efc804700546858d0f01da036401b8ef51df63bcc12a8ef88037002c008801b00be036405b81bf00463bd401b8ef3092612fc77c8ce3285e1242011c00901da017c0408565244d006e004800300be43cc77b856501da0202008c003001e03b487684972146459c847400f833e126c13a965905a21eec076885b21c64e5c846400b8012000c8678d91218a3634005808d1de2159486380d9218611fc860400b811a012a004c00900221db412e80bd2932002c02f8149016a00fc011801a8017002412e800b0006012c1e4800e8017000c00f80110012097405e94990096002c002401b8cc600460048011003601840d08269022d006e13a8eed04be3baa008c003001202f410d825d0eda028c0028043008e0e7c00f800f0382002e139805a8013000c004876d001600440178055047a048c007802b008e491c026874518ee47f410d8005047e2fc43a1816d09fe154435180b70036017c08e801f063210bc1c0805105d6088462f8c75211a0eac847405197b21a843ba8bdc809b000c02a800f0eda00ac028876d009a198a028c0550eda00ac331801f00aa1db40158123047a00bc090806312fe05bc03b805102da001400f816f00ee10bc09786d50ee204aa028c0030eda03ec028865717f10146001876d01f6041c38790c48023002c004801100aa012c02f80b70aae017c05b805105160692028c76d009a0144331404d808a03b4026405180be02dc3b6855100d2000c037823e8023000c3b680108093000cafe400b80061db40058568805f0a3400a400b8006003c3b6802f037201241be944b0096005a004c0030eda01440258009009200bc1be800b008a004600785688013004405b80090aae0152026c6e3070a0e0c005400980061db42b48003001230640338b3b00a2004405b80e1129a01b4381804d00ad01b63b6874902420ffa033c003001230640288011016e1db402a8541001e08f407081bb0aaa309c0338c3b0efe30d2033c39f0096011407380110482044c1f88c0b00ce2b04005814d12fe13cc61c40578006015c0ec4067808a00646e8814b0216040461c8217184213bc6cf405780ae541403040518006004405b80090eda028c0528043008e007c00780b300a206e413181a7192d014660c804d85da30d2004c0510d72000c026876d009200bc004837d014a012c02a800b008a003a02ac00312d90046008805f0146012a028c04d0eda0dfc024404d8eda013402880550d4601b45d68c1305ce019a036c04d00aa1a8c028876d0ef22ea417580678db6007c07640558e9651dc3b88779182d0146026876d12fd0136a58869e807f02cc015c0f9009900261f581b88007002400f8003002a0082004c0ed00be02dc00185610ace002407681570536000c015803321c6428491590e4805703b406c8561051e00ac00180bd002a069422a8b87184500ae076805f048202dc0ab8019000604cc015814b00aa35e461580d50cda19e46da858b010604d2015c13300be090405b815702ba3a440ad85612d720e4c2f981eb02ae04cc0ae815b00be02dc12080ed0ac25ae41c985f328ce01fc2b38091070a0ddc00c96a50f5e2e540018015005600fc0be817701c6198c0868051026a06ac5a490c880ab0d5c099804501e21584044403f848a))) (q (ReplayFast.packedGroup 5 0x48ac7ae400b80020052003c003009a3bd406c8ef3004e124444c889b10b2219c6f287e68003000c00480ed01b20004003802b0096092413880030042004400540078012000c000807301b21594003820100360772003c003003a00340028009000203b406c856504ea003c94c80071fee367c86180450112008422280190f1e09346b180c6800f001400f80270012000c000827501da159404080d9097e00cca9f807b10be215c4148875007a088c00384912115001e0048565212100060028003001203b406c8565051e020477a8efb1df201846858d0f009a3bcc25f807b00b2001c2498a4d00a6117400087951b5100260018009008e00dc01f80ed1c9e010a013c1bf0025007e14d800c803b00141204013800a02da006c00302ad001602f8003804e022c016801d0026000c002801f001a159401490d1211a11d472790e280530984b018857043e051ca24802921223fec11080fc8053580c42e921b10be201401a85010b6e0b143808fed078a088404d40138926000c002801f213e4214850803f021e11d411082732c0615940df90a701fa215c85287151fde47cc28083ab289221ca001c00d0aca000c85284bd2141000e233801f092600342b280030442001413980fd03c627dc2bd802921c23fdc280849f289222b40a387a121ce087c1c5948d10861c0c0094029ac0612f442b8ffb043e074a001c0030051006600c80be80bb000c053405b80060442004c0090489015e001890e8027004c1e54055800607e2029c0131929014600181da809f000c877404d80063bda025c00303b1011e004800321e5010e00491008083000c851403f801242b201ec01305dd00de00490988063000c0a8402f8006423a006c00d000900b6017801d0012000c002846700ea014c01a90df21e6423c8518565044209cc04781e3005a219443687ff102a1e743da809b1ab64bac068869900f20c542bd90f11ff2050439082492892011c9a6811c805f000c869806b08ea000c00490f30012000c01e801f003a437c00285650482027c1cf8085214619745e580930249009e00a804a804b009407b93e127bd008e022815501e1004e009839f004e008c046801c8047008c0628026805b000c875818921bd009e0118013085a009c0168021801203b413a802100be090405b815701b200bc01580f5253200c40228037220e440486e8127215900de3998565018e056c0a78089019100c600190012bfa133c7fe94df1fe900be0018275003209242f6828b138e15a4a7c8733291a15ec71f8f2309120b6c3c5811502f606041fc832124fa0264afe8030805b000c013805f004600ec07680d9005a) (q (ReplayFast.packedGroup 3 0x4003801105a21eec42d800b005e485c027400b800e002c00882d10f7e004c00380010076439484680d72141004e003800100120b443de921b097e3ac46b490f70b064242005c001001600e4008c001017a001c000801f092e00ec04e87bf1036004402a80312b7a0142008c0070002002424b803b013a1ef490d8011097e3ac46b481610b0607ba008c001000e021c16d400f82ce003600180ed00260074001800b0002003400481530f665ae40c3801700b602f4003800105b60b8c25f805c801b000487190e5000202f4003857d00ae0b6a003c0070013159400440078016001c00f8003000204147af8f2101da) (ReplayFast.packedGroup 2 0x7004e0024005818b0006000400785711b3e45c46d64001800e00040058003033601240ea8fed1ffe07cc7f740038002002c0c58003005e012c024804103e6013a001c003001a001402284590afe003e006800f000a000c00e8009008a116406f80230192005ca6480248017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41521 : (runProg 6 (evenMask 217) (s41521,get4 s41521 0) p41521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h80 h82 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s41521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R (R Z7200 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z909,Z4464,Z909,Z909⟩,⟨Z1553,(R Z5427 u120 120),Z1553,Z1553⟩,⟨Z2768,(R Z6428 u85 85),Z2768,Z2768⟩⟩,⟨⟨(R u100 Z183 100),Z3725,(R Z7380 u108 108),(R u100 Z183 100)⟩,⟨Z1113,Z4728,Z1113,Z1113⟩,⟨(R u37 Z1876 37),Z5695,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2940 121),(R (R Z6784 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z486,Z3880,(R (R Z7485 u16 16) u80 80),Z486⟩,⟨(R (R Z1253 u72 72) u120 120),Z5046,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),(R Z6002 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,(R (R Z6945 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z660,(R Z4240 u120 120),Z7674,Z660⟩,⟨(R u91 Z1428 91),Z5241,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u34 Z2557 34),(R (R (R Z6299 u16 16) u80 80) u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3282,Z7052,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7225 u85 85),(R u65 Z29 65)⟩,⟨Z1001,Z4530,Z1001,Z1001⟩,⟨(R u91 Z1591 91),Z5480,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6488,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3756,(R (R (R (R Z7416 u16 16) u80 80) u85 85) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1158,Z4944,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z5747 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2956 57),(R Z6812 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z511,Z4098,(R (R Z7515 u82 82) u108 108),Z511⟩,⟨Z1345,Z5083,Z1345,Z1345⟩,⟨Z2339,(R Z6074 u108 108),Z2339,Z2339⟩,⟨Z3186,(R Z6966 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z702,Z4290,Z7795,Z702⟩,⟨Z1501,Z5301,Z1501,Z1501⟩,⟨Z2621,(R (R Z6325 u16 16) u80 80),Z2621,Z2621⟩,⟨Z3323,(R (R Z7080 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3595,Z7280,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1036 u82 82),Z4612,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1641,Z5529,Z1641,Z1641⟩,⟨(R (R Z2855 u103 103) u120 120),Z6664,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3816,(R (R Z7435 u16 16) u80 80),(R u8 Z356 8)⟩,⟨(R Z1196 u85 85),Z4965,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2129,(R Z5813 u120 120),Z2129,Z2129⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6886 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,Z4142,(R Z7563 u82 82),Z565⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z6114 u82 82),Z2382,Z2382⟩,⟨Z3206,Z7003,Z3206,Z3206⟩⟩,⟨⟨Z738,Z4346,Z7843,Z738⟩,⟨Z1517,Z5346,Z1517,Z1517⟩,⟨Z2658,(R (R Z6343 u16 16) u80 80),Z2658,Z2658⟩,⟨Z3380,Z7114,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7305 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1097,Z4684,Z1097,Z1097⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),Z5606,(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R Z2884 u40 40),Z6737,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3840,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z441 65)⟩,⟨Z1214,Z5010,Z1214,Z1214⟩,⟨Z2193,(R Z5871 u120 120),Z2193,Z2193⟩,⟨(R Z3102 u108 108),Z6921,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4190,(R (R Z7613 u85 85) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1396 27),(R Z5179 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 (R u104 Z2463 104) 112),(R (R Z6233 u16 16) u80 80),(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3251,Z7029,Z3251,Z3251⟩⟩,⟨⟨Z830,Z4404,Z830,Z830⟩,⟨Z1537,(R Z5386 u120 120),Z1537,Z1537⟩,⟨(R u100 Z2693 100),(R Z6384 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3420,(R Z7174 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R Z7206 u82 82),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4484,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1560 27),Z5441,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2776,(R Z6434 u85 85),Z2776,Z2776⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3739,(R (R (R Z7400 u16 16) u80 80) u82 82),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1136,Z4910,Z1136,Z1136⟩,⟨(R u101 Z1899 101),(R Z5703 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2944 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z497,Z3884,(R (R Z7489 u82 82) u85 85),Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5053 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2299,Z6030,Z2299,Z2299⟩,⟨Z3167,(R (R Z6952 u82 82) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z670,Z4248,Z7679,Z670⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨Z2578,(R (R Z6303 u16 16) u80 80),Z2578,Z2578⟩,⟨Z3294,Z7062,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7233,(R u65 Z33 65)⟩,⟨Z1005,(R Z4540 u120 120),Z1005,Z1005⟩,⟨(R u91 Z1598 91),(R Z5495 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2813,Z6517,Z2813,Z2813⟩⟩,⟨⟨Z300,Z3780,(R (R (R Z7420 u16 16) u80 80) u85 85),Z300⟩,⟨Z1164,Z4949,Z1164,Z1164⟩,⟨(R u37 Z1974 37),Z5751,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),Z6830,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4108 u120 120),(R Z7536 u82 82),(R u27 Z522 27)⟩,⟨(R Z1355 u82 82),Z5088,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2352 u48 48),Z6086,(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3193,(R Z6970 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z706,(R Z4300 u120 120),(R Z7821 u108 108),Z706⟩,⟨Z1505,Z5316,Z1505,Z1505⟩,⟨Z2641,(R (R Z6329 u16 16) u80 80),Z2641,Z2641⟩,⟨Z3337,(R Z7084 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3614,Z7291,(R (R Z87 u82 82) u98 98)⟩,⟨Z1040,Z4628,Z1040,Z1040⟩,⟨Z1650,Z5541,Z1650,Z1650⟩,⟨Z2861,Z6680,Z2861,Z2861⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3821,(R (R Z7440 u16 16) u80 80),(R (R u8 Z376 8) u40 40)⟩,⟨(R Z1200 u85 85),Z4983,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2150,(R Z5832 u120 120),Z2150,Z2150⟩,⟨Z3052,Z6901,Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),Z4156,(R Z7567 u85 85),(R Z586 u16 16)⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2404 u48 48),Z6151,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3210,(R Z7016 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z761,(R Z4356 u120 120),Z761,Z761⟩,⟨Z1521,Z5357,Z1521,Z1521⟩,⟨(R Z2670 u36 36),(R (R Z6348 u16 16) u80 80),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3392,Z7127,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7313 u82 82) u108 108),(R u65 Z126 65)⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨(R (R Z1786 u33 33) u36 36),Z5642,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u57 Z2917 57),Z6752,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z462,Z3859,(R (R (R Z7473 u16 16) u80 80) u108 108),Z462⟩,⟨Z1219,(R Z5025 u120 120),Z1219,Z1219⟩,⟨(R Z2220 u108 108),(R Z5902 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3111 57),Z6931,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z628,Z4200,(R Z7619 u85 85),Z628⟩,⟨(R u27 Z1400 27),Z5184,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),(R Z6238 u82 82),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3262,Z7033,Z3262,Z3262⟩⟩,⟨⟨(R u65 Z872 65),Z4414,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1541,Z5403,Z1541,Z1541⟩,⟨(R u37 Z2710 37),(R Z6392 u82 82),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3436,Z7184,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R Z7211 u82 82),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z4498 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1570 27),Z5458,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2784,(R Z6441 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,(R (R (R Z7406 u16 16) u80 80) u82 82),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4918,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5723,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z6793 u82 82) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,Z4058,(R (R Z7498 u82 82) u85 85),Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5067,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6044 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3174,(R Z6956 u82 82),Z3174,Z3174⟩⟩,⟨⟨Z678,Z4256,Z7701,Z678⟩,⟨Z1476,Z5257,Z1476,Z1476⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6307 u16 16) u80 80),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨(R u112 Z3302 112),(R (R Z7070 u16 16) u80 80),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7258 u108 108),(R u1 Z37 1)⟩,⟨Z1013,Z4548,Z1013,Z1013⟩,⟨(R Z1627 u16 16),(R Z5503 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2829,Z6592,Z2829,Z2829⟩⟩,⟨⟨(R u8 Z310 8),Z3793,(R (R Z7425 u16 16) u80 80),(R u8 Z310 8)⟩,⟨Z1180,Z4954,Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z5802,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),Z6838,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4122,(R (R Z7548 u82 82) u108 108),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z5093,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u112 Z2356 112),Z6096,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3198,Z6977,Z3198,Z3198⟩⟩,⟨⟨Z716,Z4314,(R Z7828 u108 108),Z716⟩,⟨Z1509,Z5329,Z1509,Z1509⟩,⟨Z2646,(R (R Z6334 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3352,(R Z7092 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z7295 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1047,(R Z4636 u120 120),Z1047,Z1047⟩,⟨(R Z1656 u80 80),Z5593,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2868,Z6704,Z2868,Z2868⟩⟩,⟨⟨Z406,Z3825,(R (R (R Z7454 u16 16) u80 80) u108 108),Z406⟩,⟨Z1205,Z4993,Z1205,Z1205⟩,⟨(R Z2166 u108 108),(R Z5857 u120 120),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3075,Z6908,Z3075,Z3075⟩⟩,⟨⟨(R Z590 u16 16),Z4172,(R Z7575 u85 85),(R Z590 u16 16)⟩,⟨(R u91 Z1388 91),Z5139,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2412 112),(R (R Z6174 u16 16) u80 80),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3233,(R Z7020 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z766,Z4372,Z766,Z766⟩,⟨Z1529,Z5364,Z1529,Z1529⟩,⟨(R u100 Z2676 100),(R Z6357 u82 82),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7337,Z141⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨(R u100 Z1801 100),(R Z5649 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u121 Z2932 121),Z6762,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z472,Z3863,(R (R Z7477 u16 16) u80 80),Z472⟩,⟨Z1228,Z5030,Z1228,Z1228⟩,⟨Z2227,(R (R Z5970 u16 16) u80 80),Z2227,Z2227⟩,⟨(R u121 Z3136 121),(R (R Z6935 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z640,Z4210,Z7640,Z640⟩,⟨(R u27 Z1404 27),Z5190,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),(R Z6244 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,Z7037,Z3266,Z3266⟩⟩,⟨⟨Z896,Z4424,Z896,Z896⟩,⟨Z1545,(R Z5408 u120 120),Z1545,Z1545⟩,⟨(R u101 Z2734 101),(R Z6406 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3445,(R (R Z7190 u16 16) u80 80),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R Z7218 u85 85),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),Z5463,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6460,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z261 8),Z3752,(R (R (R Z7410 u16 16) u80 80) u82 82),(R u8 Z261 8)⟩,⟨(R Z1147 u82 82),Z4938,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1913 37),(R Z5739 u120 120),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 Z2952 57),(R Z6800 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z507,Z4072,(R Z7507 u82 82),Z507⟩,⟨Z1327,Z5074,Z1327,Z1327⟩,⟨(R u101 Z2320 101),(R Z6052 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3180,(R Z6960 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z688,Z4268,(R Z7779 u108 108),Z688⟩,⟨Z1496,Z5265,Z1496,Z1496⟩,⟨Z2600,(R (R Z6316 u16 16) u80 80),Z2600,Z2600⟩,⟨(R Z3312 u120 120),(R (R Z7076 u16 16) u80 80),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7272 u108 108),(R u1 Z41 1)⟩,⟨Z1022,Z4598,Z1022,Z1022⟩,⟨(R Z1631 u16 16),Z5507,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2845,(R Z6640 u108 108),Z2845,Z2845⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,(R (R Z7430 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1184,Z4960,Z1184,Z1184⟩,⟨Z2112,Z5806,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6870,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4130,(R Z7554 u82 82),(R u91 Z554 91)⟩,⟨(R u27 Z1372 27),Z5100,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u112 Z2367 112),(R (R Z6110 u16 16) u80 80),(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3202,Z6987,Z3202,Z3202⟩⟩,⟨⟨(R Z720 u80 80),Z4322,Z7837,(R Z720 u80 80)⟩,⟨Z1513,Z5337,Z1513,Z1513⟩,⟨Z2651,(R (R Z6338 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3373,(R Z7102 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R Z7301 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1067,Z4676,Z1067,Z1067⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5597,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2877,Z6728,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z424 1),Z3830,(R (R Z7458 u16 16) u80 80),(R u1 Z424 1)⟩,⟨(R u8 Z1209 8),Z5001,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2170,(R Z5863 u120 120),Z2170,Z2170⟩,⟨Z3096,Z6913,Z3096,Z3096⟩⟩,⟨⟨(R Z612 u80 80),Z4182,(R Z7585 u85 85),(R Z612 u80 80)⟩,⟨(R u91 Z1392 91),Z5160,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,(R Z6181 u85 85),Z2420,Z2420⟩,⟨Z3241,Z7024,Z3241,Z3241⟩⟩,⟨⟨(R Z772 u80 80),Z4392,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1533,Z5370,Z1533,Z1533⟩,⟨(R u100 Z2683 100),(R (R Z6374 u82 82) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3413,Z7164,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3670,Z7347,(R Z165 u36 36)⟩,⟨Z1109,(R Z4716 u120 120),Z1109,Z1109⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5661,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 Z2936 121),(R (R (R Z6779 u16 16) u80 80) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z481,Z3873,(R (R Z7481 u16 16) u80 80),Z481⟩,⟨(R Z1249 u120 120),Z5042,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2245 u36 36) u48 48),Z5984,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨(R u121 Z3143 121),(R (R Z6941 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4232,(R Z7669 u108 108),Z647⟩,⟨(R u91 Z1424 91),Z5196,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z6294 u16 16) u80 80) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3273,Z7047,Z3273,Z3273⟩⟩,⟨⟨Z904,Z4448,Z904,Z904⟩,⟨Z1549,(R Z5413 u120 120),Z1549,Z1549⟩,⟨Z2753,(R (R Z6421 u85 85) u108 108),Z2753,Z2753⟩,⟨Z3463,(R (R Z7196 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R (R Z7201 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z936,Z4468,Z936,Z936⟩,⟨(R u27 Z1554 27),Z5431,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2771,(R Z6429 u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u100 Z187 100),Z3726,(R Z7381 u108 108),(R u100 Z187 100)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5696,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2941 121),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z488,Z3881,(R (R Z7486 u16 16) u80 80),Z488⟩,⟨Z1254,(R Z5047 u120 120),Z1254,Z1254⟩,⟨(R u37 Z2284 37),Z6006,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R (R Z6946 u82 82) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z665,Z4242,Z7675,Z665⟩,⟨(R u91 Z1429 91),Z5242,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 Z2560 34),(R (R (R Z6300 u16 16) u80 80) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨(R Z3289 u48 48),(R (R Z7053 u16 16) u80 80),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R Z7226 u85 85),(R u65 Z30 65)⟩,⟨Z1002,Z4532,Z1002,Z1002⟩,⟨(R u91 Z1592 91),Z5482,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,Z6497,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3763,(R (R (R Z7417 u16 16) u80 80) u85 85),(R (R Z296 u72 72) u102 102)⟩,⟨Z1160,Z4946,Z1160,Z1160⟩,⟨(R u37 Z1971 37),(R Z5748 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),(R Z6822 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4100,(R Z7516 u82 82),Z512⟩,⟨Z1349,(R Z5084 u120 120),Z1349,Z1349⟩,⟨Z2348,(R Z6076 u108 108),Z2348,Z2348⟩,⟨Z3187,(R Z6967 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z703,Z4292,(R Z7818 u108 108),Z703⟩,⟨Z1502,(R Z5307 u120 120),Z1502,Z1502⟩,⟨Z2624,(R (R Z6326 u16 16) u80 80),Z2624,Z2624⟩,⟨Z3325,(R (R Z7081 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,Z7281,(R u65 Z62 65)⟩,⟨(R Z1037 u82 82),Z4616,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1643,Z5534,Z1643,Z1643⟩,⟨(R (R Z2856 u103 103) u120 120),Z6668,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z359 8),Z3817,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u8 Z359 8)⟩,⟨(R Z1197 u85 85),Z4970,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2130,Z5816,Z2130,Z2130⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6895,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z574,Z4144,(R Z7564 u82 82),Z574⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2399,(R Z6117 u85 85),Z2399,Z2399⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩,⟨⟨Z739,Z4348,Z7849,Z739⟩,⟨Z1518,(R Z5348 u120 120),Z1518,Z1518⟩,⟨Z2660,(R (R Z6344 u16 16) u80 80),Z2660,Z2660⟩,⟨Z3382,Z7115,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7306 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1098,Z4686,Z1098,Z1098⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z5639 u120 120),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R Z2885 u40 40),Z6742,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3841,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z450 65)⟩,⟨(R u8 Z1215 8),Z5011,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2207,Z5872,Z2207,Z2207⟩,⟨(R Z3103 u108 108),Z6926,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4192,(R (R Z7614 u85 85) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2464 112),(R (R Z6234 u16 16) u80 80),(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3258,Z7030,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z836 1),(R Z4406 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1538,Z5391,Z1538,Z1538⟩,⟨(R Z2695 u120 120),(R Z6386 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3432,Z7176,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3509,(R (R Z7208 u82 82) u108 108),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4490,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1564 27),Z5442,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2777,(R Z6436 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R (R (R Z7402 u16 16) u80 80) u82 82),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1137,Z4912,Z1137,Z1137⟩,⟨(R u101 Z1901 101),Z5706,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z498,Z3886,(R (R Z7490 u82 82) u85 85),Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5054,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6041 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3170,(R Z6953 u82 82),Z3170,Z3170⟩⟩,⟨⟨Z671,Z4250,Z7682,Z671⟩,⟨Z1455,Z5252,Z1455,Z1455⟩,⟨(R Z2588 u98 98),(R (R Z6304 u16 16) u80 80),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u112 Z3296 112),Z7063,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7234,(R u65 Z34 65)⟩,⟨Z1008,Z4542,Z1008,Z1008⟩,⟨Z1603,Z5496,Z1603,Z1603⟩,⟨Z2815,Z6528,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z3784,(R (R (R Z7421 u16 16) u80 80) u85 85),(R u8 Z305 8)⟩,⟨Z1169,Z4950,Z1169,Z1169⟩,⟨(R u57 Z2067 57),Z5752,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),(R Z6832 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4112,(R Z7538 u82 82),(R u27 Z524 27)⟩,⟨Z1356,Z5089,Z1356,Z1356⟩,⟨(R Z2353 u48 48),Z6088,(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3194,Z6971,Z3194,Z3194⟩⟩,⟨⟨Z707,Z4304,(R Z7822 u108 108),Z707⟩,⟨Z1506,Z5321,Z1506,Z1506⟩,⟨Z2642,(R (R Z6330 u16 16) u80 80),Z2642,Z2642⟩,⟨Z3339,(R Z7089 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7292,Z88⟩,⟨(R Z1041 u82 82),Z4632,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1653 u80 80),(R Z5555 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2863,Z6690,Z2863,Z2863⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3822,(R (R Z7441 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1201,Z4985,Z1201,Z1201⟩,⟨Z2162,(R Z5834 u120 120),Z2162,Z2162⟩,⟨Z3069,(R (R Z6902 u16 16) u80 80),Z3069,Z3069⟩⟩,⟨⟨(R Z587 u16 16),Z4160,(R (R Z7571 u85 85) u108 108),(R Z587 u16 16)⟩,⟨(R u91 Z1384 91),Z5132,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2406 u48 48),Z6153,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3211,(R Z7017 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z763,Z4360,Z763,Z763⟩,⟨Z1524,(R Z5359 u120 120),Z1524,Z1524⟩,⟨(R Z2672 u36 36),(R (R Z6349 u82 82) u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3393,Z7139,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7325 u85 85) u108 108),(R u65 Z127 65)⟩,⟨Z1102,(R Z4696 u120 120),Z1102,Z1102⟩,⟨(R (R Z1787 u33 33) u36 36),Z5644,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u57 Z2929 57),Z6753,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z463,Z3860,(R (R Z7474 u16 16) u80 80),Z463⟩,⟨(R u8 Z1220 8),Z5026,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2221 u108 108),Z5938,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z6932 u16 16) u80 80) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z630,Z4204,(R Z7620 u85 85),Z630⟩,⟨(R u27 Z1401 27),(R Z5187 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2490 57),(R Z6240 u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,Z7034,Z3263,Z3263⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4416,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1542,(R Z5404 u120 120),Z1542,Z1542⟩,⟨(R u37 Z2716 37),(R Z6393 u82 82),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3437,Z7186,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7212 u82 82),(R u65 Z20 65)⟩,⟨(R u91 Z973 91),(R Z4500 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1571 27),(R Z5460 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2786,(R Z6444 u85 85),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3747,(R (R (R Z7407 u16 16) u80 80) u82 82),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4919,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5724,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u57 Z2949 57),(R Z6794 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z502,Z4060,(R (R Z7499 u82 82) u85 85),Z502⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5069 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6046 u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3175,(R Z6957 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z679,Z4258,(R Z7716 u108 108),Z679⟩,⟨Z1483,Z5262,Z1483,Z1483⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6308 u16 16) u80 80),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3303,(R (R Z7071 u16 16) u80 80),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,Z7259,(R u1 Z38 1)⟩,⟨Z1014,Z4550,Z1014,Z1014⟩,⟨Z1628,(R Z5504 u120 120),Z1628,Z1628⟩,⟨Z2830,Z6600,Z2830,Z2830⟩⟩,⟨⟨Z326,Z3794,(R (R (R Z7427 u16 16) u80 80) u108 108),Z326⟩,⟨Z1181,Z4955,Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R Z5803 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2981 121),Z6850,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4124,(R (R Z7549 u82 82) u108 108),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z5096,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u112 Z2358 112),Z6100,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3199,Z6978,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4316,(R Z7830 u108 108),Z717⟩,⟨Z1510,Z5331,Z1510,Z1510⟩,⟨Z2647,(R (R Z6335 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3357,(R Z7095 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R Z7296 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1063,Z4640,Z1063,Z1063⟩,⟨(R Z1657 u80 80),(R Z5594 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2870,Z6706,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),Z3826,(R (R Z7455 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1206,Z4996,Z1206,Z1206⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5858 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3076,(R Z6910 u108 108),Z3076,Z3076⟩⟩,⟨⟨(R Z591 u16 16),(R Z4176 u120 120),(R Z7579 u85 85),(R Z591 u16 16)⟩,⟨(R u91 Z1389 91),(R Z5144 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2414 112),(R (R Z6176 u16 16) u80 80),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3234,(R Z7021 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z768,Z4376,Z768,Z768⟩,⟨Z1530,Z5365,Z1530,Z1530⟩,⟨Z2677,(R Z6358 u82 82),Z2677,Z2677⟩,⟨Z3399,Z7160,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3665,Z7338,(R u8 Z147 8)⟩,⟨Z1106,(R Z4710 u120 120),Z1106,Z1106⟩,⟨(R Z1817 u103 103),Z5651,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2933 121),(R (R Z6764 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z475,Z3864,(R (R Z7478 u16 16) u80 80),Z475⟩,⟨Z1229,(R Z5032 u120 120),Z1229,Z1229⟩,⟨Z2233,(R (R Z5971 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u121 Z3137 121),(R (R Z6937 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z642,Z4212,(R Z7653 u108 108),Z642⟩,⟨(R u91 Z1421 91),Z5191,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),Z6248,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,(R (R Z7038 u16 16) u80 80),Z3268,Z3268⟩⟩,⟨⟨Z897,Z4428,Z897,Z897⟩,⟨Z1546,Z5409,Z1546,Z1546⟩,⟨(R u101 Z2738 101),(R Z6413 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3446,(R (R Z7191 u16 16) u80 80),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R (R Z7220 u85 85) u108 108),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1585 91),Z5473,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6468 u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z262 8),Z3753,(R (R (R Z7411 u16 16) u80 80) u85 85),(R u8 Z262 8)⟩,⟨Z1148,Z4939,Z1148,Z1148⟩,⟨(R u37 Z1914 37),Z5740,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 Z2953 57),(R Z6806 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z508,Z4076,(R Z7509 u82 82),Z508⟩,⟨Z1329,Z5077,Z1329,Z1329⟩,⟨(R u101 Z2322 101),Z6060,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,(R Z6962 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z689,Z4272,Z7783,Z689⟩,⟨(R Z1498 u85 85),Z5267,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2604,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2604,Z2604⟩,⟨Z3317,(R (R Z7077 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3579,(R Z7274 u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1032,Z4600,Z1032,Z1032⟩,⟨(R Z1632 u16 16),Z5508,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2847,(R Z6648 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3811,(R (R Z7431 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1193,(R Z4962 u120 120),Z1193,Z1193⟩,⟨Z2117,(R Z5807 u120 120),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6872,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4132,(R Z7555 u82 82),(R u91 Z555 91)⟩,⟨(R u27 Z1374 27),Z5101,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u112 Z2368 112),(R (R Z6111 u16 16) u80 80),(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3203,Z6988,Z3203,Z3203⟩⟩,⟨⟨(R Z721 u80 80),Z4328,Z7838,(R Z721 u80 80)⟩,⟨Z1514,Z5338,Z1514,Z1514⟩,⟨Z2652,(R (R Z6339 u16 16) u80 80),Z2652,Z2652⟩,⟨Z3375,(R Z7111 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R (R Z7302 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1068,(R Z4678 u120 120),Z1068,Z1068⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5599,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2880 u40 40),(R (R Z6733 u16 16) u80 80),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z429,Z3832,(R (R Z7459 u16 16) u80 80),Z429⟩,⟨Z1210,Z5003,Z1210,Z1210⟩,⟨Z2172,(R Z5865 u120 120),Z2172,Z2172⟩,⟨(R Z3099 u108 108),Z6914,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4184,(R Z7586 u85 85),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5162,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,(R Z6206 u108 108),Z2421,Z2421⟩,⟨Z3245,Z7025,Z3245,Z3245⟩⟩,⟨⟨(R Z773 u80 80),Z4398,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨(R u100 Z2687 100),(R (R Z6376 u82 82) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3415,Z7167,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3697,Z7351,(R u100 Z176 100)⟩,⟨Z1110,(R Z4720 u120 120),Z1110,Z1110⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5674,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z6780 u16 16) u80 80) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z483,Z3874,(R (R Z7482 u16 16) u80 80),Z483⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5043 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2248 u36 36) u48 48),Z5985,(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨(R u121 Z3144 121),(R (R Z6942 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4234,(R Z7670 u108 108),Z648⟩,⟨(R u91 Z1425 91),Z5222,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,(R (R (R Z6296 u16 16) u80 80) u82 82),Z2541,Z2541⟩,⟨Z3275,Z7048,Z3275,Z3275⟩⟩,⟨⟨Z905,Z4452,Z905,Z905⟩,⟨Z1550,(R Z5414 u120 120),Z1550,Z1550⟩,⟨Z2755,(R (R Z6422 u85 85) u108 108),Z2755,Z2755⟩,⟨Z3465,(R (R Z7197 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R (R Z7202 u82 82) u85 85),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4472,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1558 27),Z5432,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2774,(R Z6432 u85 85),Z2774,Z2774⟩⟩,⟨⟨(R Z188 u72 72),Z3727,(R (R (R (R Z7398 u16 16) u80 80) u82 82) u85 85),(R Z188 u72 72)⟩,⟨Z1115,Z4732,Z1115,Z1115⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5697,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u121 Z2942 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z489,Z3882,(R (R Z7487 u16 16) u80 80),Z489⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5048,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),Z6014,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,(R Z6947 u82 82),Z3160,Z3160⟩⟩,⟨⟨Z666,Z4244,Z7676,Z666⟩,⟨(R u91 Z1430 91),Z5244,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2563,(R (R Z6301 u16 16) u80 80),Z2563,Z2563⟩,⟨Z3291,Z7056,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7231 u108 108),(R u65 Z31 65)⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨(R u91 Z1596 91),Z5485,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2807,Z6509,Z2807,Z2807⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3775,(R (R (R Z7418 u16 16) u80 80) u85 85),(R (R Z297 u72 72) u102 102)⟩,⟨Z1161,Z4947,Z1161,Z1161⟩,⟨(R u37 Z1972 37),(R Z5749 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2974 121),Z6823,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4104,(R Z7520 u82 82),(R u27 Z515 27)⟩,⟨Z1352,Z5085,Z1352,Z1352⟩,⟨(R Z2350 u48 48),Z6078,(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨Z3188,(R Z6968 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z704,Z4296,(R Z7819 u108 108),Z704⟩,⟨Z1503,Z5310,Z1503,Z1503⟩,⟨Z2632,(R (R Z6327 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3326,(R (R Z7082 u82 82) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,Z7282,(R u65 Z63 65)⟩,⟨(R Z1038 u82 82),Z4620,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1645,(R Z5538 u120 120),Z1645,Z1645⟩,⟨(R (R Z2857 u103 103) u120 120),Z6672,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z365 8),Z3818,(R (R Z7438 u16 16) u80 80),(R u8 Z365 8)⟩,⟨(R Z1198 u85 85),Z4980,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z2132 34),(R Z5828 u120 120),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6897,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z580,Z4146,(R Z7565 u82 82),Z580⟩,⟨(R u91 Z1381 91),Z5116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z6118 u85 85),Z2401,Z2401⟩,⟨Z3208,Z7005,Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),Z4352,Z7850,(R Z747 u16 16)⟩,⟨Z1519,Z5350,Z1519,Z1519⟩,⟨Z2662,(R (R Z6345 u16 16) u80 80),Z2662,Z2662⟩,⟨Z3384,Z7116,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7308 u82 82),(R u65 Z118 65)⟩,⟨Z1099,Z4688,Z1099,Z1099⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5640,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u57 Z2915 57),Z6746,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z455,Z3854,(R (R (R Z7471 u16 16) u80 80) u108 108),Z455⟩,⟨(R u8 Z1217 8),Z5021,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2217 u108 108),(R (R Z5894 u16 16) u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3105,Z6927,Z3105,Z3105⟩⟩,⟨⟨Z621,Z4194,(R (R Z7615 u85 85) u108 108),Z621⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z6235 u16 16) u80 80),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3259,Z7031,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z842 1),(R Z4408 u120 120),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1539,Z5392,Z1539,Z1539⟩,⟨Z2700,(R Z6388 u82 82),Z2700,Z2700⟩,⟨Z3433,Z7177,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R Z7209 u82 82),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4492,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1565 27),Z5443,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2778,(R Z6438 u85 85),Z2778,Z2778⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R (R (R (R Z7404 u16 16) u80 80) u82 82) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1141,Z4915,Z1141,Z1141⟩,⟨(R u101 Z1902 101),Z5719,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R (R Z6791 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z499,Z3891,(R (R (R Z7494 u82 82) u85 85) u108 108),Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5055,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6042 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3172,(R Z6954 u82 82),Z3172,Z3172⟩⟩,⟨⟨Z676,Z4252,Z7683,Z676⟩,⟨Z1469,(R Z5254 u120 120),Z1469,Z1469⟩,⟨(R Z2589 u82 82),(R (R Z6305 u16 16) u80 80),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3297,(R (R (R Z7068 u16 16) u80 80) u82 82),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7242,Z35⟩,⟨Z1011,Z4544,Z1011,Z1011⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨Z2824,Z6578,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z306 8),Z3786,(R (R (R Z7422 u16 16) u80 80) u85 85),(R u8 Z306 8)⟩,⟨Z1170,Z4951,Z1170,Z1170⟩,⟨(R Z2086 u33 33),Z5790,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2978 121),Z6835,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R (R Z7546 u82 82) u108 108),(R u27 Z531 27)⟩,⟨(R Z1357 u82 82),Z5090,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2354,Z6090,Z2354,Z2354⟩,⟨Z3195,Z6973,Z3195,Z3195⟩⟩,⟨⟨Z714,Z4308,(R Z7824 u108 108),Z714⟩,⟨Z1507,(R Z5323 u120 120),Z1507,Z1507⟩,⟨Z2644,(R (R Z6332 u16 16) u80 80),Z2644,Z2644⟩,⟨Z3341,(R Z7090 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R (R (R Z7293 u16 16) u80 80) u82 82),(R u1 Z89 1)⟩,⟨Z1044,(R Z4633 u120 120),Z1044,Z1044⟩,⟨Z1654,Z5575,Z1654,Z1654⟩,⟨Z2864,Z6692,Z2864,Z2864⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3823,(R (R Z7442 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1202,(R Z4987 u120 120),Z1202,Z1202⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5853 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3073,(R Z6904 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R Z588 u16 16),Z4166,(R Z7572 u85 85),(R Z588 u16 16)⟩,⟨(R u91 Z1385 91),(R Z5134 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2407 u48 48),Z6154,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3219,(R Z7018 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z764,Z4364,Z764,Z764⟩,⟨Z1527,Z5360,Z1527,Z1527⟩,⟨(R Z2673 u36 36),(R (R Z6350 u82 82) u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3394,(R Z7152 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7334,(R u65 Z129 65)⟩,⟨Z1103,Z4700,Z1103,Z1103⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5647 u120 120),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2930 121),Z6758,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z465,Z3861,(R (R Z7475 u16 16) u80 80),Z465⟩,⟨(R u8 Z1221 8),Z5027,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u57 Z3118 57),(R (R (R Z6933 u16 16) u80 80) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z637,Z4206,(R Z7623 u85 85),Z637⟩,⟨(R u27 Z1402 27),(R Z5188 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2499 57),(R Z6241 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7035,Z3264,Z3264⟩⟩,⟨⟨Z892,Z4418,Z892,Z892⟩,⟨Z1543,Z5405,Z1543,Z1543⟩,⟨(R u101 Z2729 101),(R Z6401 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3441,(R (R (R Z7188 u16 16) u80 80) u82 82),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7213 u82 82),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z4502,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1572 27),Z5461,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2788,(R Z6445 u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,(R (R (R Z7408 u16 16) u80 80) u82 82),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z4921,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 (R u34 Z1911 34) 37),(R Z5728 u120 120),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u57 Z2950 57),(R Z6795 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z504,Z4064,(R (R Z7505 u82 82) u108 108),Z504⟩,⟨Z1307,Z5070,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z6048 u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3176,(R Z6958 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z680,Z4260,Z7728,Z680⟩,⟨(R Z1494 u85 85),Z5263,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6313 u16 16) u80 80),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u112 Z3306 112),(R (R Z7073 u16 16) u80 80),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3572,Z7262,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1015,Z4552,Z1015,Z1015⟩,⟨(R Z1629 u16 16),(R Z5505 u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2832,(R Z6630 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z343,Z3799,(R (R Z7428 u16 16) u80 80),Z343⟩,⟨Z1182,Z4957,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5804,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2982 121),Z6853,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4126,(R (R Z7550 u82 82) u108 108),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),(R Z5098 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u112 Z2359 112),Z6102,(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3200,Z6979,Z3200,Z3200⟩⟩,⟨⟨(R Z718 u80 80),Z4318,(R Z7831 u108 108),(R Z718 u80 80)⟩,⟨Z1511,Z5334,Z1511,Z1511⟩,⟨Z2648,(R (R Z6336 u16 16) u80 80),Z2648,Z2648⟩,⟨Z3359,(R Z7096 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R (R Z7298 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1065,Z4644,Z1065,Z1065⟩,⟨(R Z1658 u80 80),Z5595,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2872,Z6708,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R (R Z7456 u16 16) u80 80),(R u1 Z411 1)⟩,⟨(R u8 Z1207 8),(R Z4998 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2168 u98 98),(R Z5859 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3089,Z6911,Z3089,Z3089⟩⟩,⟨⟨Z593,Z4178,(R (R Z7581 u85 85) u108 108),Z593⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2415 112),(R Z6178 u82 82),(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3236,Z7022,Z3236,Z3236⟩⟩,⟨⟨Z770,Z4380,Z770,Z770⟩,⟨Z1531,Z5367,Z1531,Z1531⟩,⟨(R u100 Z2681 100),(R Z6366 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3403,Z7161,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z149,Z3666,Z7340,Z149⟩,⟨Z1107,(R Z4712 u120 120),Z1107,Z1107⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5659 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 Z2934 121),(R Z6772 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z478,Z3866,(R (R Z7479 u16 16) u80 80),Z478⟩,⟨Z1232,Z5034,Z1232,Z1232⟩,⟨Z2239,(R (R Z5972 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u121 Z3138 121),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z643,Z4220,Z7654,Z643⟩,⟨(R u91 Z1422 91),Z5192,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),Z6249,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,Z7041,Z3269,Z3269⟩⟩,⟨⟨Z898,Z4440,Z898,Z898⟩,⟨Z1547,Z5410,Z1547,Z1547⟩,⟨(R u101 Z2740 101),(R Z6414 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3447,(R (R Z7193 u16 16) u80 80),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R Z7221 u85 85),(R u65 Z27 65)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨(R u91 Z1586 91),Z5478,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6472,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z272,Z3754,(R (R (R Z7412 u16 16) u80 80) u85 85),Z272⟩,⟨Z1151,Z4941,Z1151,Z1151⟩,⟨(R u37 Z1915 37),Z5741,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2954 57),(R Z6807 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z509,Z4080,(R Z7510 u82 82),Z509⟩,⟨Z1330,Z5079,Z1330,Z1330⟩,⟨Z2325,Z6066,Z2325,Z2325⟩,⟨Z3182,(R (R Z6964 u85 85) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z690,Z4280,Z7784,Z690⟩,⟨(R Z1499 u85 85),Z5279,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2613,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2613,Z2613⟩,⟨Z3319,(R (R Z7078 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7275 u108 108),(R u1 Z43 1)⟩,⟨Z1033,Z4604,Z1033,Z1033⟩,⟨Z1634,Z5518,Z1634,Z1634⟩,⟨Z2850,(R Z6652 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z352 u103 103),Z3813,(R (R Z7432 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1194,Z4963,Z1194,Z1194⟩,⟨Z2118,(R Z5811 u120 120),Z2118,Z2118⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6884,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4136,(R Z7558 u82 82),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5103,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2371 112),(R (R Z6112 u16 16) u80 80),(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3204,Z6990,Z3204,Z3204⟩⟩,⟨⟨(R Z723 u80 80),Z4336,Z7839,(R Z723 u80 80)⟩,⟨Z1515,Z5339,Z1515,Z1515⟩,⟨Z2654,(R (R Z6340 u16 16) u80 80),Z2654,Z2654⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z7303 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1095,(R Z4680 u120 120),Z1095,Z1095⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),Z5602,(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨Z2881,(R Z6734 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z434 65),Z3833,(R (R Z7460 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u8 Z1211 8),Z5006,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2175,(R Z5869 u120 120),Z2175,Z2175⟩,⟨Z3100,(R (R Z6917 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4186,(R (R Z7598 u85 85) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2424,Z6210,Z2424,Z2424⟩,⟨Z3246,Z7027,Z3246,Z3246⟩⟩,⟨⟨(R Z774 u80 80),Z4400,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨Z2688,(R Z6378 u82 82),Z2688,Z2688⟩,⟨Z3417,Z7168,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3701,(R Z7377 u108 108),(R u100 Z177 100)⟩,⟨Z1111,Z4722,Z1111,Z1111⟩,⟨(R u37 Z1873 37),Z5693,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u121 Z2938 121),(R (R Z6781 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,Z3875,(R (R Z7483 u16 16) u80 80),Z484⟩,⟨(R (R Z1251 u72 72) u120 120),Z5044,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2249 u36 36) u48 48),Z5986,(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨(R u121 Z3149 121),(R (R Z6943 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z656,Z4236,(R Z7671 u108 108),Z656⟩,⟨(R u91 Z1426 91),Z5223,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u34 Z2553 34),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3277,Z7049,Z3277,Z3277⟩⟩,⟨⟨Z906,(R Z4456 u120 120),Z906,Z906⟩,⟨Z1551,Z5418,Z1551,Z1551⟩,⟨Z2764,(R Z6425 u85 85),Z2764,Z2764⟩,⟨Z3488,(R (R Z7198 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7203 u82 82),(R u1 Z8 1)⟩,⟨(R u27 Z945 27),Z4480,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1559 27),Z5434,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2775,(R Z6433 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z194,Z3729,(R (R (R Z7399 u16 16) u80 80) u82 82),Z194⟩,⟨Z1135,Z4906,Z1135,Z1135⟩,⟨(R u101 Z1898 101),(R Z5702 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z496,Z3883,(R (R Z7488 u16 16) u80 80),Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5051 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z6016,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3166,(R Z6950 u82 82),Z3166,Z3166⟩⟩,⟨⟨Z669,Z4246,Z7678,Z669⟩,⟨Z1446,Z5246,Z1446,Z1446⟩,⟨Z2568,(R (R Z6302 u16 16) u80 80),Z2568,Z2568⟩,⟨(R u112 Z3293 112),(R Z7061 u108 108),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7232,(R u65 Z32 65)⟩,⟨Z1004,(R Z4538 u120 120),Z1004,Z1004⟩,⟨(R u91 Z1597 91),Z5487,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2811,Z6512,Z2811,Z2811⟩⟩,⟨⟨(R Z298 u102 102),Z3776,(R (R (R Z7419 u16 16) u80 80) u85 85),(R Z298 u102 102)⟩,⟨Z1162,(R Z4948 u120 120),Z1162,Z1162⟩,⟨(R u37 Z1973 37),Z5750,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),Z6825,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4106 u120 120),(R (R Z7532 u82 82) u108 108),(R u27 Z518 27)⟩,⟨(R Z1354 u82 82),Z5086,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2351 u48 48),Z6080,(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨Z3192,(R Z6969 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z705,(R Z4298 u120 120),(R Z7820 u108 108),Z705⟩,⟨Z1504,Z5313,Z1504,Z1504⟩,⟨Z2633,(R (R Z6328 u16 16) u80 80),Z2633,Z2633⟩,⟨Z3327,(R Z7083 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7289,(R u65 Z66 65)⟩,⟨(R Z1039 u82 82),Z4626,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1647,Z5539,Z1647,Z1647⟩,⟨Z2860,Z6674,Z2860,Z2860⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3820,(R (R Z7439 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1199,Z4982,Z1199,Z1199⟩,⟨(R u34 Z2135 34),Z5829,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6898,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z585,Z4148,(R Z7566 u82 82),Z585⟩,⟨(R u91 Z1382 91),Z5125,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2403 u48 48),(R Z6142 u108 108),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3209,Z7008,Z3209,Z3209⟩⟩,⟨⟨(R Z749 u16 16),(R Z4354 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1520,Z5352,Z1520,Z1520⟩,⟨Z2665,(R (R Z6346 u16 16) u80 80),Z2665,Z2665⟩,⟨Z3390,(R Z7121 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R Z7309 u82 82),(R u65 Z125 65)⟩,⟨Z1100,Z4690,Z1100,Z1100⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R u57 Z2916 57),(R (R Z6749 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z459,Z3858,(R (R (R Z7472 u16 16) u80 80) u108 108),Z459⟩,⟨(R u8 Z1218 8),Z5023,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2219 u108 108),(R Z5898 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3106 57),Z6928,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z624,Z4196,(R (R Z7616 u85 85) u108 108),Z624⟩,⟨(R u27 Z1399 27),(R Z5183 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R Z6236 u16 16) u80 80),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3260,Z7032,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z849 1),Z4412,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1540,Z5396,Z1540,Z1540⟩,⟨(R u37 Z2703 37),(R Z6390 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3434,Z7182,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3512,(R Z7210 u82 82),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z970 91),Z4496,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1566 27),Z5452,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2779,(R Z6440 u85 85),Z2779,Z2779⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3745,(R (R (R Z7405 u16 16) u80 80) u82 82),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4917 u120 120),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),(R Z5721 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R (R Z6792 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,Z4054,(R (R Z7495 u82 82) u85 85),Z500⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5062,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6043 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3173,(R Z6955 u82 82),Z3173,Z3173⟩⟩,⟨⟨Z677,Z4254,Z7685,Z677⟩,⟨Z1470,Z5255,Z1470,Z1470⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6306 u16 16) u80 80),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨(R u112 Z3300 112),(R (R (R Z7069 u16 16) u80 80) u85 85),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7246,(R u1 Z36 1)⟩,⟨Z1012,Z4546,Z1012,Z1012⟩,⟨Z1621,Z5498,Z1621,Z1621⟩,⟨Z2827,Z6590,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z308 8),Z3787,(R (R Z7423 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1173,Z4953,Z1173,Z1173⟩,⟨(R u121 Z2093 121),(R Z5792 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),Z6837,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R (R Z7547 u82 82) u108 108),(R u91 Z541 91)⟩,⟨(R Z1358 u82 82),Z5091,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2355 u48 48),Z6094,(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨Z3197,(R Z6975 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z715,Z4312,(R Z7827 u108 108),Z715⟩,⟨Z1508,Z5328,Z1508,Z1508⟩,⟨Z2645,(R (R Z6333 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3351,(R Z7091 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R (R (R Z7294 u16 16) u80 80) u85 85),(R u1 Z90 1)⟩,⟨Z1046,(R Z4634 u120 120),Z1046,Z1046⟩,⟨(R Z1655 u80 80),Z5587,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2866,Z6693,Z2866,Z2866⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3824,(R (R Z7443 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u8 Z1204 8),Z4989,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5854,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3074,Z6906,Z3074,Z3074⟩⟩,⟨⟨Z589,Z4168,(R Z7574 u85 85),Z589⟩,⟨(R u91 Z1387 91),Z5136,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2411 112),(R (R Z6173 u16 16) u80 80),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3220,(R Z7019 u108 108),Z3220,Z3220⟩⟩,⟨⟨Z765,Z4368,Z765,Z765⟩,⟨Z1528,Z5361,Z1528,Z1528⟩,⟨Z2675,(R Z6353 u82 82),Z2675,Z2675⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z7336 u108 108),Z139⟩,⟨Z1104,Z4704,Z1104,Z1104⟩,⟨(R u100 Z1799 100),(R Z5648 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2931 121),Z6761,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z471,Z3862,(R (R Z7476 u16 16) u80 80),Z471⟩,⟨Z1223,Z5028,Z1223,Z1223⟩,⟨Z2226,(R (R Z5969 u16 16) u80 80),Z2226,Z2226⟩,⟨(R u121 Z3132 121),(R (R Z6934 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z639,Z4208,(R Z7629 u85 85),Z639⟩,⟨(R u27 Z1403 27),(R Z5189 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),(R Z6242 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7036,Z3265,Z3265⟩⟩,⟨⟨Z894,Z4420,Z894,Z894⟩,⟨Z1544,Z5406,Z1544,Z1544⟩,⟨(R u101 Z2732 101),(R Z6405 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3443,(R (R (R Z7189 u16 16) u80 80) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7214 u82 82),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1580 91),Z5462,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,(R Z6448 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z247,Z3750,(R (R (R Z7409 u16 16) u80 80) u82 82),Z247⟩,⟨(R (R Z1146 u82 82) u85 85),Z4928,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 (R u34 Z1912 34) 37),Z5738,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R u57 Z2951 57),(R (R Z6799 u82 82) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z506,Z4068,(R Z7506 u82 82),Z506⟩,⟨Z1324,Z5073,Z1324,Z1324⟩,⟨(R u101 Z2317 101),(R Z6050 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3178,(R Z6959 u85 85),Z3178,Z3178⟩⟩,⟨⟨Z681,Z4264,Z7729,Z681⟩,⟨(R Z1495 u85 85),(R Z5264 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2594,(R (R Z6314 u16 16) u80 80),Z2594,Z2594⟩,⟨(R u112 Z3309 112),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7264,(R u1 Z40 1)⟩,⟨Z1021,Z4592,Z1021,Z1021⟩,⟨(R Z1630 u16 16),Z5506,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2843,(R Z6638 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3800,(R (R Z7429 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1183,Z4958,Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z5805,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2998,(R Z6863 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R (R Z7551 u82 82) u108 108),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z5099,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2361,(R (R Z6109 u16 16) u80 80),Z2361,Z2361⟩,⟨Z3201,Z6986,Z3201,Z3201⟩⟩,⟨⟨(R Z719 u80 80),Z4320,Z7834,(R Z719 u80 80)⟩,⟨Z1512,(R Z5336 u120 120),Z1512,Z1512⟩,⟨Z2649,(R (R Z6337 u16 16) u80 80),Z2649,Z2649⟩,⟨Z3372,(R (R Z7100 u85 85) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z100 1)⟩,⟨Z1066,Z4648,Z1066,Z1066⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2874,(R (R Z6716 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z417 1),Z3829,(R (R Z7457 u16 16) u80 80),(R u1 Z417 1)⟩,⟨Z1208,Z5000,Z1208,Z1208⟩,⟨(R (R Z2169 u98 98) u108 108),Z5860,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3093,Z6912,Z3093,Z3093⟩⟩,⟨⟨Z605,Z4180,(R Z7584 u85 85),Z605⟩,⟨(R u91 Z1391 91),Z5157,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2418 112),(R Z6180 u82 82),(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3239,Z7023,Z3239,Z3239⟩⟩,⟨⟨(R Z771 u80 80),Z4388,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1532,(R Z5369 u120 120),Z1532,Z1532⟩,⟨Z2682,(R Z6368 u82 82),Z2682,Z2682⟩,⟨Z3412,Z7163,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3668,Z7341,(R u8 Z158 8)⟩,⟨Z1108,(R Z4714 u120 120),Z1108,Z1108⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5660,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2935 121),Z6774,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z480,Z3868,(R (R Z7480 u16 16) u80 80),Z480⟩,⟨Z1238,Z5035,Z1238,Z1238⟩,⟨(R (R Z2244 u36 36) u48 48),Z5981,(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨(R u121 Z3142 121),(R (R Z6940 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z645,Z4230,(R Z7667 u108 108),Z645⟩,⟨(R u91 Z1423 91),Z5194,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6293 u16 16) u80 80) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7044,Z3271,Z3271⟩⟩,⟨⟨Z901,Z4446,Z901,Z901⟩,⟨Z1548,(R Z5412 u120 120),Z1548,Z1548⟩,⟨(R Z2748 u85 85),(R Z6416 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3449,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7223 u85 85),(R u65 Z28 65)⟩,⟨Z992,Z4524,Z992,Z992⟩,⟨(R u91 Z1590 91),Z5479,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2804 u102 102),Z6477,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3755,(R (R (R Z7414 u16 16) u80 80) u85 85),(R Z294 u72 72)⟩,⟨Z1152,Z4943,Z1152,Z1152⟩,⟨(R u37 Z1969 37),Z5744,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2955 57),(R (R Z6811 u85 85) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z510,Z4092,(R Z7513 u82 82),Z510⟩,⟨Z1331,Z5082,Z1331,Z1331⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨Z3184,(R Z6965 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z691,Z4284,Z7791,Z691⟩,⟨Z1500,(R Z5299 u120 120),Z1500,Z1500⟩,⟨Z2616,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2616,Z2616⟩,⟨Z3321,(R (R Z7079 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3591,(R Z7277 u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1034,(R Z4608 u120 120),Z1034,Z1034⟩,⟨Z1636,Z5521,Z1636,Z1636⟩,⟨(R (R Z2853 u103 103) u120 120),Z6654,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3814,(R (R Z7433 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R Z1195 u85 85),Z4964,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u34 Z2128 34),(R Z5812 u120 120),(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6885,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z560,Z4140,(R Z7562 u82 82),Z560⟩,⟨(R u91 Z1378 91),Z5109,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u102 102),(R Z6113 u82 82),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3205,Z6991,Z3205,Z3205⟩⟩,⟨⟨Z724,Z4340,Z7840,Z724⟩,⟨Z1516,Z5341,Z1516,Z1516⟩,⟨Z2656,(R (R Z6341 u16 16) u80 80),Z2656,Z2656⟩,⟨Z3378,Z7113,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7304 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1096,Z4682,Z1096,Z1096⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z5604 u120 120),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R Z2883 u40 40),(R Z6735 u85 85),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3835,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z437 65)⟩,⟨(R u8 Z1213 8),(R Z5008 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2179,(R Z5870 u120 120),Z2179,Z2179⟩,⟨(R Z3101 u108 108),Z6920,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),Z4188,(R (R Z7612 u85 85) u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),Z5164,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2434 u103 103),Z6218,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3247,Z7028,Z3247,Z3247⟩⟩,⟨⟨(R Z775 u80 80),Z4402,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,Z5384,Z1536,Z1536⟩,⟨(R u100 Z2689 100),(R Z6380 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3418,(R (R Z7173 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3716,(R Z7379 u108 108),(R u100 Z182 100)⟩,⟨Z1112,Z4724,Z1112,Z1112⟩,⟨(R u37 Z1875 37),(R Z5694 u120 120),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2939 121),(R (R Z6782 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z3879,(R (R Z7484 u16 16) u80 80),Z485⟩,⟨(R (R Z1252 u72 72) u120 120),Z5045,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2276,Z5988,Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R (R Z6944 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z657,(R Z4238 u120 120),Z7673,Z657⟩,⟨(R u91 Z1427 91),Z5224,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2554,(R (R (R Z6298 u16 16) u80 80) u85 85),Z2554,Z2554⟩,⟨Z3279,Z7051,Z3279,Z3279⟩⟩,⟨⟨Z908,Z4460,Z908,Z908⟩,⟨Z1552,Z5420,Z1552,Z1552⟩,⟨Z2766,(R Z6426 u85 85),Z2766,Z2766⟩,⟨Z3489,(R (R Z7199 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41521 ok41521)
