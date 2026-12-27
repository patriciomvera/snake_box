import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 1044916484390387732) (lf 155653)) (node (lf 15235063971) (lf 1008913531800387648) (lf 8191345269503022563398) (lf 15235063971)) (node (lf 106115691421873) (lf 9298185932829023305780) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841))) (node (node (lf 5436219407) (lf 3260747) (lf 8191093047033168429088) (lf 5436219407)) (node (lf 59926672416805) (lf 8412471988117571960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 846775145632071692) (lf 1925315) (lf 1925315)) (node (lf 16040911023) (lf 891789696731480076) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437673631771) (lf 3219847) (lf 8707709969688055742500) (lf 32437673631771)) (node (lf 101716973625493) (lf 9297915704756752678942) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1112511164086730778) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 8559982882616152113166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454295) (lf 864783491928686632) (lf 990895278289092668) (lf 18144022454295)) (node (lf 35738222026781) (lf 9150620980841263448104) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 12013142084) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 6936696432321592819738) (lf 2483200005)) (node (lf 125906229469349) (lf 1008922877850550356) (lf 17180917840) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 7822320312737077985344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257865) (lf 6493947545257412608012) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 3539287) (lf 8560136014899087638560) (lf 46731190542357)) (node (lf 11879702695) (lf 1134992876326191132) (lf 11879702695) (lf 11879702695)) (node (lf 129757137707148) (lf 1071955127001006092) (lf 129757137707148) (lf 129757137707148)) (node (lf 1153052362330144944) (lf 9445624755439914237964) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 18143888236565) (lf 878300893584719896) (lf 999889283538616356) (lf 18143888236565)) (node (lf 1515671) (lf 9298113863140357341214) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 1112511164489383968) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 6936714440123032567822) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 107214463729708) (lf 122058407919676) (lf 122608365609119)) (node (lf 68723570810909) (lf 864793387331960876) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 1112516664597741638) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841345) (lf 6493947549655459119124) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13490266265) (lf 3424565) (lf 846761396904886298) (lf 13490266265)) (node (lf 15503581351) (lf 1144037463741677664) (lf 140752253354076) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 9298167936022699835476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 8191075021639542636556) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733705035423890) (lf 3391845) (lf 9445624766435030515744) (lf 810733705035423890)) (node (lf 8781505959783715618958) (lf 9371783744745506291740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 990890333842407438) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 878307490923020316) (lf 846773491532791856) (lf 33537050976269)) (node (lf 4362543145) (lf 9150368779262130241576) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 16577232932) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8560081961807954444302) (lf 2072701) (lf 2072701))) (node (node (lf 2214846489) (lf 900827139535339566) (lf 122052099571780) (lf 2214846489)) (node (lf 1135011022429913244) (lf 1008922871206674476) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162274341) (lf 140754065293392) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249067233) (lf 8191075026037589147668) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13691486349) (lf 3375425) (lf 1153006175592775706) (lf 13691486349)) (node (lf 11879653541) (lf 6862900449926877265948) (lf 11879653541) (lf 11879653541)) (node (lf 15570903238) (lf 9298276031209849946212) (lf 15570903238) (lf 15570903238)) (node (lf 13429720636300764741676) (lf 6936768482219049484300) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429708439) (lf 3162479) (lf 8781641058972081029152) (lf 14429708439)) (node (lf 12953460905) (lf 9371909845535072895004) (lf 12953460905) (lf 12953460905)) (node (lf 12544200348022960848916) (lf 135799618797588) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566565) (lf 666610815545278478) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521223348365) (lf 878307491057238046) (lf 1044931877553176624) (lf 88521223348365)) (node (lf 1531963) (lf 9371783751342576058408) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 990890336124108848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 1152999578522910734) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954589) (lf 1116999922052169780) (lf 1153043558988234820) (lf 123705863954589)) (node (lf 12819325103) (lf 9150422825756193669166) (lf 12819325103) (lf 12819325103)) (node (lf 1099005867797004452) (lf 1153057310265835630) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3514795) (lf 8117414150532183326740) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3522841) (lf 120956211920916) (lf 548883)) (node (lf 1351717) (lf 1135014321366990912) (lf 9445723866517553774662) (lf 1351717)) (node (lf 141300197744817) (lf 8486457139288823463994) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755017) (lf 6936642381429482881036) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219425) (lf 3211601) (lf 792721499911225376) (lf 5436219425)) (node (lf 33538124849165) (lf 9371702679952213475356) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241787981) (lf 98415686582284) (lf 6241787981) (lf 6241787981)) (node (lf 9372022478413690945710) (lf 999876089398984716) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590957989897477251082) (lf 3441021) (lf 990882084149559332) (lf 85232590957989897477251082)) (node (lf 134702322458773) (lf 1026907583170314270) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 1112485875721568288) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 6493974567954688507918) (lf 974935) (lf 974935))) (node (node (lf 52228882915351) (lf 963877533915988008) (lf 1071960072789721148) (lf 52228882915351)) (node (lf 68723570860085) (lf 9372062974519473537064) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 2023492) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358887647) (lf 8191345238716696985614) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 8560009910810986151962) (lf 4764852231)) (node (lf 125356406513826) (lf 1117009268907638868) (lf 1153042459476590672) (lf 125356406513826)) (node (lf 9445602263833815416992) (lf 9298185939426093072448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241481) (lf 84671790792716) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 10737975328) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 8264925057125391384604) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 806232303759261710) (lf 7449747535) (lf 7449747535)) (node (lf 140753327947952) (lf 1044912086343876620) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 15944730714125) (lf 954870333587488792) (lf 1153011673150914596) (lf 15944730714125)) (node (lf 1466519) (lf 810740295393443880) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 1071955128343183392) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 90169483231246) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 116561319460908) (lf 140750105870396) (lf 122606218043535)) (node (lf 139101174472891) (lf 1026922976333217836) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 1466448) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 693635711844433940) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 109962438312070) (lf 3359031) (lf 84667764604954) (lf 109962438312070)) (node (lf 57727649128485) (lf 1144039662764933220) (lf 140752387571806) (lf 57727649128485)) (node (lf 98530627489893313900199942) (lf 9372081013107238862932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 9445453618654073847820) (lf 16040943843) (lf 16040943843))) (node (node (lf 954862087519273109) (lf 3359079) (lf 1062937480238071840) (lf 954862087519273109)) (node (lf 3288719405) (lf 7822320292945868685340) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 1153019920428040206) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 8781650055176219508748) (lf 2056419) (lf 2056419))) (node (node (lf 85835946946058649289785356) (lf 1008913529384468508) (lf 96762392510512) (lf 85835946946058649289785356)) (node (lf 8120639529) (lf 7084360464600666636328) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 1071955128611618852) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492541) (lf 7305757407988951777294) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6509830175) (lf 1026927929101942830) (lf 140746078945348) (lf 6509830175)) (node (lf 4362592303) (lf 1008923970718318636) (lf 4362592303) (lf 4362592303)) (node (lf 107598678058756990325784612) (lf 16577790056) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224751809) (lf 6493992585651732906004) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 3154370575) (lf 3547567) (lf 129752707727386) (lf 3154370575)) (node (lf 15637749925) (lf 8412426952121298173980) (lf 15637749925) (lf 15637749925)) (node (lf 876623) (lf 806222408020246540) (lf 876623) (lf 876623)) (node (lf 15906726117) (lf 8117360102938608271372) (lf 15906726117) (lf 15906726117))) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 9445804910420125663264) (lf 10330428900450345598996)) (node (lf 483379) (lf 9371954881531346681884) (lf 483379) (lf 483379)) (node (lf 134705007206549) (lf 1112518860265586708) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 8559955861018387841038) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 1026927928028200990) (lf 122057602613296) (lf 121506840682637)) (node (lf 11585104751532957909018) (lf 7822320299542938452008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025162911) (lf 1062947930162167856) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653501) (lf 8191246159524894654478) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 900827140340645946) (lf 990900775847329862) (lf 106113677893785)) (node (lf 17114325167) (lf 9298167915131978907694) (lf 17114325167) (lf 17114325167)) (node (lf 57731273482279) (lf 6051171644292049518604) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195149) (lf 9932668948) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 140747421515796) (lf 1597575)) (node (lf 55528894308389) (lf 1008916280780783688) (lf 9445777909713082318918) (lf 55528894308389)) (node (lf 106115557105825) (lf 9371909862027747311674) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738601) (lf 81373255860236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 3375445) (lf 8191147090228696973344) (lf 10134659219)) (node (lf 1433647) (lf 864776894657429532) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 9396215820) (lf 7315497029) (lf 7315497029)) (node (lf 17248936169) (lf 1152998479011282956) (lf 17248936169) (lf 17248936169))) (node (node (lf 102815008776339) (lf 3383707) (lf 891802891542118436) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 7896044219945569435678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 135800424005664) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 720654011073822734) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 1116985074618007563) (lf 8117459208518689669180) (lf 88521357615255)) (node (lf 35738221977645) (lf 1026916379263352876) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 135805256138820) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106334) (lf 9445723835731228196878) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3408175) (lf 738675006653104154) (lf 1630343)) (node (lf 6912548903) (lf 1026938375871692886) (lf 1062977062656868432) (lf 6912548903)) (node (lf 811075) (lf 9298113886230101524552) (lf 811075) (lf 811075)) (node (lf 16712016073) (lf 6051252709085342334988) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321931657363) (lf 3211615) (lf 1062937480237973536) (lf 86321931657363)) (node (lf 131403519221903) (lf 6862999529118679597084) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 806241099852414990) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 120955675049996) (lf 811091) (lf 811091))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 129753378816036) (lf 51129237069837)) (node (lf 2023591) (lf 1008898681950535720) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983244) (lf 1112485875990003748) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114833147) (lf 8707601871202370748430) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 126456924258348) (lf 108857020432452) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 1026926274868150316) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 135804584968272) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 8707556838504631844884) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 221195) (lf 3506487) (lf 1153006175592677402) (lf 221195)) (node (lf 10920940896786848227366) (lf 1135043458626453624) (lf 8781695135152958406748) (lf 10920940896786848227366)) (node (lf 8486466154191170060422) (lf 9298185957018279116896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427))) (node (node (lf 5838725143) (lf 3309929) (lf 122056528871456) (lf 5838725143)) (node (lf 35737416605737) (lf 9150485866255372320796) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1112477078823108628) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 9445777877827245113356) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 1134992876326060043) (lf 1044931877553078320) (lf 88521223397517)) (node (lf 12416622745) (lf 9297969753449839362088) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 98418102403120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 8781496933888400261134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346525) (lf 878304193998700596) (lf 15838576708) (lf 4362346525)) (node (lf 4228341791) (lf 1135030259721961516) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 17181892736) (lf 130307497681061) (lf 130307497681061)) (node (lf 17249018081) (lf 8117306064141126238228) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 113261375774854) (lf 3260741) (lf 9445777885523826507802) (lf 113261375774854)) (node (lf 8560118009301034123428) (lf 756690502258327580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695949) (lf 806229005090111500) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598604) (lf 8781442889593360089100) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893333) (lf 3375481) (lf 96768029491236) (lf 10268893333)) (node (lf 1466515) (lf 9150620974244193681436) (lf 1466515) (lf 1466515)) (node (lf 134154714497172) (lf 1112485875318915098) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114389) (lf 5903651735997144842254) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 1144021518340046878) (lf 140749300564016) (lf 121508719730837)) (node (lf 16845873339) (lf 8265096200508301541416) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 1112497972228702268) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 9530114062) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 864779649745649816) (lf 1026927929907249210) (lf 1071965570347958342) (lf 864779649745649816)) (node (lf 70922862567457) (lf 7822257255745224917044) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 639588118269378572) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326221) (lf 1153002877057794068) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 106663500726406) (lf 3440927) (lf 8781641052375011262484) (lf 106663500726406)) (node (lf 88255274414894044026257412) (lf 1117002671837872200) (lf 14898937936) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 9150611983537613340730) (lf 141300197695665) (lf 141300197695665)) (node (lf 13282196222757233557544) (lf 8707529812508821061644) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14161207443) (lf 3359063) (lf 846764695439769632) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 1008892084880769052) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315496973) (lf 1112511163147206668) (lf 7315496973) (lf 7315496973)) (node (lf 15906709681) (lf 8191246158425383026700) (lf 15906709681) (lf 15906709681))) (node (node (lf 981886983952629915) (lf 3309953) (lf 8707755005684329529380) (lf 981886983952629915)) (node (lf 93696104730989123072213014) (lf 9371783745845017919518) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 135800424103968) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 8707583856803861233678) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357582479) (lf 1134999473396146216) (lf 8781541995173441486908) (lf 88521357582479)) (node (lf 68723839311917) (lf 837768490630152236) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976316379168) (lf 13289021510) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9408965512754617893054) (lf 9445732842930482954254) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 792718201376342042) (lf 13355901063)) (node (lf 15503532199) (lf 1026943873429831776) (lf 122060555403356) (lf 15503532199)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150634525732254580904) (lf 7305631306099873546252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516339658901) (lf 3490145) (lf 8117459193125526880288) (lf 99516339658901)) (node (lf 16040583343) (lf 8264979100320919928860) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 98415820800014) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 130851279847436) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521685) (lf 107212853051420) (lf 8707854084876131860516) (lf 51129505521685)) (node (lf 4362543157) (lf 6862972514117985091624) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715324264476) (lf 1112497970618089508) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816699) (lf 792711605111881742) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 139651063988268) (lf 1071965570347876420) (lf 1318945)) (node (lf 864795044787683484) (lf 1035937872303685676) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 59930430971973) (lf 135805524607056) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002337) (lf 7305631310497920057364) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1278093) (lf 3440955) (lf 10335420442) (lf 1278093)) (node (lf 128104447402149) (lf 1026904284635430936) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 9372081019704308629600) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 8560027917512914272268) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429659287) (lf 3244397) (lf 140748226822176) (lf 14429659287)) (node (lf 11215908654132681343016) (lf 9150539909450900865052) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 846775146168942612) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 6051198666989325418510) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186389) (lf 878294296917508126) (lf 8191246178216592326704) (lf 103914386186389)) (node (lf 16711688377) (lf 8264979106917989695528) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 98418102501424) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768189) (lf 990869989521653774) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53330676293657) (lf 963877534721294388) (lf 1062970465587003460) (lf 53330676293657)) (node (lf 12953575611) (lf 1135032458745249836) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 1153042462899437660) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162371) (lf 8117360107336654782484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 3288457229) (lf 3227975) (lf 7305649331493499338784) (lf 3288457229)) (node (lf 15704998050) (lf 7084306414808068325404) (lf 15704998050) (lf 15704998050)) (node (lf 1695939) (lf 806234502648332300) (lf 1695939) (lf 1695939)) (node (lf 13503516619794991923246) (lf 8117414146134136815628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416393365) (lf 3473785) (lf 846766894463025188) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 6420223629252828135454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 98416626106394) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 7305604285601620901902) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939724) (lf 878297596123529256) (lf 8560289146082511536176) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 8486529186987256873000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 1112510066856788028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345000124) (lf 1071934784022380558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008911880453062808) (lf 1144021520219095098) (lf 127556637229126) (lf 1008911880453062808)) (node (lf 96718788228421268288241696) (lf 9371810779537410097204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394278) (lf 8559928838321111941132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 8191246162823429537812) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 1062930883168305172) (lf 286725)) (node (lf 1368227) (lf 1026927930309902400) (lf 8560280150977884684358) (lf 1368227)) (node (lf 106115691421857) (lf 9298023806540972556346) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604685) (lf 3293515) (lf 8560027928508030550048) (lf 3288604685)) (node (lf 33538393350157) (lf 8486258964412544385052) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 1112492471449255948) (lf 1925339) (lf 1925339)) (node (lf 17114718415) (lf 76971183210508) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738724379) (lf 3375485) (lf 8781496945983028166692) (lf 50031738724379)) (node (lf 103915996881045) (lf 900806791724892190) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 806234503990509600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991351) (lf 8781343811501069385742) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 878307491728326696) (lf 999902477678051388) (lf 18144022454287)) (node (lf 68723839311931) (lf 9298194933431208296488) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 16576544836) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 129751902421006) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 720660608143589402) (lf 4630683653)) (node (lf 98967322140834) (lf 1026937269984591883) (lf 999920069864292432) (lf 98967322140834)) (node (lf 9445602264933595545760) (lf 8412670166292385923136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257833) (lf 6936669403027247153164) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 3178845) (lf 8781496943784004911136) (lf 46732801155093)) (node (lf 12819243183) (lf 1144000075715149852) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1153019920293822476) (lf 1695823) (lf 1695823)) (node (lf 130857723297968) (lf 9395896332) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 18143888236557) (lf 878304192119652376) (lf 1044925280483409956) (lf 18143888236557)) (node (lf 2023609) (lf 9298167906335885885470) (lf 2023609) (lf 2023609)) (node (lf 68725987057755) (lf 1112516662047604768) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 738668408778031118) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 107214866432044) (lf 127555966140476) (lf 87421577519247)) (node (lf 68723570745373) (lf 900822184887795756) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 1062958375723958342) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023808609) (lf 6936669407425293664276) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11275534470) (lf 3473717) (lf 8117414153830718210074) (lf 11275534470)) (node (lf 15503515783) (lf 1035953271707844708) (lf 127558247841886) (lf 15503515783)) (node (lf 1630279) (lf 9298185950421209350228) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8560009903114404757516) (lf 15906726115) (lf 15906726115))) (node (node (lf 954848893111279762) (lf 3424613) (lf 10738073632) (lf 954848893111279762)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1112511163281424398) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 8781641047976964751372) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 900827138327379996) (lf 103365904662576) (lf 51129237020685)) (node (lf 4362543129) (lf 9297942731852075089960) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 990890335318802468) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 8707655914397899292686) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 35736342749209) (lf 954870335063883822) (lf 127550328799300) (lf 35736342749209)) (node (lf 1135012671898681500) (lf 1026937269984591916) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 107598678076773038304280644) (lf 14764703795) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067201) (lf 8560009907512451268628) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1171471) (lf 3408193) (lf 120956614574106) (lf 1171471)) (node (lf 128104984289445) (lf 7822131141761518780444) (lf 128104984289445) (lf 128104984289445)) (node (lf 647245) (lf 9372063007504822370404) (lf 647245) (lf 647245)) (node (lf 13429788191944845393964) (lf 792710504794947596) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14429642887) (lf 3285391) (lf 8560289137286418513952) (lf 14429642887)) (node (lf 105564995961000) (lf 8412724189696705167388) (lf 105564995961000) (lf 105564995961000)) (node (lf 12544308438262509879316) (lf 16577101844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 81373390077966) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914654638229) (lf 900827138461597726) (lf 1062946276331094064) (lf 103914654638229)) (node (lf 11585104751533025091634) (lf 9150449844055423057960) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195735) (lf 1112510066051481648) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719069) (lf 891790796914212878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677910169) (lf 1135014320561684532) (lf 1153049056546455620) (lf 106113677910169)) (node (lf 12819325087) (lf 8265096203806836424750) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 5460875833932270125068) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 8560136008302017871892) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 1144021520621748288) (lf 8707863110767084290118) (lf 29140078338083)) (node (lf 141300197744801) (lf 9150539925943575281722) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 666609715228344332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1225005489071439884) (lf 3244369) (lf 792721500716531744) (lf 1225005489071439884)) (node (lf 59927477723173) (lf 783712100156801052) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529805) (lf 135799081926668) (lf 7315529805) (lf 7315529805)) (node (lf 16040960233) (lf 1044912086343778316) (lf 16040960233) (lf 16040960233))) (node (node (lf 85232590957988797898440714) (lf 3506557) (lf 999889283538518052) (lf 85232590957988797898440714)) (node (lf 6936804533563976614036) (lf 1134993975837818910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376104027) (lf 846775146974248992) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 6936696425724523053070) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 1008913530189774888) (lf 1153024867290349628) (lf 52228882915343)) (node (lf 33539064438813) (lf 9372080988917983051816) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 120958292295748) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358756543) (lf 8560280120191559106574) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1171591) (lf 3457321) (lf 8781370839695903424538) (lf 1171591)) (node (lf 125356406538405) (lf 1135023667417153620) (lf 1044957166320730192) (lf 125356406538405)) (node (lf 565315) (lf 9371981922920320254016) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 8117261023746805940236) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840614172431630340) (lf 3293533) (lf 990879885126303776) (lf 83418980840614172431630340)) (node (lf 131403519221927) (lf 8412499009715336232988) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 1112477078420455438) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 1062926485121794060) (lf 958563) (lf 958563))) (node (node (lf 33537051025429) (lf 1008913529116033048) (lf 120957285662756) (lf 33537051025429)) (node (lf 1564839) (lf 837761893560320040) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 1112519960582537248) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 8117306060842591354894) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 117660831105068) (lf 8560280145480326545468) (lf 122608365592719)) (node (lf 103916399665309) (lf 1116994970222805036) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 2023504) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 84672327663636) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13423149208) (lf 3408183) (lf 10335322138) (lf 13423149208)) (node (lf 10920724719606218145828) (lf 1117019164512288870) (lf 129757942218856) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 9298167937122211463254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 6493992581253686394892) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3408231) (lf 1071944679627030560) (lf 1237015)) (node (lf 35737416622121) (lf 8265042150715703230492) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502292552) (lf 1153057303823384590) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056403) (lf 9445732841830971326476) (lf 2056403) (lf 2056403))) (node (node (lf 85837127663781805736280084) (lf 1026927927893983260) (lf 11811717168) (lf 85837127663781805736280084)) (node (lf 8120639513) (lf 8264952085320225423400) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 1112519960850972708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889361469) (lf 103363622961166) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293663) (lf 1035935128356700206) (lf 14764703812) (lf 53330676293663)) (node (lf 4362592287) (lf 1144031961552699436) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304034852) (lf 15838576691) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249050849) (lf 738671707312914452) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 81605370723245044522893318) (lf 3178821) (lf 8191345245313766752282) (lf 81605370723245044522893318)) (node (lf 12416589993) (lf 9150296715071022415900) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 1112467182681440268) (lf 647179) (lf 647179)) (node (lf 16980484331) (lf 8191147079233580695564) (lf 16980484331) (lf 16980484331))) (node (node (lf 10330428900450345598996) (lf 3391859) (lf 6936768495413189017636) (lf 10330428900450345598996)) (node (lf 1482931) (lf 8486529180390187106332) (lf 1482931) (lf 1482931)) (node (lf 134155184283858) (lf 1071955127537877012) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852433461) (lf 8707529813608332689422) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719763613) (lf 1035935127282958366) (lf 127555160834096) (lf 121508719763613)) (node (lf 12819341499) (lf 8412616109902717845544) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862815) (lf 1112518862144634928) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224522429) (lf 8707754993589701623822) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863938201) (lf 954870335869190202) (lf 999907975236288582) (lf 123705863938201)) (node (lf 17114325151) (lf 9150611976940543574062) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 6493893502061884063756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244301) (lf 990873288056537108) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 8191345242015231868948) (lf 1335443)) (node (lf 55528894341157) (lf 1026930672914726923) (lf 8781713137456840015942) (lf 55528894341157)) (node (lf 141300197728433) (lf 9150593969139103825978) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731139051561) (lf 8117234002149041668108) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 3391829) (lf 8560081971703559094304) (lf 10403094675)) (node (lf 26941189316623) (lf 900805692213264412) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 16577036300) (lf 5167947789) (lf 5167947789)) (node (lf 16040927409) (lf 891789697402585100) (lf 16040927409) (lf 16040927409))) (node (node (lf 120409073901723) (lf 3408255) (lf 108862657576996) (lf 120409073901723)) (node (lf 9002857884217955877012) (lf 8264979101420431556638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 891811143248035872) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 87970459942926) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 1116985074618228776) (lf 8191246184813662093372) (lf 88521357615247)) (node (lf 35738221977629) (lf 1116988373152940076) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010214945) (lf 129754385449028) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106302) (lf 8560289127390813863950) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 90170288537626) (lf 10134610055)) (node (lf 6912598055) (lf 1117010368419266646) (lf 1071984262045827152) (lf 6912598055)) (node (lf 1630403) (lf 8412679177889687191624) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 6493974566855176880140) (lf 16712016041) (lf 16712016041))) (node (node (lf 99516071190675) (lf 3318163) (lf 1071944679626932256) (lf 99516071190675)) (node (lf 11745419407) (lf 7084360458003596869660) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 1112485874513608718) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 122055186694156) (lf 679987) (lf 679987))) (node (node (lf 51131384569883) (lf 1144021517937393688) (lf 130852890460196) (lf 51131384569883)) (node (lf 2023575) (lf 1026913080728453160) (lf 2023575) (lf 2023575)) (node (lf 105180088500219139439820828) (lf 846775147242684452) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 8781388847497343172622) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 136352529055788) (lf 13288128580) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 954873077803057196) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 127555362160720) (lf 1876069) (lf 1876069)) (node (lf 14167680482238152835136) (lf 6051252713483388846100) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1155085) (lf 3522871) (lf 891797393983979546) (lf 1155085)) (node (lf 10920940896786848227364) (lf 1144050657881211000) (lf 9445777921807710224476) (lf 10920940896786848227364)) (node (lf 8486466157489704943750) (lf 9298194964217533874272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 738667310071709708) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3342697) (lf 127554087092256) (lf 10268893331)) (node (lf 3288703017) (lf 9298059818845317169180) (lf 3288703017) (lf 3288703017)) (node (lf 14698602707) (lf 806234503185203220) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 9445804899425009385484) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638235) (lf 1134992876326379548) (lf 1062946276330995760) (lf 103914654638235)) (node (lf 16711622837) (lf 9371756729744811786280) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 135801497747504) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 891790796243107854) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830173) (lf 878307492533633076) (lf 15972810820) (lf 6509830173)) (node (lf 8523341883) (lf 1144037459110920236) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 1062970470351863900) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249018049) (lf 8191093040436098662420) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 113261375897743) (lf 3293509) (lf 6493992592248802672672) (lf 113261375897743)) (node (lf 12483674274) (lf 6420223628153316507676) (lf 12483674274) (lf 12483674274)) (node (lf 1679555) (lf 1112473779751305228) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 846753700323491852) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 3408249) (lf 8117360116132747804708) (lf 10805780631)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 846775146571595802) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 6051225688587089690638) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 92361929850891) (lf 8191345257408394657840) (lf 121508719730829)) (node (lf 138001394393243) (lf 9298113868637915480104) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 12617932860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 990869989521752078) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008894837821505688) (lf 1035935129162006586) (lf 1153030364848586822) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 7822284277342989189172) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 78074720927756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162383) (lf 891794095449096212) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1409392645) (lf 3473695) (lf 8707863083279293595668) (lf 1409392645)) (node (lf 88255274414894044227608580) (lf 1135017070347386952) (lf 15570108496) (lf 88255274414894044227608580)) (node (lf 141300197695649) (lf 9298194943326812946490) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7305757417884556427296) (lf 7748434236364146507923)) (node (lf 11142328850567662002190) (lf 1026906483658686492) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 15906611405) (lf 1044933529236733964) (lf 15906611405) (lf 15906611405)) (node (lf 17248919729) (lf 8560181039900245147660) (lf 17248919729) (lf 17248919729))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 8781541981979301953572) (lf 981886983818403986)) (node (lf 1515699) (lf 9298023791147809767454) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 16577200160) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 8781370833098833657870) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326807) (lf 1135014319756378152) (lf 9445624781828193304636) (lf 122606352326807)) (node (lf 68723839311901) (lf 864790088797028396) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 16577511494) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 8707908115977032499214) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 96767358402586) (lf 13356032135)) (node (lf 11745419427) (lf 1035951072684589152) (lf 127558113624156) (lf 11745419427)) (node (lf 97926681115943860034904130) (lf 9298185943824139583560) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925227) (lf 720652911562194956) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3514795) (lf 8191246169420499304480) (lf 117108525703317)) (node (lf 16040452239) (lf 8412553052910864777244) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 135799216144398) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 140746884644876) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 878297595318222876) (lf 8781641061171104284708) (lf 33537319477261)) (node (lf 3825639465) (lf 7822203205952626606120) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 98417297195044) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250171) (lf 96766553096206) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 878300895061114926) (lf 1153030364848504900) (lf 18144022470681)) (node (lf 1135012671898730676) (lf 1117002666804314156) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 59930430971941) (lf 130853897093200) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002305) (lf 720657309608706068) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13691486349) (lf 3506491) (lf 990876586591518746) (lf 13691486349)) (node (lf 11879653543) (lf 9298023787849274884120) (lf 11879653543) (lf 11879653543)) (node (lf 57729796874311) (lf 9150621013826612281444) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 8707601870102859120652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3260781) (lf 8191345248612301635616) (lf 10671546515)) (node (lf 106114751783081) (lf 9298113862040845713436) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734814781461) (lf 98416223354900) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 6936642382528994508814) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230805) (lf 107212987269150) (lf 8560181059691454447664) (lf 121506572230805)) (node (lf 12416524441) (lf 8412553059507934543912) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 135801497845808) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 999877188910612494) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6510092321) (lf 1008913530995081268) (lf 1153042459476590660) (lf 6510092321)) (node (lf 12953575599) (lf 1117019159478976556) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 1153057309057876060) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227907) (lf 8560081965106489327636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5435940877) (lf 3293511) (lf 738678305187987488) (lf 5435940877)) (node (lf 128655344124066) (lf 7379454319987958022172) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794255) (lf 1112479277309526028) (lf 1794255) (lf 1794255)) (node (lf 13503584176538449985582) (lf 8191201122429109239820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416458905) (lf 3506553) (lf 7305757420083579682852) (lf 12416458905)) (node (lf 93091568007182266614972436) (lf 6862945487022662680606) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 135800021450778) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 693632413309550606) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 878300894658461736) (lf 8781695110963702595632) (lf 8117414155484147122316)) (node (lf 1548349) (lf 9150611973642008690728) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 1062952878165819452) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513899808129212) (lf 1152999578523009038) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 900827140743299136) (lf 129755660517446) (lf 1335331)) (node (lf 96718788228421268288176160) (lf 8412616116499787612212) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076843046387410583718) (lf 8707502790911056789516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227925) (lf 9932767252) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286727) (lf 3473689) (lf 1071938082557263892) (lf 286727)) (node (lf 15235080355) (lf 1035935129564659776) (lf 8707854103567829532742) (lf 15235080355)) (node (lf 141300197744829) (lf 8265096210403906191418) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731273498697) (lf 6051198665889813790732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088333) (lf 3342667) (lf 8707601881097975398432) (lf 5436088333)) (node (lf 59927477755949) (lf 9150341751067296202780) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053962173398220994) (lf 98415686483980) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 17114718383) (lf 9395798028) (lf 17114718383) (lf 17114718383))) (node (node (lf 85231410240267290920763402) (lf 3391869) (lf 90165322743844) (lf 85231410240267290920763402)) (node (lf 134702859460773) (lf 963857187447603230) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 1112479278651703328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040503) (lf 9445426598155821203470) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 900827139132686376) (lf 1044938474622844988) (lf 52229017165851)) (node (lf 33539064504365) (lf 9371981909726180720680) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 557107) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634747966) (lf 130851414065166) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 87971265249306) (lf 4630814725)) (node (lf 125355601207458) (lf 1026937276360065108) (lf 1062970465587003472) (lf 125355601207458)) (node (lf 9445602264933595480224) (lf 9298113881832055013440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835915945) (lf 693631312992616460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801187861) (lf 3195229) (lf 891800691847757856) (lf 46732801187861)) (node (lf 11879702671) (lf 6862972507520915324956) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 1153057303689166860) (lf 5436465223) (lf 5436465223)) (node (lf 140753462198448) (lf 990868890010124300) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 33537319477275) (lf 878307490654584856) (lf 1062939679261327396) (lf 33537319477275)) (node (lf 1564851) (lf 9298185920734395400222) (lf 1564851) (lf 1564851)) (node (lf 53332555816989) (lf 1062947929088426016) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 7305649321597894688782) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014032031887) (lf 107215269134380) (lf 129754989428796) (lf 105014032031887)) (node (lf 106115557187765) (lf 954865381221548076) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668512) (lf 1112518863621029958) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023808577) (lf 693635711039127572) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13423018118) (lf 3506485) (lf 8560136011600552755226) (lf 13423018118)) (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 129757271130206) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9298194957620464107604) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 8707583855704349605900) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250813074) (lf 3457381) (lf 990879885126402080) (lf 954862087250813074)) (node (lf 26941189365801) (lf 8412580074508629049372) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998018190) (lf 1062947927880466446) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023635) (lf 9445723834631716569100) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569877) (lf 954870333855924252) (lf 8707709976285125509168) (lf 51131384569877)) (node (lf 8120705081) (lf 9371729708147047514152) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 1112516662316040228) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607229) (lf 8781442890692871716878) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 53328528793625) (lf 963877534318641198) (lf 129749620490308) (lf 53328528793625)) (node (lf 1564735) (lf 1117009263874179116) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 16577708126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249050873) (lf 8707583860102396117012) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2080497671) (lf 3440961) (lf 122056126218266) (lf 2080497671)) (node (lf 12416524453) (lf 7895918118056491204636) (lf 12416524453) (lf 12416524453)) (node (lf 876621) (lf 9372081021903331885156) (lf 876621) (lf 876621)) (node (lf 110016824868412175078228012) (lf 792710505600253964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 8707863089876363362336) (lf 7895918115861830975622)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 990890334245060628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566517) (lf 8117234003248553295886) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682645) (lf 954870333990141982) (lf 1071953475720052784) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 1112511165563125808) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719037) (lf 108861181181966) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123705863954585) (lf 1144021519816441908) (lf 1071986461069115460) (lf 123705863954585)) (node (lf 17114325179) (lf 8412670156396781273134) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611172) (lf 5682236762817187397644) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3383707) (lf 891794094777991188) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 129752305074196) (lf 1204359)) (node (lf 29140078370853) (lf 954873085252239432) (lf 8781650087062056714310) (lf 29140078370853)) (node (lf 106115557171377) (lf 9298113878533520130106) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273269289) (lf 7305577262904345001996) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1204243) (lf 3260753) (lf 96767761055776) (lf 1204243)) (node (lf 59926403915789) (lf 810733698323677212) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448781) (lf 9395658764) (lf 5436448781) (lf 5436448781)) (node (lf 17248936173) (lf 1062926485121695756) (lf 17248936173) (lf 17248936173))) (node (node (lf 87421711769747) (lf 3539325) (lf 1062939679261229092) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 1144001175226777630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 1112492472791433248) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 720654010268516366) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 1026927928699289640) (lf 891816085681651772) (lf 86441664369572614550798358)) (node (lf 68723570860077) (lf 900815587817930796) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313297) (lf 135804450734148) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 8707854072781503954958) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1237127) (lf 3506473) (lf 6936714446720102334490) (lf 1237127)) (node (lf 1368103) (lf 1144030866671910996) (lf 1062971565098647632) (lf 1368103)) (node (lf 581699) (lf 8412670170690432434248) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 8191048000041778364428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371454885892) (lf 3342685) (lf 999887084515262496) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 9150368772665060474908) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 806234502782550030) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 1071933684510752780) (lf 958547) (lf 958547))) (node (node (lf 51129237069845) (lf 1026927927625547800) (lf 122056797306916) (lf 51129237069845)) (node (lf 1564823) (lf 864783491727196200) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 1153019921635999776) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8191093037137563779086) (lf 8389615675) (lf 8389615675))) (node (node (lf 7010483411371519295630) (lf 123158389325868) (lf 8781641074365243818044) (lf 7010483411371519295630)) (node (lf 139100906021045) (lf 1135009369000722476) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 120958292295760) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 8117261028144852451348) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 106507) (lf 3424567) (lf 990876586591420442) (lf 106507)) (node (lf 89464347826477860678582308) (lf 1135033563021803622) (lf 140753327095916) (lf 89464347826477860678582308)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958123) (lf 6936714439023520940044) (lf 1958123) (lf 1958123))) (node (node (lf 2080579607) (lf 3457383) (lf 1153009474127659040) (lf 2080579607)) (node (lf 3288719401) (lf 8412616103305648078876) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 806229005626982420) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 8707908114877520871436) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736280076) (lf 1035935127148740636) (lf 990888681219326000) (lf 85837127663781805736280076)) (node (lf 12953526453) (lf 8412526037910170271784) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 1153019921904435236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68726792364093) (lf 8117414147233648443406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830105) (lf 1116999921649516590) (lf 14898937924) (lf 2214830105)) (node (lf 8523358271) (lf 1026943867054456876) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 15839158380) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249050817) (lf 738671708118220820) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 95668115988614) (lf 3195205) (lf 8707863086577828479002) (lf 95668115988614)) (node (lf 15637815465) (lf 9297870667660967264284) (lf 15637815465) (lf 15637815465)) (node (lf 876635) (lf 806225706555179020) (lf 876635) (lf 876635)) (node (lf 16980484325) (lf 8560081960708442816524) (lf 16980484325) (lf 16980484325))) (node (node (lf 1261038684137005078) (lf 3539315) (lf 792723698934480932) (lf 1261038684137005078)) (node (lf 1532083) (lf 9150611967044938924060) (lf 1532083) (lf 1532083)) (node (lf 120960574963860) (lf 806232304564568090) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980582645) (lf 8781316789903305113614) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386137229) (lf 1116999920575774750) (lf 129754184122416) (lf 103914386137229)) (node (lf 105016045559963) (lf 8486403086197690269736) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 1071955129416925232) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527069) (lf 8781541969884674048014) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454621) (lf 963877535123947578) (lf 1044943972181082182) (lf 123708011454621)) (node (lf 1581121) (lf 9298185929530488422446) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 639588117464072204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 1044916484390289428) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 8560280123490093989908) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 1026930679290298440) (lf 9445795924111591833670) (lf 88255274414894044227608610)) (node (lf 141300197728417) (lf 9298167921729048674362) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500509225) (lf 8191020978444014092300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161191059) (lf 3473749) (lf 8707655924293503942688) (lf 14161191059)) (node (lf 61026184060943) (lf 954848888547016732) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315628109) (lf 990890333708189708) (lf 7315628109) (lf 7315628109)) (node (lf 17248936113) (lf 108861046964236) (lf 17248936113) (lf 17248936113))) (node (node (lf 837756402579759250) (lf 3441023) (lf 8117459195324550135844) (lf 837756402579759250)) (node (lf 516153) (lf 9150422816960100646942) (lf 516153) (lf 516153)) (node (lf 16846135515) (lf 1112497970349654048) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515496) (lf 8117288046444081840142) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 105014166282395) (lf 1116999921246863400) (lf 8560181066288524214332) (lf 105014166282395)) (node (lf 68723839311925) (lf 1135002771930857516) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 130853897093188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881521099733975230) (lf 8707863079980758712334) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 8117306067439661121562) (lf 11208351879)) (node (lf 11342766243) (lf 1135024766928781398) (lf 1153049056546455632) (lf 11342766243)) (node (lf 1728707) (lf 8412724213885960978504) (lf 1728707) (lf 1728707)) (node (lf 15638012073) (lf 6936696424625011425292) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339626131) (lf 3342687) (lf 891800692518862880) (lf 99516339626131)) (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 846775145766289422) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 127552744914956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 878288799225069596) (lf 140748495257636) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 1035920280117411880) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715726917660) (lf 98417297096740) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 9445471634152094990350) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843072142) (lf 138546787147820) (lf 990900775847247940) (lf 8191210140627843072142)) (node (lf 139101174472861) (lf 1008916274136809516) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520101) (lf 135805256138832) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002361) (lf 6936696429023057936404) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 3020136461) (lf 3359035) (lf 108861986488346) (lf 3020136461)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 9445804943405474496604) (lf 97318121824421)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 68726792478821) (lf 90169349013516) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671562903) (lf 3178861) (lf 129753110380576) (lf 10671562903)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 806241100255068180) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 5682263785514463297550) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 1135014318951071772) (lf 1071953475719954480) (lf 121506840682651)) (node (lf 12953526441) (lf 7084387486198430908456) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034775) (lf 891811144321777712) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224768237) (lf 78070694838286) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362346521) (lf 900827139937992756) (lf 17180917828) (lf 4362346521)) (node (lf 4228243487) (lf 1035953265466703916) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 1112518865097424988) (lf 130307766132901) (lf 130307766132901)) (node (lf 17248821441) (lf 8781388850795878055956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 927837191354310790) (lf 3342661) (lf 6936714450018637217824) (lf 927837191354310790)) (node (lf 15704899746) (lf 6641584557038233780252) (lf 15704899746) (lf 15704899746)) (node (lf 1794253) (lf 806232303625043980) (lf 1794253) (lf 1794253)) (node (lf 61030076833839) (lf 7305757406889440149516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805780629) (lf 3424633) (lf 8191147092427720228900) (lf 10805780629)) (node (lf 33538661720085) (lf 9372062967922403770396) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184283796) (lf 1112492472388780058) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549861) (lf 6936669404126758780942) (lf 16980549861) (lf 16980549861))) (node (node (lf 6936696433977169445004) (lf 92363473387560) (lf 8707854091473201627184) (lf 6936696433977169445004)) (node (lf 12819325083) (lf 9150593959243499175976) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 16577429564) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131228) (lf 1044913185855504398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079196) (lf 1116999922454822970) (lf 120959567364166) (lf 1008911880453079196)) (node (lf 96716463925156082222497824) (lf 8412580087702768582708) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407143297191) (lf 8117206980551277395980) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 108861583835156) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 2483134469) (lf 3490079) (lf 9445732846229017837588) (lf 2483134469)) (node (lf 99517145063587) (lf 1144024269602144328) (lf 15838576720) (lf 99517145063587)) (node (lf 141300197630113) (lf 9298276008120105762874) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 9445399575458545303564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1220629) (lf 3424599) (lf 103364830920736) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 1035913683047645212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 1112516660705427468) (lf 14832738445) (lf 14832738445)) (node (lf 17248886961) (lf 8707754992490189996044) (lf 17248886961) (lf 17248886961))) (node (node (lf 981886983952621714) (lf 878294296514854936) (lf 11006509092) (lf 981886983952621714)) (node (lf 1564857) (lf 8265096195010743402526) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 990890335050367008) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417144) (lf 9445453619753585475598) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 12617121852) (lf 105014166282383)) (node (lf 33538661785629) (lf 1026919677798285356) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 990900781685899334) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841401) (lf 9445804900524521013262) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11342651527) (lf 3375413) (lf 8117360110635189665818) (lf 11342651527)) (node (lf 15503515811) (lf 1117015865977405536) (lf 129757136912476) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 9150620998433449492552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 87970325725196) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3539297) (lf 8707755003485306273824) (lf 117110136316053)) (node (lf 131403384938639) (lf 9150422815860589019164) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 12013649934) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 8191345237617185357836) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 8781650068370359042084) (lf 51129505521677)) (node (lf 3825639449) (lf 8264925063722461151272) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 135800692539428) (lf 123709890928845) (lf 123709890928845)) (node (lf 16846119099) (lf 8117360104038119899150) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214846493) (lf 878304193596047406) (lf 655428) (lf 2214846493)) (node (lf 9298023808194401697948) (lf 1135017065582231596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731139018789) (lf 135805658841168) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249067257) (lf 87970862596116) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1671309) (lf 3522875) (lf 1044919782925271066) (lf 1671309)) (node (lf 15637749927) (lf 6198817663272125448220) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874309) (lf 9298194966416557129828) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944845590604) (lf 8781388846397831544844) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429642899) (lf 3309933) (lf 8560280130087163756576) (lf 14429642899)) (node (lf 11879702697) (lf 9371900838335818137628) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 135799618699284) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 666610814739972110) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 878300893987373086) (lf 11811815472) (lf 103914386186381)) (node (lf 16711622825) (lf 9150422822457658785832) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 12013928496) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 1044913185855406094) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357631641) (lf 1026927929504596020) (lf 1044957166320730180) (lf 88521357631641)) (node (lf 12953575583) (lf 1135043453861691436) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 1112519965414375528) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 846758098370002964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3288604687) (lf 3162443) (lf 90170691190816) (lf 3288604687)) (node (lf 33538393350181) (lf 7822176177757792567324) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 806241099718197260) (lf 1925327) (lf 1925327)) (node (lf 17114718443) (lf 8560136003903971360780) (lf 17114718443) (lf 17114718443))) (node (node (lf 828750302635278484) (lf 3539321) (lf 103365099356196) (lf 828750302635278484)) (node (lf 103916265447589) (lf 7822176178857304195102) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 16577151002) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 84671925010446) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414157133615890572) (lf 878304193193394216) (lf 891816085010546748) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 9298185926231953539112) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1071960077420576828) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9335178535360133824700) (lf 120955809267726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 954870336271843392) (lf 130855172161606) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 8412670159695316156468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 8781289767206029213708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 990873288056635412) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 1153002877057892372) (lf 286739)) (node (lf 1859747) (lf 1116999922857476160) (lf 8781641079862801956934) (lf 1859747)) (node (lf 106115691323553) (lf 8412670162993851039802) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219405) (lf 3178833) (lf 8781388857392947822624) (lf 5436219405)) (node (lf 59926672416781) (lf 9297915703657241051164) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448837) (lf 135799081828364) (lf 5436448837) (lf 5436448837)) (node (lf 140203773452463) (lf 990868890010025996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590831888008332066826) (lf 3416479) (lf 11006410788) (lf 85232590831888008332066826)) (node (lf 134702859460757) (lf 1008893184392396830) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 806241101060374560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 6051252710184853962766) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 954870334661230632) (lf 1062952873400762428) (lf 52229017165839)) (node (lf 33539064504349) (lf 9298275998224501112872) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 1466436) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 140747018862606) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3408169) (lf 8117288053041151606810) (lf 1105927)) (node (lf 1026919682362613922) (lf 1035944475614822484) (lf 1071977664975962192) (lf 1026919682362613922)) (node (lf 9445602264933327044768) (lf 9371954901322555981888) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016101) (lf 693631313797922828) (lf 16712016101) (lf 16712016101))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 87966299488288) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 7822203199355556839452) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 806225706689396750) (lf 6376005711) (lf 6376005711)) (node (lf 140753462165680) (lf 999876089399083020) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 51129505521691) (lf 900827138058944536) (lf 1071946878650286116) (lf 51129505521691)) (node (lf 1466535) (lf 783718697226567720) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 1112518861070893088) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 738668409583337486) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076303) (lf 109964249595948) (lf 130854501072956) (lf 122606218076303)) (node (lf 106115557187741) (lf 1008908577555300396) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589652128) (lf 1071965574978715718) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023611969) (lf 7305604288900155785236) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13423149190) (lf 3522869) (lf 891797393312874522) (lf 13423149190)) (node (lf 1384489) (lf 1135032463510175844) (lf 130856782774366) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 9298276022413756923988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941739) (lf 8781370831999322030092) (lf 1941739) (lf 1941739))) (node (node (lf 954862087519248530) (lf 3539301) (lf 1044923081460154400) (lf 954862087519248530)) (node (lf 35737416622125) (lf 9298023790048298139676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 1071955127135223822) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 8560289126291302236172) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 891809487940780080) (lf 51131384569869)) (node (lf 3825541145) (lf 6862999535715749363752) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 1062947929356861476) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492573) (lf 846754799835119630) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346527) (lf 1008913530592428078) (lf 130849266335812) (lf 4362346527)) (node (lf 4362592315) (lf 1135023662652096556) (lf 4362592315) (lf 4362592315)) (node (lf 107598382910851810972958756) (lf 15570722920) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304224751841) (lf 8781370836397368541204) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 3154239495) (lf 3522881) (lf 127553684439066) (lf 3154239495)) (node (lf 128105521160357) (lf 8264852999531353325596) (lf 128105521160357) (lf 128105521160357)) (node (lf 745551) (lf 98418102820912) (lf 745551) (lf 745551)) (node (lf 13429788191944442740780) (lf 96766418878476) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1253401) (lf 3482023) (lf 8781650066171335786528) (lf 1253401)) (node (lf 434227) (lf 9298167905236374257692) (lf 434227) (lf 434227)) (node (lf 121510330785941) (lf 1062947928283119636) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564565) (lf 8191020979543525720078) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 1008913529518686238) (lf 120958090969136) (lf 103914654638221)) (node (lf 11585104750433446281242) (lf 9371810772940340330536) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202833862871) (lf 1112516663121346608) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 8117459183229922230286) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454623) (lf 878307492936286266) (lf 13288210502) (lf 123708011454623)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 81369229721620) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 130851816718356) (lf 1335431)) (node (lf 55528357437477) (lf 963880284506996808) (lf 8707908146763358076998) (lf 55528357437477)) (node (lf 106115557171361) (lf 9371900854828492554298) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738633) (lf 666609716033650700) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3293521) (lf 8117360113933724549152) (lf 1812111379)) (node (lf 59927477723149) (lf 837755296490553372) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241755205) (lf 12013633548) (lf 6241755205) (lf 6241755205)) (node (lf 16040960177) (lf 1071933684510654476) (lf 16040960177) (lf 16040960177))) (node (node (lf 102815008792731) (lf 3359103) (lf 1071946878650187812) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 7822257243650597011486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 98417028661280) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 7305631307199385174030) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550765582) (lf 1035935127954047016) (lf 108864268189756) (lf 86441664369572614550765582)) (node (lf 68723570860061) (lf 1008901980485435436) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 135804584968260) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 8781641049076476379150) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1368199) (lf 3522857) (lf 7305649328194964455450) (lf 1368199)) (node (lf 3154452519) (lf 1008923977362178134) (lf 1071978764487606352) (lf 3154452519)) (node (lf 680003) (lf 8486457146985404858440) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 8559982881516640485388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371656237060) (lf 3162463) (lf 1044923081460056096) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 9297942725255005323292) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 1112479277443743758) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 1152998479011381260) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 1116999920173121560) (lf 127554355527716) (lf 33537051025421)) (node (lf 2023615) (lf 900812289283031080) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 806241101328810020) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 8560027918612425900046) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 125357412614188) (lf 8781650081564498575420) (lf 8191075032088930599054)) (node (lf 139100906021021) (lf 954868679756480556) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 135804450734160) (lf 15369789603) (lf 15369789603)) (node (lf 70926620958785) (lf 8559982885914686996500) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 122891) (lf 3473719) (lf 1071941381092048922) (lf 122891)) (node (lf 10920940896786378440740) (lf 1144040762276560998) (lf 8781650099156684619868) (lf 10920940896786378440740)) (node (lf 8486430125394151096454) (lf 9150621006130030886998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 738667309266403340) (lf 1925347) (lf 1925347))) (node (node (lf 5838675991) (lf 3539303) (lf 120957017227296) (lf 5838675991)) (node (lf 4362477615) (lf 8486403079600620503068) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 806232304161914900) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781695091172493295628) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 1116999920441557020) (lf 999895880608284720) (lf 88521223397525)) (node (lf 12416622761) (lf 9150395800859894513704) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 1153057305299779620) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419772) (lf 8560136005003482988558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 35736342732825) (lf 1135014320159031342) (lf 15570108484) (lf 35736342732825)) (node (lf 4228341807) (lf 1117015860944044076) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 16577822828) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224555201) (lf 90169885884436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 113260302033030) (lf 3227973) (lf 9445732849527552720922) (lf 113260302033030)) (node (lf 15637881001) (lf 9371657643955939688476) (lf 15637881001) (lf 15637881001)) (node (lf 99740291233317385855844362) (lf 1112470481216372748) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15906676941) (lf 8707655913298387664908) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929301) (lf 3252619) (lf 792723699739787300) (lf 88520954929301)) (node (lf 1466531) (lf 9298185919634883772444) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364884) (lf 806241100657721370) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 9445399576558056931342) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572181645) (lf 1135014319085289502) (lf 130853695766576) (lf 121506572181645)) (node (lf 12685107355) (lf 9150485872852442087464) (lf 12685107355) (lf 12685107355)) (node (lf 122610245099679) (lf 103366106054716) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 9445624756539425865742) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 1062958370958999622) (lf 123708011454617)) (node (lf 70922862567473) (lf 7084387492795500675124) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214755541699262988326) (lf 7305550241306580729868) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293453) (lf 1071938082557165588) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597603) (lf 3359007) (lf 8707854076080038838292) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1035937878545055816) (lf 14764703824) (lf 88255274378863047984037892)) (node (lf 106115288670369) (lf 8486529196882861523002) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282128667113555558440) (lf 8559955859918876213260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 3539285) (lf 8781442900588476366880) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 963856087935975452) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6241755149) (lf 1112510063635562508) (lf 6241755149) (lf 6241755149)) (node (lf 17248919785) (lf 8117459182130410602508) (lf 17248919785) (lf 17248919785))) (node (node (lf 981871590655615122) (lf 3539327) (lf 8560181053094384680996) (lf 981871590655615122)) (node (lf 319511) (lf 9297996769550045495326) (lf 319511) (lf 319511)) (node (lf 14832853147) (lf 98417028759584) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 8560009904213916385294) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326811) (lf 1134999473395925003) (lf 8707755018878469062716) (lf 122606352326811)) (node (lf 35738221912093) (lf 1144009971319816236) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450596896) (lf 135805658841156) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445881518900173848766) (lf 8781650056275731136526) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 8191093043734633545754) (lf 13355835527)) (node (lf 11745435815) (lf 1144031966183538774) (lf 1071986461069115472) (lf 11745435815)) (node (lf 1859779) (lf 8486529204579442917448) (lf 1859779) (lf 1859779)) (node (lf 136904835670185) (lf 720652910756888588) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283283) (lf 3375457) (lf 108862389141536) (lf 117110136283283)) (node (lf 12819226767) (lf 7822257242551085383708) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 98415820701710) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 129751768203276) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477269) (lf 878294296783290396) (lf 8191345250811324891172) (lf 33537319477269)) (node (lf 1515577) (lf 1116985074618040360) (lf 1515577) (lf 1515577)) (node (lf 105181121517887267174711324) (lf 135800692441124) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816731) (lf 792711604306575374) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 138551552344108) (lf 1062958370958917700) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 1026930672914726956) (lf 139100905971869) (lf 139100905971869)) (node (lf 55531981545509) (lf 129754385449040) (lf 55531981545509) (lf 55531981545509)) (node (lf 17249067261) (lf 720657308803399700) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 81000834017453136196747268) (lf 3391803) (lf 8191246166121964421146) (lf 81000834017453136196747268)) (node (lf 11342766245) (lf 9297870665461944008728) (lf 8707908159957497610334) (lf 11342766245)) (node (lf 44535120453701) (lf 9298276029010826690656) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930565189677) (lf 8117306059743079727116) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893319) (lf 3195245) (lf 130852622024736) (lf 10268893319)) (node (lf 4362477609) (lf 8412670146501176623132) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 1112485874916261908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 1144021518205829148) (lf 108863462883376) (lf 86322065875085)) (node (lf 12953526425) (lf 7822257249148155150376) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1112497971423395888) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 9530015758) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6509830169) (lf 954870335466537012) (lf 1044956066809086020) (lf 6509830169)) (node (lf 8523341855) (lf 1117018059967332396) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 1071977669606621276) (lf 134705812644005) (lf 134705812644005)) (node (lf 9482770506747171569856) (lf 96766955749396) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2214715405) (lf 3162439) (lf 738678304382681120) (lf 2214715405)) (node (lf 15704998062) (lf 6862945485923151052828) (lf 15704998062) (lf 15704998062)) (node (lf 1925325) (lf 1112477078286237708) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 103363488743436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349909) (lf 3449251) (lf 8707655926492527198244) (lf 101715631349909)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 98416626008090) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 693632412504244238) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939732) (lf 107213658357800) (lf 8781641067768174051376) (lf 8117414157133615939732)) (node (lf 16845856923) (lf 9298167911833444024360) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 990895284127760444) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 1062927584633421838) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079192) (lf 1135014320964337722) (lf 122059079008326) (lf 1008911880453079192)) (node (lf 96718788228421268288241712) (lf 9298023803242437673012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 8190993956846249820172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490065) (lf 8117459186528457113620) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 4630618117) (lf 3227941) (lf 9445777882225291624468) (lf 4630618117)) (node (lf 125906229436579) (lf 963886881576763476) (lf 15972810832) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 9372062984415078187066) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016103) (lf 5903651734897633214476) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004497941) (lf 3490135) (lf 8117414157129253093408) (lf 29139004497941)) (node (lf 11142328850567594819598) (lf 1116978477548273692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480269) (lf 1112518859728715788) (lf 15906480269) (lf 15906480269)) (node (lf 140753462198504) (lf 8781541968785162420236) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1286173) (lf 107212584615960) (lf 990882084149657636) (lf 1286173)) (node (lf 1515687) (lf 9150539910550412492830) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 1112510064977739808) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 6493992582353198022670) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 107214061027372) (lf 120958896275516) (lf 122606352326799)) (node (lf 68723570810925) (lf 1135006070465789996) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 1112510067527876678) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 5903651739295679725588) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13490135175) (lf 3391797) (lf 8560081968405024210970) (lf 13490135175)) (node (lf 11745419399) (lf 1135030264486920288) (lf 130856648556636) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8412724220483030745172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255283307) (lf 8117288045344570212364) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136348821) (lf 3375461) (lf 8781541979780278698016) (lf 117110136348821)) (node (lf 131404458745999) (lf 9297996768450533867548) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 16577052686) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8560280119092047478796) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 878304192388087836) (lf 9445732855025110859812) (lf 51131384602653)) (node (lf 8120639541) (lf 8412499016312405999656) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 12013830180) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 8191147080333092323342) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749213) (lf 878307492130979886) (lf 120952453726276) (lf 35736342749213)) (node (lf 1135012671898730652) (lf 1144024264971190316) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 64328745918533) (lf 140749501890640) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358969537) (lf 8117288049742616723476) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13691486349) (lf 3350935) (lf 1071941381092147226) (lf 13691486349)) (node (lf 101716705222821) (lf 711654505984540700) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638012103) (lf 9371981942711529554020) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944845590572) (lf 9445471633052583362572) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 3342701) (lf 8707854082677108604960) (lf 10671546503)) (node (lf 12953460911) (lf 8265105201110486532124) (lf 12953460911) (lf 12953460911)) (node (lf 12544308438262509879364) (lf 98416223453204) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 7305577264003856629774) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 878304192522305566) (lf 990888681219424304) (lf 121508719730843)) (node (lf 16711622809) (lf 9297996775047603634216) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 16577331248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 1062927584633323534) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677910173) (lf 1035935128759353396) (lf 1071978764487606340) (lf 106113677910173)) (node (lf 17114341567) (lf 1144050653250650156) (lf 17114341567) (lf 17114341567)) (node (lf 1062977070778040484) (lf 1153051258992459884) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326211) (lf 103364025614356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5436088335) (lf 3195211) (lf 8117306070738196004896) (lf 5436088335)) (node (lf 26941055082509) (lf 8264898035527627112476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 1112485874379390988) (lf 1794243) (lf 1794243)) (node (lf 17114718439) (lf 8781496932788888633356) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3187075) (lf 8191201135623248773156) (lf 1269787)) (node (lf 103916265447573) (lf 9150341752166807830558) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 1112510064575086618) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443416757) (lf 8117261024846317568014) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 864783491727163403) (lf 12617023548) (lf 1302559)) (node (lf 35738222026797) (lf 9371972902526925963304) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 135802974158916) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 122055320911886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351843) (lf 963877535526600768) (lf 140750776959046) (lf 1351843)) (node (lf 96718788228420168508112928) (lf 9298113875234985246772) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9076870067985174806694) (lf 9445372553860781031436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375385) (lf 999880487445594132) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p35062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2e0159387857601c2452c9011149446625584a921f6129c251846908ce118c9c393931eda3dac7b48f6f1e9244643c486631ece236c47188a927163c3c2cf85790a363be409984c70a694e2e233846327154e760198502a717163c9c5539b91b64e6694e8534a72f14442bc51198a221e242cd8578a1f743ec7b582851e9143ee88c919723320a049ca90faa23309f4142911924264e5615d938f8c9a4b1a9c3c79b094e12a425584a308d2119c23193870cc6236c47188a9098e021c044939127263db47b48def1e924e3c7b38535028a047c0998edf00b63be423a92c2a727128c9c15391a7063c3a9c7c59d093a05a428885790a9215343c6938d8dee1dda9c5c13f0a694e26049877ea70f12ac25193831ed54e16326827aa70700ac03753818a36045a9bfd19b0f1246629bec46908c6482c9be9192a5831274960537d850a198a9bdc7110e1a15f29bcc47508e24dde388870d0ae54dd623b82b326e7080c13a5371864e1b442fc48d191a210fa9b7c16b03f10ac615880709023238c408536d83fe09ea9b5c7890af11d663ac87650da94da62dd9106a6cf07fc11253658cc622ae2bd88aa8817102c20d8334a6c711cc9b0c2f105de0062937d26f0cc54d7e91c858f21a120ee459883aa6bb127c030529989364a629adc047008a0d6c07e53598332067419a5357846217b246ec4990036015c93786608af722cc46e45778af611ec2bb535588fa120c2ba5353a4323dfc03d8eb2a6a3037428052e18e1a0f9497047958e1a1e529a7c2eb01720d44187534d9c6604c4847534b8b3a1532442c88508dd4d264368888a68f0f7c21047238e161c8a2b6c70b0ad94d16385863125691c9e3858726a6030d54021490fa602243a9a1c90111ad4a36385928ca6834b8c17c533f86be4a32998c63326614cf61ef87c3084d0d96174810106c94cee1748364a673244448753379bd6021479c53358c664cce3188046a6631c2c1ae8720a65f143c0c58106a65b0cb4213486d920221b2995c107265349c43f3456d8c6e15b2993c4cf0a054c963f8885f10e9210647b8840a647028c17c485592222152990c07b214d4c7e0988fa4a2b7188c11c5151a2c2456c22b9150847308e42fd45cd8b9a1b5298ec1b305f14b6e385835d25b54c6e38685670f2a0cb42835319a5ca0be298bc70b0c5e1c8298ac6f50cda1dd2977c703067e4bba989c70b06ba1bb43198720a5e71bd497953118c5608a2987c35507be0b84210530d817a1522985c7030dba49a438d8899a6022262984c3c907e949e618c927910494c1e37c8310908f051471547e38fc6211a17cc2e705f14c164838892a6070bac1d9834d0df20c3a980c91111e14be61a4870325f120ae473882aa5ff219447ac8f711e94bc61c892f0a5fb1f8447d431385d60c4a97dc7310eed4be6128871b25ef20ac47388f8a5eb0bac1a6830ea5e719b43bb52f186921c0c17386df041a4bbe38d82f7036720fc47941af835e0cb40d952ed825a387a7d1cfa302623f82975c6f90ef1219e3f18866a5d316ac2ed480391ee200a466c8e711994b9e38586f306a61c82972d2e501d523a648388008fcb1f9447486b4a5cb20fc40052e390c620fe483883ea5c31ce43ca48498fca212418c52df87ea094496ec865105323dc41448c99222232296dc6ed0e413e7e09e8f9ea5b31b3419a4805868e0944076882b11ce201296bc6fd0621201e09881231f7d1f863f08806a5ab0bb438687390da90c36175830c86230bac18852d38e5a0d8e1748362a5a323244888824a59f244444c52cd8e621e4a965c647258d4b260b281f8a58f07fc13a52afa55e02a2962c1fd04894abe43887fd91c61ff23bfc517022d0c2e175830a8ef71dfc35c877a94f329e45a4838716a94aa638586ef255d179638592a88bbf1c3c11e85b10bf110a62ef86bb0bc91096214831d08494b0e0498116a58305a402d52bf8df6176a95ec16100b5106620c84090669234643986170fbb1f7446852bb893e017295cc8d910df23bc43752b78656108227dc70909f505be24e816f00b54ad61ac8726853b0a74419c319106623dc426444f8866113a33ec70b0adb0d7439344f58e2219f424284d30ada1cdc280832d0f2913b627686bd09e94ace35c86cb09d520d64738834a56308e42fe52af86ba1c92956c0bd09e14aae1af8726a5530d7c39252a780de01c4023804501c20f9c1ad9264a54b12442dc8660a5470d3421152a18a6a4a7e3f6929d91c622a294dc42b09221704012843ea533191c242529781ea030294ac025085610fc10c929390e620864598820a5230db40ca8114a51f146c242528d8dda1c8a945c2a500e14a26007928784da011a942c047008a4a0e1ad8270a5030d5c213527f920e23aa43bc8ff10ed49f60078046a4f70c6441e92799222212293bc261008d49d61348046a4cf0fac39892668fe723fc3f9527381e60cd2938c8ff101549be46e88b30fdd207e3f588ef103d49b629486e30ea122e645d88b8a4d70f1c174837f06c549a626684f8a4cf1c342b587b90f2902c60588018a4cb1c3c11c8334a4c70f9439c8378a4c30d5c0f480fc83970f2c0e583fc8d0f1c34343925f848217fa92ec33905ce084c1c882f6a4b703642804c4f8e0e1c246274be1878e0f245f0525986720df41fb45ed8b5217b238ac7030e29) (ReplayFast.packedGroup 6 0x20223efc8f70fbd217e47b88c28017217c005482390be208a409c85f10251fd642f87f490fb240443e489f9176227a40ac8bb10291fde45d87f6918b239c46248c1920e23aa459c907120922be48388c090af241c42b48179222205a441c8b312311f6e47787da90f323bc43c484f91fe213a3ecc8ff0fb1220647f88e090ff23fc45746b591da1ad2237c88108dd21f643f846e90a3220c237484f90fa11ba18cc8510631213642783188fbf213418c400b8fbe002a3edc7db00151f663ec800aa4c71244931533f8e164cfa9a2c7d3268908e63878238a2b71c3c8ad531789aa4d42966c70d25994c4e1ae9316a61f1f0c98752b58e164ad2958c70f2561114e21984528f231c343c847998e1a1e623c9c70d0f25135e21a84d68e4b1c2c39247218e161c8238fc70b0e3d1e5e386879681370bc404d430f85d60c3a2fdc70f0bf5497e387925e8bff1c3c2ff45f78e1e17da92ec6e924b917e638785f88bfb1c3c2fe445188661142226c4330899496e388925a89ff1c4427f45078e22141a280c7110a0114163888504a40b130c90246c78d8e4dc2954c7c5262518be31792a8989f1c0c62753c1854a064c03993bf88fa4b1a9dec037097a4a2a995c04d0252023c995805681ef0cd407b93bb860203028f8c51523e14ee60ff8018a76f09ac12d819503220cd29dac0fb04d6010a9cdc0f51c3e09ac12d9359273607c29d9c47108f615229d8c2a925894ebe154833491cb22cc472539f854a07fc13992c708fa19441bc8072a73b1e0c33d42b189860ac29cdd359080e0b6c19a803300d949fe07a927ea723105c9adc02d26b54dfe905869ea6b700bc19a527fa4fe030a9a5c63d0cf54c9e0078272a55712fc288859d0ae949fe0068042a4c710fc90ad2b90cc1484e03d919ca41b09b4025520b8c9a48261538274a40f1d3429a484b86321ad493f884a84cf099c19a5205806a0af40385201869a0d5c06041a383460cd28f8c5130da947ae8f884ad095e48ba8f4c17f2705466e1ab834d0189466613783349b3f466409d8d9ea33338ec097902290a70c644348852901b24044065021a04238d471181271cf140868108123027a410a810d09f026240823f4c9010fd135de6bb8d790669465e21a8484a31746043a3918aa327464c09981451da9464e772812b1dfd4636176926291c7280450587a3140d22a645488e310e138b68c68ebd026638b28c6c12f028e41aa860c19327111cde39b8794a1771d343315053856e0cd270fc02b00850de617683e306f12c6e58d813b024a04fc7154b1b9636051c0998e1e963738fc097902688c711a423384630e9a2c6a7b1c70b25553a7617683789c7307fc13c45038e22140a6f8c1f503e60d5c2104da586ae010a6d1c26501f2010a58dd39b0cc523ae47586b488d711ac25884a51ee2128c9c584af094a487a52dc00f0449207645d881c83832c6c0e08a5a9b3f049471345199be2020c78844c781aa4d6a235c46b232e131c8c684a72326367c8c88747233614642cf8da29ae32294444451988d6463425484a72326465c2638d9f23221d1c9bf919b09563d248cc8d710946368c0cf905300de15dc28c939c91af235c48088889b3f11ac8c68d9f2582368e044909a9b3f11ac8c680871ce9367638880e10a051fee47787fa9017202c47f886a913b23dc44e47898c9e1b52235c4c708d61e2474e88db893a01723c4c4c7094612ac25484a711b638e48608789011242ea3c4cf630e82067c039806f006a00cc6ce874d1b4a368c9098789242936760cf8d9d1b3e481c904878988160afc2cf87890fae07dc1af8334a18348043a6920aa17742f43a690b891b711ac96088da9e1f14449a548db88d6127425384a90956131c3a084a3011242f478790bf21764e443a481a911b6430285ac02b008d1926324848491b714442cd87890a8e15cc325c711264d192632586490da911ae263846b11b6021c74e5053833e4daa7b1c7490e96481274ed1ef0e9a47a271ccf6b0e9a3d9a46dce9d0e9a3a5a235c4c7094638e485a8f6311b61d04235846708c614442ce854d0a8e047c0b2815509b248347498ff320a6006c04791eb00ad483625593b1241947ae3f387eb11fe23bc40587fb02160e2405650b5894642d47b1d1f1273e47ac25a938b1ec54e7e253939ea16b38e485a93af2763128c0cf9382a16b42d40438e9ca16b12ac85a920d810e37ba85ac4c70e9212a423a84a3033e021c750936b1d3d38e685a8087011238e28f8c8e923e212cc8f548e98952129c906489391d2224a9d7ce9300f23d8a9d6c01509094eae28d8118a6d7167c9b553a98f1e15e29d3c0fb04ca012a9d2c6bb0d921df29d1c4370da94e863268484a1f7054487d805aa72700ac03844c7898e479a9bec357083d44662c18534a16b42d40418e92a1f711d408b505781ea01127fcc1ff0445236e14282831d391fc642f87f0898f11a423184ab0952129c87d911902fe3fe47b58f691e92198c46a88db11fe238c40588a9098e021c0448def1e1e065c77c9057023e04cc02d849d1ecd415e235846708c6041c29a808f1ece05bc76f4ff9a23205fc25384a92726067c0c9920d23264df482b88d511fe202c7fc939f810e3a627fcc4a308d6119c9cf8109026604ac900816f1ff14e7e1b082bb0c9a09ec0078070a72712a42518089217e)) (q (ReplayFast.packedGroup 6 0x4faaa6fc64704f153764548536915b204c45654db887a22a4299441781ea101c2088417285e4d6c048940ea9b3064c9c154d7890e10f2a6ac0f905fe0302a69c47708ea53461b7811b299f004c13c46558caa1102a66c045008e035448853d7a7ae4e4aa65c09329930dbc08d54c789864e4aa62c02b0561530e1188607049d53061118225297f189c97348bd8db61c52404c61525f1165e0768597101222f211dc01926c208ec19a54bd819a071407654bb8cde52e631485daa96f180c2f654b5801e08a215fc2bf033a01ca2f8c45f006217c2a59c49d02d215223dcc7310f721dd2a58c6df0e3552be397933aa95b0f6474e54ab83da0ec42115413806e504a3c2c72b0f0952a63db83e90d0a4b32a53c6dd01d64bf438c54a58df21cd474e831d07c24b2c18654a3879a0fe2a50c6b90d7a159c280832d0f29527e33f8796987b1adc36284f098730edc9a74b6f814603aa5b6c10f06f12dae61c8b6f16da180c5b54c39987218443058c36987330f43038c38a93b1cc43ca51198a164462469c81311a54f062c084caa73f4f049cf549b8e6a09e2a4cc58d0995525e291865ca92b213c46a8662a6ab11f49aa857307d61e4aa48c82b10851ace12694910b8913e635984f8a927055428b8548a92322bc413548f89061522237c46f253a14c2a46c14f032e4b0aa45c4c1033e01baa44c19703e9521e42788869047208c46f4879899621e4445464988661922a42c4b9089d520e28d81b4a51f193494754258c9a5092a40c7351d3951fe140863d28ea518aa3ed293042d51ee00c80b5045151e69d781a9835201baa3bc2a500ba01c423b800f04e951d62bd8850a8e700942e08440a8e34e0c1f39392835713040d593828c9312ec3244683897a00c434153f9891e1374a0588a927f151be19f8716a4c716e4931546d892210f2a24c08f289151ae39c946987ca1e4aa05c0232815519e26081a72705519694e846e898f131c02254638b82516aa2fc02b275e2444a2f54618fe2015aa2fc0f91c3d51760708504a8b718f4330528b80564a2a8ccc25d23314f4e93893d2a8b312cc4274683889a1a0c22753af80de4ebc038545786a20c3a322c64500ad029e17980a6857b0af415f83348c87139c321545580564caa829c2b320a54ebe1f393aea8a700ac93b545189aa140a9fcc58527f1513e1488070a89b056c049811aa897087c00c5449830a041e2878106a6a3177c22941a5895e4d420d1c1a5034522564628894a88f03e49ad544584060cd2a21c849104a0942a20c08f015150fe13a8279046e0f8416045f1897617c2407c7fb101d507e379941ea87b0d54138543b854209d2a1cc047001e50aaa1bc0c10dfe030aa1ac19f09824e0aa19c4c3240a4d649c1543184060062322d325087d190e32286430da9508e24d9422a85f030406186ff061950b6047812911d950ae11182250bb20c3a055c013011a088c17980aaa8531a6c3bc54278c1e2a12a12c2bb04f5508e33887670d4d50862fc86cf0a014fce25793f286ef147c1bb811aa83f0d4c391541d80260892a0dc5150a2e3a72a0cc64704e9505e28e86d4a32f1db43ad91f1232e1b52a0ac1932795502e247940aa82712f4038538789864e1aa08c02b03ba06740cc940f9222010aa06c5bd087d502e26e843ca8130d3c187540787ca1ce43cc45cd8ba61732a02c5ab0bf1500e0378033066950062678500a7ff1a642f053fd902211ba9fdc50d02154fe62858532a4e703ec93953f789fa03929f9c5bd08b24fca9fac87710d54fce21f85eb10d621dc22553f187c23a729f7c51109724a629f1d3e327d54fb61348042a79f008c9e7538b89864e2a9f5c08f025a041a9f4c73d06f14f9e19a93e581b6037c00c4659893a017a32ac6550a6d195e26e8023092a196432b853711524e429f1c80b27214f860068044a7bf21ac286884ea51f12fc94753dd806200629edc1fb06c209e23edc27504ee07ec1b087db101e042a9ecc0e701514f5e238805aa7ab1f8407653d3914614ca9e8d35b00854f3e33092b92721082e056820b00154f3646088caa797053c96153c985460cd29e3c455008d4f162d181f2a787217448b53a98286006c02b50c1829e430247bc51b11ed4e4626e8440a6e303cc4884009a4e214340048106a6d749c4286810b0013002442753578a1a023c08553518bd6112a997c44b0cf221ee472887aa657098402152ef84060912956c40727214a9e07a80429203143c480526985420cd292cc4c3270547ae23e8274a183024c06149198c9a09da2f8c5f1089d244612d826b0669241e25e803700dd241601884332771234621588d08d0700ac95344f58d0613d246ec04d11b9240600d932a91ff1b7c97748f7897e4daa477c4bf275123b6028932e91d71c1c9ab48078252201a474c6ff255917b638385ec8bdf1c1c2f7443d885610f2220c42b088110ee215843a887f10ac21f436985d20da227cc70909f1239e38492688e331c0c38c471d8e061c7238bc7030e2d1c6e381871a8f0f1c143c347858e0a1e121b3c2e906cd0416028810482170144085410980a20422223c42d088d112e216844a820f014408342f785ce0bda17dc2e705f501ae027806a889310b422448e1878e496202bc04d00ad230e0a790c0917747ac434c4a511d12176434885c905f21a4417480990d2) (q (ReplayFast.packedGroup 6 0x55aab0cc2a72759430607a90c0ac2f065420381f4ac2b14442ce8548ac27024c08d92c307c603d4ab4940ea713056c9c454638502518a9a4d34909954fe609c93f8a523054c9485371ac2601149b88046ac2700bc01692731222012ab05c1972c1558466e08ca500f6332ab07cdbf199201ec651560d86d60a8c139560b8a36054c08b56098c8e0dac13b560781ea4caab02c26903fe580e2ea8224ac030d7c39155ff833a4662afec5eb11a157eeaca9382abf3115c94d55f788f601baafac0b3003157ce24293a3886a4e8aa24c121289151060909440abe31bc438f44ad885a142c256884ea91b15ac3ca53e98a365232089c11327d151f6a3e843eabdf133c27f54598a165162931c42b24c5069622d81a4abdb078ca9755eb81260452af4c2a7271d579e3968750abcb1ba417c55d78dc2575a58dcb1b2041578e2ac9542abc31bfc05e9456abbf0e6432d874eabbb1b6c30895db86921c5aaecc39f04260bdaaebc65b0e5a0e343a755d586964ca2ad5c3d32b55574e06780eaab6b1b7cada55d1845e0932ae7c6e505f15736319867cab971b7c17b55c9869a571e37c830cab8b1f241ac928cab87150c2d355c1817203f2adfc0b902e9550636f9540ab7b098411255bb8e5a4ceaadcc3e90f2d56de3958786ab6b4bfcaa055b38ea256c645988f2a9d753ac02155af8ed61532832c72f0f0d061e0c39064ab5b0d3c37e8221062156ae397855b0f0d1c963798724ab530f7421155a786a60c3a392c3530e4956961a986f30619568ead190250262433aad1c123027a418aad0d5a11e2606147bf55a18316060c868559f8b1a3aeaacec49900ad566e0968e28ab3310cc21a952c8f7f0d643df9346ab2f064c0a890fb00b60034238806eab2b0f9c022804701be131c07c82370669564e02380df2331179637885e48feb1fd445a55918ada3d8c021558f85fa09941115187a30e0a0c746558d808a18d402147718ee21b52a69c51702be534aac5c33520a60dac13954cb82b2532aa69c36f0231017e0ae94d300bd56262408688ab0f0d441855585899e0312ac1c2bb0d45560601880468aa312242a8557f80520692abec02b27ae0774036557b88ee09e2abccd710a6955de3148428a90f120400c53cb8512015a3bfd4870995147604993cb0a3a1dfcabad43709d6030aab9c00f0bbe113aab8c031089d16ae2d585f6aadf039c2bf81f6aadb00ac135825b26b201b29b7c41126dd55ae0ca81f0aad3025c0c88116aacf0d3c185556582ce0162ab1c303044555860b184150785557e12b81fd0445557604880f10189556e323954aaab317642e886d4aaaf105420886a6aaab1d3431e926eaaa712a4243940b26925262aa8c3470495553e17483d110a555362d485eea75b0dbc13b43738a3e0dcc9d6547780ba11c4a3b5207827e16142858495240d4f36249801f087918fe2d485b90c7e4f342f654f589ee53d2aa5c1ff06de09e2aa4c49b090619ac2a7554783fe09caaa2c8730af61972807c0e10a011ab60cf890689cb3fec254900e89c3139435684e096df0cf45b7554381a2239aaa0c33f0e3154fe47e871aaa7b004c062553b849a54e697b871aaa6f07fc11444e3899a138aa9ad49105f554ce30892f8909716a44255531806e12f4226552f86ae108aa96c0d90a054eb69d6811a836706cc17d444989621122a42c0d301354ca636e87189f3714fc37b87749ebf15ac798c3eb0f2d3cbe7af8f231e5e16e47984f5f9ebe16f42e08f9a9ebf3d7c2dd8f5c82e712740b94bef8a0652142804b998e060d2c06687de952307f423f802f00310e761cb839d07162fba546cb9917362a341be8a9097372e641c0838717352eb624884871d552e86047801b02164ca402b4b9f85d62eb4a968b9f071e2a325ccca8f17320e4c5d0552d975a0e241c38aa0975b0bb41758bad17320e84547551f85da0baca8f552ba1ee39ba8fdd1fb23a2115c90e552982d60efaa93c0d12615440605e9100aa4b11148fc429d84660a72333d18d0d11035e06b80d30031197e32f84650ccd548e9ad8018997732ec6358081191532ee03c8087197554860b5876b0a95547e0b584150ed60ef2a8bd5152a2d22362e085bb1d152046408888caa3b092417a821aaa3712442dc845d087d546639683d111e221541b155179ab232c403d8c7caa2b545403c808719715456644808118d1544e74180811bd9544621f950fa526086aa86c0dd0031458e177820723e14516387870d0d11440637f83109eef378c0408e0e9e873d0c7378dfb01023aaa7a1cf7722c601ec7a14f77810e01e47bb50eb851e0a3487550f7a202451414490f6a2030a0c13f9100aa1709f472d4ecd81b6006272cce590b823b32a84c7630df6152a45bd339116d541e01484b100d5541603c8f54aa07008ca6b5501850e0a041428e4ca8df1b7ca3754ff90aa240aa7ec45b08b246f2a7dc47500c153e622e845b236553de31e84a9109d53d60bf857482130d8408454f3911221b4a0542b584f209d41f082b50669154628584a710f9112e014844a8a97152c23a855081bf037c06a8044a9e301140238237250553be94e8538a9db1e0c2b0417382e6017a937c49924de015aa75c1a103362442a74c1550efd11260148448a9cf146c0cb8574a9cb0b7413a54e3a6ae02b41c48536a9c31d3429b53eb8a1a) (ReplayFast.packedGroup 6 0x11dc9c18e3902fe335c5b64cf18afe132a66bc1731ac601640b6815d19ae599467841ab8d8a1b04199802b1a4e06ac0448d2b0c7a5adc682946783fe016402e847108e611dc9c180191c7204345b6816d0135349e0448d26a6eb034c63b808918fd06ae261870d0e1e0aec326868881a7034c8ae80d31a2a06acb45938b01b6487c31e96b72239036e01581ff00ba4dd4238847328e24e0c9c9801901b6519aa63c43308c1519ea6394672d42010ab45c0d31d454eee07c93baacf3593c71341aba43a034e68a96932cf25ab40d580d321194efe28694f681a706ac069938b277d099e13384caa77f41f486b8da38c7a5ada06fc4eb0189034e01596bd277e368c06f80412d4207fcb45805d044a088c06984732895368e01584c10066368c07c968aad8321cc2bd865ead7b01149f68460ad671704a3e568b856e5a2a841c5c10b72420ab57d3492535519e11b8265298d06aeb5d8089090e06aca3391592d5e236cb59888910da4a6c87856afad5e0354b429382ad5f09a49df82b72d4200acb4556a186a23fe29dfd3bf2725519e04496bb00561304a33803327064e4c0bf96af2d42236cb5e56bf8b825a32b5ed03b22ce59947eb568b8566531eb5783349b47130401980fd06361304b459392835700ac23081ab01be53c4a6386a281bf5a1485a8257005651c49c180df0362368c26341aba16a00ac2609393035653c2b5dc02b008a1184015958cad73025c00c52f7a5ee1c5ab5bc0250b820a0490a56b585d60bbc1135159894a129c8ac56b389965a1cb58c58f22e506ae01581ab2d5f4d8c02e56adad5a43526d1c02b1b46055c9b1805aad5b02248b656aba81648f20d5c4c1035600ccb5156a9804a5032b53c16d00b15a96078809101855a8e132825706695a8607c9052ad3f056408d569d81aa0cd2b4dc1ff2ac55a6600c809120a55a5e078809101c95a560ff811180e211e423e84c1003209ec03680db02215a4e25e9393005610cc9b0868308be560ab48d34908755a3e0d19388ad1b18f490a568ba8ce00cc0ff805920a60174ac7849d02ed5a262c4935eacf359e47335687894e16242654da38056368c0d1430184ca0c02aa4c0130445355625e95489a2b355468a8daaa8c715eca31938b1b793456388870f08aa00ac22884571a2a02246ab50bb850a42eaacac4390a6d3556aca8da908ae59ec6aa80891a2559ee015843326c1525631e9494ab2b1154b3d95952d0b11c402e567bacf63a8aa3fc42b28fd099ea7b888684b30964133567b88ae59ec8ab8089216d0c061808222ad0715ec332568180a2143c9fe9448a6cb481c3a69364ac9f0144b27567f86de0efab3ec5c105021982b3dc455097a5652b3cc0891c7904461f1811103613a4e75484591d25565601593832b2a4e4ab3bc88111a9513628b944ca04f04ec0a08fba9f3f00ac9b04807900e3e7c09a8143204d3e7e4038f9f1f5958ee09d814721894a7e0be963b02f106a694f8056806700cc0d456758a1a04c429a567382c659c620883c2acdf00d49d7566d806e241c0cc93aeaa931c3c388803708a5427e24d95490ce13ed684f814702863ed284fd09f02823efab35d0a3028e4382b34c057264a10f2156c2ad033a01b2b33cecd00955996a05880b27d51ab6a0982ad05521ab425e80371d9a117c227844d00961c3c92d86d324e5480e22e84572405598e208841d2351598607a8e1eacbf502c99293a8a1d343a42c390e6acbb43740a18fc2acb73b34a0982ad0552241c25e8433005658b470f936101f2517cb1a96598e1e114a766c26b04da504c15682a9120e12f421994c500564d84b1a84530e1e177c7665657805659562308046aca712a42655651894e593e287884ea96b08aca5a82dd00e158f612f963ca8f313040159478ac9b191c1528276a50f00ac943564b8c8e0a949d643c185d60bb41e0564985e20bb408d41a78982069c037541784ca010a28fc51f282d591e0159056a7e309e49f88274ac3f191cb0f5537860654dab22c4752c87120c338419f8982067c0395641802e088ab1fc5030af958f617e822aac77024c08e563988e211f433856378dfa0c32a01d359280558d638880e1066958ce1d48278ac63126c3b9816b1e1d58be4408886a73b12cc9ce4ecd80563b34488562d81e2387aaf6c0d501f9577e181822aa8fb0094a3e451d829e1472aaac28f2aa95476010951ca7c7008c9f153cf892a4f3a9b5c05126d50026028800897371b84aef439d873a2e6a5d0c129174153de24594f6a94f0d2ca5355d9895252629f9c02527e5195e2368656a9571b84aec50eb850e43aa9fbc34d295500e601c93f6a8c71244a31539180464e4247fc2e711fd572e1ee95ec89630cfcae5444b8962112a832c3d320c92eb62498bacaa431684a905473892251caa52c3ad294952c619f94b0a95f0f4ca5742bf89860afa9d4c497275123de0cb88f6a6af04b49ab48eb8c0e23aa90ac491242a10faae4c3b32b9158ae3238e388f8f1f1c99f510186a2440261cc6f9187158a606c864aa62f1c4498b53138dde4c4ab13c15f06de4eb416f83bea7df10cc9f756258a2e05542a6562383ca53a2b10c2690095157e285855eac3f0dbca678114ac3b024c9488411029e532c1b784832bd609e41dc82770322003c17f823aac371bf42ed556ba0ae03d40a79371255a)))) (q (q (ReplayFast.packedGroup 6 0x21cc43588750af6213c3f886650a4e015a28fc51f0239534e7b884571ec951fe2388574a89f117cac052c981ea4b229cad27327a1357e0a395548ff3170433247ed803e050c26e93cf2752195623687ed253a1fac43784910ca9036e00f85470a9a136408f966881a744041e140a781b645b406d80d30926457405390f10b820a3401587f908aa117422b916b22ae12f42f8844f22de179c254863d0cc22354440944f0cf11fe614685c10056007cb46938722dd029e06d80d329a64e548b7863d22ba0a3c8a18493003e0134042908d2dde40eca3f8fd702525bbc81d808f03fe357c6ae915d085600aca1a96a1282e45a407380f32ca2562c3fc80a72abd51fe8ae808528fe4232a69c0db22ba534c22a845d2df645aaa69c0db01a6534c6af8d5d003e00acb5094172e1603cc8b7863d2d1a498c2d996c522d5534e8ae8085211951fe07a96a089874c5cac2850081b7036c261921ca8cf5a5c27f86bd099e5a94aae81630619130eb86943501b6034c249801f050e4864b8b94671ff65c64a3f84c3270605fc0c9890120b151fe90c8287009a487cb75947f0c7a416428588dd0326485c0a094d323395c666d48dab2d425c2c079921f2d5a18f48f3921508b21154b7d921aa8cf36a46d5802b28ce415c88e8455253621cc9c3857b28b6487ab8bc0db2e1a36a46d5802b0b6616e42e0921b223a4fb4a0b80f32d8b5b14015941704d24d64b8ac1fd04495c4e800905d120248aab56c02b282e50d42198d551f3e5ab2b88d0c92e1f170483d570d81b6034c04190c2ae1700aca0b9432ae130dbca265707a49616f489857058c7a4a92b81c5b90926007c22c95fca9c3137428594e0ae0305942a556ff82861d1c93756fd9fe6116480052338926007c919900520be16e40948644adf700ac93a56e5a24e5b9481856f9886e080400c56f78b8216e489156f58a2e0472b79c6f50bc55bc63c388b7916e1652b6ac4a92da9224e0b5854a8ca3194413a44e381d6224c27156ef8326368ab71c34d066951f62de947c90d321bcb5440db810e034e434915d10d2034cb71959720b24874a1a938b2aca036cb7553e38a1a4f8a407c80f01595bb617f80c8add70144a3f850f24315ba63a682852dcf525490f547f8922447490c947f243d5b9631e964f8966593ab71c8691d45025604a84eaadc3167428888eea8ff12cca3f4ff5aaca46726e6c02b00d9368eaa5836f02a6120c08c4d9b8c7a502c95c90ba90d3034c4348da308ae50d46cd84552b2e4b046e6802b20ae3fd421993610d053fd6243842b23ee47d48fe90551fea160469388a32065373622a91fb1b9a1a0a456d033115a4faab6ac63d0cf1366e22b84550056496402280fb03ba016c9b194330d06366a455c8ab0cbd5aae0b08058a35f502c4549032a3334a6c2e0828b2da940de0b081f8a067143426e812d0a65368e069886927164664a1a92c12b2e368c8b39169090e10ac9e088872076349c8b74da3ab2e50d4243842b1b46559406d903727822224443886d253640cc6939132a06f46bc25490369b47565c960956501b648fc6d1912aa333565ca1a84872aca036cb6f9245094e16048cc888909954666960848710da5aac6e68dcf201a44c495e96612d5211c49259471270606648cc56dfa58248f246bc8d709955b7693996dba332010a15fd205057e130c175834d28055b66142874d0cbd40deb6c863d2d6e40da06dc0db03fe1b0402e847727e15b662868051090e10ac8d7863d1a4e51fc46a90bb21fd46be89e91af2daf4a6c2e082812dab1d34b6056d389b2152a434c0d310d2115422e84571926323c75a8e9500565b4625e844f120e17cc0ce81992d974664939804a90d321a473346178bd6185ab64c74d026614d29e0c4a727815af63dd92ccabdf064ca74486980563adcb6595ef01a650d401594172d4203d464996bd04d2011c22f8869191e50ca434c8692d915b3e9a4940aad93121cb61ce111d663ac4b49d693281557be06996c302ca03d464995ef05e20bac06055ef81a65b0c07a802b20ae59840b294352d9209bc12e845f26b201b40f883db23325a5caf796a4ad9b14fc1e156c39d6e00acb6196cba70e3ae46d18e54ad934e1c35156c381a65a84b6196bd191e00ac64980f3282e5b140158269008e03cca0b935903ca07740fe96c7044e18748298244ad8f578418786f90a955b0e64780d300565a8464980f3282e5b0cb62d05300d95b0e06994352d42324c015941728665af41348047033a078c9ac81e503fa18c431486a5044e54843b5830509e21f5c3658798ad7b324c64780d30056505ca1986a2ad5b10cc25e9413120e06749ac823b04824c5c22956a18056505cb5e8043086612f46aa890704ae3e7c0ce9402a82f03eca0b56938b024d22b45c23704e153be1ed8420a8cf00acb3080f504ae0994b5e9359120d518e248843f257219929dfc01301814dd631e84af109d36e63ea84249ad7055c02c4d57a816137409c94ef10e134c626e90ce9a4f01449df4d158c7a198a66bc8cd11f1232e02896508357230446588ea81a7345406981ab191636e46ad8cd71a7a4a6ca31887299af1b1436083330056519a0d5c0d31aaa1c343888d15090e4dd40d58d6b1a12355c2528cd71a624a6c437888b2d0e132c02e8d650afe11c423a857299af1b0402c805d08e2) (ReplayFast.packedGroup 6 0x418491485172ad65bacb094ccb896a139c082801f092601ec30c8dc10fba332a909c7492d81332e21f88730af6332c32f4dc18c3201ec2088daf1b82124c56291289b8336bc00f84930fba10fc435887f10e615ec30c807b0ca610a4330865f08d211b43a38411158a104488f82a701ea4dbc2ce8bb1172215fc89087a100d21582562c2a724160b8c0fd97328fbb17042dc912e8c3301ec147919d051a01ec3298429003e124c084843f10e61f7402a912f1b5e44a42088163158a0a9c326920b01ea0b8c13b80130182091c1d686190f562bba6d7c6530d3d04262dc828d225d04162738653003e124c797843f10e621d42bd87f1020a36bc0848dc100ae047c208865f0e820efc1b78efb02523b826e0c1052d41195e3a386570cb936be082801f0926194c2738f2f087e21cc2bd84b505fe197c7bd8ccb8e924672084c1050ca6139c79784292d42007c249843f10e615ec27384b508222ec432f87412ce64b9c5eb87ab1ef5041600f84930ca6139c797843f096a042408282ff2e463d2a082c109096a139c00f84930ca63cbc21f886f111621d43f888730af610a4208810500ae198432f873b023e11b43a08bb1077e1eb41b0836f1dde2e847824105821212d4273801f0926194c797843f10e24a74435927108520a3479a8ed900aa04140b581531e563bcc3a3858d2ce904162088acd0d3e0a9c326961904ee0b8c77983610082023c0f8817f02090f063269618821312d4273865326fe139c00f84930ca63cbc21f810905fe21d43f88057023e003c00980f5008609aca1742ff851a0a3c7904109896a139c00f84930ca63cbc21f886f111621ac93888730af610a40b184110ca604245d8865f0e761a7c3a0857f0f5a482c1df967107825a5c665820306d60bfc19a473b8cc211a4265410982c61044329828d00aa32bc4a580f52c3a07e40f88ef30d3e15fc0bf82a70c9a132c13b84670211149e18193be89cf139c39d8527051a2b0e03d911c8a770bac17683b88a4f098c273828f0e7612d429391a926ce098c314927500964a24017822305d601ec6e0960d24e5149e13184e70e76124c349852708220b8c56192130c7a14ec439857b00f636bc3a395850cb9484e03d921e9587098c273873b0a4e104417182910d26007c249816b26ce16cc314843f10e615ec472807b243e18f425b934b0cba1e8402a8ac28a4f0a3c90944e789ce1cec25a972689cf1a4c00f873b00f65cb425a826d09ce4674208955501ea058c0f881f9008649fc006802f005a1364a6a80c1286e51b4175886b0fe6149c2d184eb03421b1419a452781ea09b4021802702c610440f8817f289e07e42ce88bb0a4e01aaaaac493003e01ecb9888730af6589caaa863d2d1a198c2e08747223d589e00f849310ea1fc402b807b2cfe1704b60968d242a1d04802863b0252589c82f567f823e21cc2bd84111f9a449c094863d2062198c3a0967e89cf007c1bd87492e6a03d4a278043001a004401684e7243e5b046af911eae6b1d2400f84932e6221d43f8805702825b047e65733848e5acab98d29b22394efe9df9562ae5f18a4906572d84c6007c39d807b0d264d9c2d9968d243d5cae31e971aae53059493f572780f64882b92c0f524195b062e096c125355c6e3a4814124dd1cee39d828d1e521cec147826d1e9632fc65e81ff26ce583431493708e77007c39d971aae47007c24988750fe2015c439857b02823b6477797218b821e263a4865e8e7709b400f86931f0a5614b46453b803e124cac2843e89cf059406082eb0186139ca1b942f06460c741a681f903e2167429d853d036e1314a2684850e761e22b8dc6931e525afc7c256e584da03d4021920d2da718a452d55858b664d9a952d6e5224136f60a080568a4f0a4417144b58d3a36f425a828d0a4e117422a971f223a199601892768a4f115432a803124ee44ba25acdbd0d3a5c6cb8c845d0b721a5422a801f09265c7c90f80310c7a415c93b92a51ff6447446c87ed11ba12d44379217023e110433296d2896b3fec00f84930856167c2d09219242e561425a93a9028613742934655ae3e115c8fc45278caa149ab8fd21b08b2479ab8dc69d1b7a3e0422e8f70ae1b115413080470062534ab77d36124e536f634e801f0926013421586952e1a5c6c6de828d051e01ecb7b9127233a10fc31e84b710e621ac427857b0cba1d04919911f28b2143489096c5206148ce2d0936f02d65c74a904dbd883a007c249807b2dee10fc90a887310ea18f42bd88210fe2449c6de8dbb0cbe015c3a0811f2dde4674b3883bf05e60dac1b7821b2466091c07a82ff27a15bbe3a68141244e5bbc802571bae1a1a5434e8653003e124c026842b1e5e10fc439886b10de15ec445971b051a0a3c7998f271e4218f4ac596530cba3cac2bf874126de05ac2a5971da20259c2b8dc01f0ca65c3434e8f2f0d2a485431e8f84ae1b1a7420e865304c20b8cb8681ff05460a849b3822305d61bf493986c30bb55c36130932b2dd6012a6d7c2611b5a36bcb86571980f6486ab8bd35b04755c360ff82a30542563c9ca56ef8b424b22b75c03108c15b160cb815306de4eaa332c7410ed619948ce88df02825182b4bd69703f15a861468f26ad2f03540fa558b8c7a525eb29949729ed5616a39955da42e13747fd5555a44e597c8024527809a)) (q (ReplayFast.packedGroup 6 0x3bc2082d3cf254a124c00f81050fba01dc042843f1eea21d490a87f11ef2015c32681232c323bea082c653279e10a495280670926007c841843f10ea1fc402b811f081a3c4483d90c7242a432c56282a7020a2e440348b08881b4a94033849300f64efc7838cab19522b14326920b054e10042068013040609dc19a83a501e203029e8cee110ea04d4a3053cfa54a007c9e78d4f00ee021434985c12d1a3de29e7d2a500ce194c00f8693277e432cb88968ca77f007c03d8f072d7e3c6a952c6531ba237849525393acb6595a9b9c2eb05de088a9b8c6531bc3514c30c86291bc14a966e8802b298a0a340338493003e10ac94593bd054a11f4260806d275a09dc1b581b101aa010c123826d225e16e421f886b26e202149525371a0f25c0c8434de184c25a6c6f05289854610041714de184c218640ff960d2b1e088c17583050bb61b0c36784370b5a4f449ad80192a9652126e8cdc700ee02147b84dc780ce3c4c03d90c2855f0abc19a4d4f80ee02147934d45a51a1c8c378854e9a730bacb714881854e4e12100c3032bbe558c0098201257e031a082c401020a193490581ad04ee004c06a83a5074e0302082d4cb09064eb2033c067020a371ca09888125120412440c8812e3d0416033802b020a371ca098d3904c2595269ccd4500ce00ac6e3806d03324e4c23e9413020a0ab4a628493264a352c1238d3904ea07ecb594d4b8056504cb2a4d4580ce00ac6e3806d03324e4c23e9413020a0ab4a628653051a4c9469c82e3083a1a7a69cc2471222352c69c97031a890416033802b055a04141368dc7272611e434e8d4f2df64fb47cf8621258a37449394d4f803e041403394c504da371c9b88d4f005601b40cc939308fa0ab49b993be9a9f353cb5f8de0a77f4c94b6e5371851e598c171532585da0bbc13d5269828e04bc82d52158c7a498a7eac1992841371e1528066820b04143cd80670ca6531434f488188aa117432a8dc91b8e12f4b3380fb2cd919ee1a4953a896b1e0c31e801f0926161c8948889111e21b44728883087e4e7432d82910f620fb41714105896a19ec0338881020a019c35694c5242922063569435206912d625a926900cd12d6033826d2cc25314a1a867b0e8e2204b2f84b52d823f5225ac747003e124c026842b0c7a5a3468a85c111aa516425a53078b82518a33dc67b251311549438066a42b487c8fbc45723f940d690c845723ed19ee33d928900ce007c81a92150c760a9496350358b66186433d487d88220b8a33dc6932512019ca1a86ad117619ec8999247253621bc44584932252487a33dc067286a22ec00f84932d1a1704896867b2252447233dc783003e5a342e0863d00ce00ac249804d0856222444788870fd24d0c436887d11ca593c02b8d1528da142433d811f0e821364148939300da11c40c9854f20694a4619585fea513019c440926984c6237a894c5870995237e3f6939e91030a3c146806704da43f43f6c4110ccb0a94171466189264ea499293908a77170433044e7a4e6244432b44b5adfe3f4a259c5c1279d11be1df9307077104162598104842f4b9c113406780ce57a425a406789ce14ecb7b911d096a11bc00f84931102091c03380570fde208410b81fb2415019e033888104d612d4b8f84bb08aa00c422785f50e1e113482b846f023e36a47fd87ed0252485c82c85172ad2244433296170b3a4c5a440c0672e3e1154ac046659b523fec19a812902824164948919c8a771a4c25ac53b096a019c44084550cca5c7a440c067096a14ec44085d704c611540ff920d2e4a088c17594572c1a4dc2440c619096914ee93484b4815f21c43fe80ae89cf019c894853a896b12d432984e70d3d14ee22e807b1f01139e2739129243e1704237806708aa12d4329801f092618f433088d511be1fc402b811f1ee212dc29d919d11020504b9290069103467400f846f0c7a019c22a971b2e4a3fea29dc88108aa104429d826d241a4a24171960d05220a8433c92730bce1adc361870b0bc618e2894c06700f6534c561c26d289d139e5618f2888df019c237845d051a139caf4911c89cf11bc30084e688df0a3423786932bd244ba237c28f225211bc8ce537f8dfa515a237c28f2252019c22b91a3051e0a3487e846f231d44a625a86530d3e44a40ff960d04c6019c22a937f04460bac9b8cdab26e14dfe894926980ce01ecb86446f84c6513a228c03108a104163a3863d0926013421585830a16516423788d508720412894c067051a11542088d3f1a8236be136804b25120b8c07980fb2c1a49a2665d3df2815139e25a8dae80cf019c27384b51995370607380ae999757a46d7478984aa195e15082e28c3307fcade4109a55a4caa082c63d0cb9019e27384b5003e124c082807b0c32019c3ee843f10e621d42bd87f100ae042420886568213007c249806700f61f7421f88750fe2015c439857b0212195e8ce81410f12401a084c07b00ce1f746d7801f092610fc43a87f100ae2b14665406780f60a3c8ce807b02120a3432984291b5e44a402a801f092610fc439857b10d60a34026842b00ce05ac7e68657223d019e7e682a70c9a482c555961903f6019c818808f0fb1332e7e6864d025258648184619896a139c082807b003e124c02986191b821f7421f88750fe2015c08f8ccb235204bc0a3960f2c22) (q (ReplayFast.packedGroup 6 0xa94036869d03ca077486593b30d961ae42784fa3800a1a64778d3bd08c1377620e85a103f137267d1812f028e3eb2698cd311f7935061ab80d50c521a7407e95df2b512efe1368460971b178437e86fb2a79081e9de800508c21a643b8810521aa021490e4005854a00ac0028771250e42d4135806d00e211f482b9453186a4c94103956d008a1adc61e81e503ba0c442f093b31b9235042de8b8d177d3726002802b250e42d4038847d264a3724ab64d3d805601b40f182e2986b4a2c15291ea977f30d45668c2d0a5640225c6cbfb159a02946164005854a0012434c8692239001694394530ee2041401594c500e200145c68d3d005601c4260847d00da514cb26932522060f8c19981b12c9602145df4d3da98a1dc40829453250e00ac0388005171a00ac03884c108fa01b4a29964d264a440c1f183331a7a4eb40d84b8d88fa504c86a8085085248dc89291ef246209d42de85eb0bbe30da002c00528264a1c3b894c5216a4ac45c64005a8264a1ca298771020a124ca6290d5242a44649c98247010a48dc89291ef24620014892947d246134f67788d3c977f34141448d0c971b00ac03884c108fa514ca62964d264a440c5c68bb9280e1adc361870b177e17845dd8677176e180c6ee4005800a4fca90ac493003e4852931c4130d3d485609a80570fd621bc04291252d5248c288cd003010a3f123b8c2a50ee2117430094132e3d440e015806d2c9a0f8ca665087851a18f446e4771a10e4ef432a475f8ebe1dc287fc3a9023543a636092d8a19711ec23893b3271a1532843c455250d2a5e54c8a5f0ab22a5a841c0d506ae03f26ccc4571b31417e08e817aa0570954a0e5027a57e1b3c2785023a906046a802d00d2cbe48f2785c4dd2479370601493f284bf098452d822b26560bcc6e0425584be095419a4dc7a81621c494e87fd09ba5994047903302fe55bc0544d199b8e3462783c3e12a513bc6144919c9a3334647c04e1f887e10f42d984d9213d374603d80771f75371e68c97189b3f01ec6cf4dbda9364fc26cfc077218d353e03d807721851de637687789a331a6420b41a98926007c0a381a91a3134ae0b1841103f134663a591189957120c2a744179a3232aa084c0f50212105a68cc10500f64872655c1051f0514e63a585389723053c0604b0981ea012cb758042958b0a8cb04473b8ee6126c33844a38d8a13aa17fc4b70a1e062ca7642af8ee6427a0e6c26126e618640ff822306021bf42ed86c3086e1b242d693f104ea024c1519522820b073408280670926007c39d82af298a0bfc8ce8b910276015c3f5886f087e16e490d42ff810a0abc01594c50e7604140338493003e0bfc2dc92152a36498c439887510de11a42bd87f111160a9432f8057099601c43a0811f2cd615fc238847b0a990bfe0e6806721a50abe39d81cd020a124c00f82af05fe467409d80570fd621bc21f85b900ee3dd217fc085055f1cec0e6810500ce124c00f8053055e46748638d171a3216e421f88750fe2015c08f82ff1b3e58ec0499389289a0f8c251826b122203c4130942e8947346468b8a590946118252cc047288e012a251c4330062010c00c80f101f25112157c73b09461cec0828067277e01ec1578f072d821d2434a8f1c8e770414146828f233a0214082806720ea07fc157802b054a04420e6c1cd1ba212d6a2986290c31128e0338493003e57a430c85b3087e21cc042807b0af62b12157c085055d1036a0f87230dde089a157c07b1e15073608280670926007c0e684b5055e128c88e82af810a12d415794c5039a04140338493003e103494d85c110ea5a343f890a31b7a3f1a25ac2af039a09b40828493003e12d4042919d027632aa25ace1f01f258b401594c5020a019c249801f081a4a6c2e088752d1a1fc469590a31a52015c9d7966b025e11e4815809328625a3a157cdc7055e07340828493003e12d46a78dc6896b4a6c43a87f100ae04ec8ce44a3a53621d43f8805705ff409c8ce42af810a0bfa155c2ab055d0bfe033807b1e2507361368105051a0a3c0e694c52516440c25184c1233a43fc34e84b523510736033828d020a0a3c83a807705fd041632981cd1bc204120e6c01f0926019c952810516121cec77896f7087e21d43f88057026a0734b7b8653085253145db8a5900824e4c8024ef1a98a2e46863921521951cee0428b09020a00aca6292a500ce124c00f9083087e5a34439887510de421c2bd87f111160a9402b96c10e7601c43a0857f0a5a11c423d80db21c12c26082937117222c2408292a50926007c778843f10ea1fc402b8135024604f4a629023200b5a348025023a98a5a34913970920bd3bc62e08b91223932ae02b87eb10de5cc25c8c085161304143298de1020a4a94033801f17225c3ca628b089723041401594c5254a019c249801f172210fcb46886f11160a94038869d0946130487484ca9723019c2e0907c881b019c83e4105972201dc5c8810504c24a94249801f0c325a6c2d9840c9723041495280670926007caf486190b6610fc439857b158a01ec584d68d21952b16a2d8f1a87831afc3914105a54a124c00f93cf020a0f043ee8077081b02149e8843e878304149e792a500ce124c00f9083087e21d43f88057081a431c7dd92150252432c1e09022881b4a94033807b277e3b5c32681292c32) (ReplayFast.packedGroup 6 0x340c95d8d25158e344cafc88730af6170424582ef0516516c9058d289a7b00144584ced885605cc0ae8d1d199633b2634c2ef05da32a40428c691a5b55ec02e421980420862440c2ef05da2202683cd991b0d33a617682eb0e821d343a38d0b1a5a104c1dd4ce785de0bb4a6f4cb184c6089a62ac26126e52b1e17782f108664f7246fcac707122ad2458cd071162021446f8c7c986b1b94af34c278a2e592246fcd51116b4aec05348b1996201fc6834497892e124c8df47ed82723a1a356d49105ed12d624884b48ccb115c08245aba56216ac2ef82248c2f11ec2a745fd892640122a8c4890aa222249e0456189ba02bc21e455586a25b1a291c4892bb1068e049969e821b4ff49f5403386920932002c00504c2237c002802b054a5a52002c033000a3622019c005298a04346ca8033021a0014a6293bd237100ce0868005298a068c7f780330a46531400290b3010a471a0d1d4c5000a04340d18523a8ee3a3a0d1d4c5000a04348878443238e02148598523051a479434c81a28a4753140028085216650d48ef848d00560a94036817f03262404827410d821a00ac9b084c188f24a2a086d47702190ab6245848923b109ae097801c821b043429180338066596c01582ad2cc24e6c488826b2822519a019c4c1006651e418e945e803b00749e541a380560a94ab69654821b068c08682a52ada352a25ac49909163a0a0d1d4770345111e2459686834712d496c84b5088e0a9471e8ea31d6e00ac036817f00e213042578e111d6630d42c48555040609ac0d18e292892143c2b0458b902622d225ac4b50b160a94a0986168b174ef48f344b5896a111c086858b054a00ac03884c108fa01b42f58443298a02142fe90d521a209dc34d940721b216942c3878318a9162e25a8447054a00ac03884c100da110c08694c50bfa430c90c85eb243a1a6c2c544b5821a12d490d4561901a22c434d85608c2f021485b458b8b4a48842c587831e6231522fed2b10bfa010c18f95ec8aab010c84182e28a0b116c30b44b5810a434a223c005021a111c31e84b50952122c2aa828d051614147058e371ce609ac766928b054a51e4740847d1d1210b49d696811c49155600285548a0b194c00294c5051a0a2c73992630cc9111e9de8005021a12d49c4848b0a0a111ca2d85bb0aab309c7274447891612a446a857b10ee223c35687ed1c6e4294026842d08b653dcb2985eb0aaa111a3f6d68708b6021474046ad9d12021485645059d16021485744c7934208444d744b5a3863a0c85391051fce16ec09a9086821b51dc08642a981b21412086c0051d0a148c263826d000a04343f686ac821b148c13687ed0a4600ac1569435098e194c002810d0d3a339c93982a900da05fc0c99119096a3f746af8fea896b126425a972b1abe476a673c02b04da010a291c523000a3a12291c523000a46f2613c08520ed1ab6147828d21f1148e00280852151131e002869923a112d68c189012081086617a8218821b043470580211c9d043600e801b1f950016002810d28a6596c23084b5021b51dc6134005800a5154263805900ba11c408681dd2705131ea6284c70d59001629184c7000a5314a3b8e5c986730cc8918459222130ce22b845d222d131ea3b84c7184e515407996ad04c200ac15680052caa30cc6478c932db930ce1309453005618849d84c278a46001472a410d984e0432263d477098d0436881802b00b2017424e8c3300ba11c4a2a938301aa51c4015847300b253140d8810d00325be42ef945528a6440c01584612bda114c1a8925b296a1af42ed4c33834e37840bb4c2784da42d4015804300ba11c49c195ed06a218a411544c7800a3a8c1528523000a131c0158071098201b4a62826d008e010c72a95ed1d6638f4314869d1a820c74b1e85890f2e169475d8e770f060fc46134523a8ee148a509cce919ce0cd245dc8bb246211648f748bb88ae117490744c78056504c0368461098d148e29194c50d5b001475c4523a2062eb49b892bf0d5a4e4c94d886b0c7a17041049103085250d4002842b005653149de82a51176118403681990326141461985231d4e593c7134523885618f494d886b0b8208242148a13109e21bc44588730af64e3432e84cb05161d0429185550d3e39ec9198ebc8d5b4afca1a8005085600aca62826d0d5a22ec9c9863d253621ac152806d032634f4b3c8ea69a7b4afc015806d03264a6c437888b10d618f4a1a800508564e3471484cb0516593c693857f1a7a39ec9b78ebca727440c0028eb6a71b0094b5f52bfa57e4e26260928aa57f4afc9b8c0051d46001422b92d9a77a3a5295fc0051d46440c00294c517aa38f47598eb70b125aba943c6c30bc1440e943826d1d9a118400292bb054a191c9928c9322054a1e943928aa54b31cc6388334a50f12f401586992ca948de1529418a42b16f4afe4e9b88ba3ad2749ce9308ae117474d4655ae3e117432a45618ac21e0c75d51eb8b1e16047205005890e123c7524ef1ad523ad25eac4a9094e3b225dfd5870095049673e81251c852cce5ea8b330c162f5a3b8d6a90b7a543a103c1292085001610387712cc2596c5df80048ee300147788771040e104413686649f470664b564771840e4e7c3b881051f4647ac8029131051246928f5c0051de2081c1368fa30056010c88cc02b2516))))) (q (q (q (ReplayFast.packedGroup 6 0x1d348ca465195062cd41d18b8282270d441ec8a91083e07fc08990e905421942089c3d9152254bc96187d502254b0e1a883d91522107c0ff940106120bac9d1935b2be92b7e32a8d8882270f645488351083e4b0c56f811305be001496381b508fa4dda961d34f0dfa186256fd2c306a20f64548841f03fe0a84a00865115be52b2961c35107b22a4420f8d3921d21adca56830f269e4b0c24182df258d2b865708c77192e04fc6414ae195c235e409d8d1e95c304f40a38d0c95bf2b7c9614a9181ea2a4256fc47f090657d411f92c694cb29945708adf0aba2ba2570c55b0ab22b82532ca6714ca155c5375447810e46727bbcf771c0d511673480811be9421e8438ee4a85f50bca18d513010e5412a17ce63229201ec79b5425806a01b224cc49509323a1aa10c079010e3dc2548c3d906a20c3c35c86b7295a1bf40ff82eb1522005469e5187a30e0a141438e729523078c0f48351061e0f6435b8d390d7252b45488116a82b1d340a284dd15b5504654c8aa10a522a52a00c351061e1bf4ade483190aa350214cc3cf05920a641b188571061099e2458266a7a7122428688ed0b024f4a9fec0f50a394f8ea05886f11164dd28cad19d232a39cc002807b1e8d46568ce919527c6041473b485184c22c223bfc8510efe213c2bd886b0cba14a421d53e388b611748be5195a30a46543328e7ca7bf0a9c48c53dd8c52409a9e8ce3908ee01729e7c171055d20ce11b82c0852f20cc14b5183825a460a3c5c78b07ce15e29e6c477291d061ead09025030e3bf210dc543076a1dea10ac64704ed000e10d800304291cf639e93f0a79717042dd91d6a78342842dd9074a6d34da48e753998ad25172983c49125364c1c438846d27314c1e012930694af1ae436485e2838307040e381d514ad4efe06a93bd8ad606c2842d3bd210a16f485853bd8b7216ec83b53b98c264ec6108912e8cd71d6c335876d2be54ebe1ee8420a75b023c0118129255e4f329cfc4912d651d3e396874f273753fc99d531d845e0b341284c29869e571a5e5c2371851187630e940487ff0f4496943fb87fe0c541fd4bc98f7a43da586c6df263a51ba583d2ff28dd2c165828bc9160e15745e94b0597962c142ab8b0c979715642ad8bca9cc34694a8090b71cc14e4e8a180051e954e4609e81351fc122b624788ac986b0e2461a5033891e40ca9c4c48b28b534562458d14a35f123c8d7537589124f029b8c1b92d111a0eb3d8682a64b123c9f14ced82ce33b255ac6eb156935061e98d40855b121c1564497891a125a96cc1a12dc1479624793909b6f03848f240dd81ba514268bc8b11a2d1f6e5098db68c7f01443ed45bf8b7e18fa95fc02b032657dca0a52b182a20162950c11f00b14a2e2ac91a0a4c710b49ba523384d2513a907d2bb1a1547be0ff8dbca3cb15a4a0051df8e8e1d348d451838046371a8b9c2eb069e4d6289cc0f502c607c2891c14325424ea288cc0791db921eea0f80c08cf355fc43d8678a22f11d4238950729ea112233cc5eb0c7a12bc33c5111874e09e2881c2d5184115860118560a1ef1a141f48792a1d7003402350b7a1d643da843c0791fb1420e13f8287227140167c4917300f23af27f7cecd23a13cc63ee97069cb70f6c1f381f698530f9cb1a4c01a296459c26e8fd68a030ca4369850088df0b6c1aa94ee863b0c7420183e108dd2fd65fa8c29072230025fac399073e2fd272cce5b1cb13b36146828721d93a9e8e88e630502393a72dc5b90b7a396a73dc2dd2d1537860f580448c9f191c32785dc9bbf18f424a90ba8bf7065ca7445b1847a16c42fd4dd383fe5a626ccc0051a31364e066954f2a7d33d617b9491049d2ad619e80a305f506ae38385a903552ace27680932776128c55992b326b62ad405e80f1066a5a8c0fe822700321bec9d14ab589da024c2518ab3256650dc9d193b889471adc2514ab38da61afc2754ab1826233d2546c12f02823b521ceca8d073a2ad4558837f15652ad61c88385156935ee73c8e09025a388a6b4cd69248216049104b8fa2ba399c59ec07b1e752cc65c78b3105922cf25c7c2cd05a62e3a6b4c5830b0e485a6afd2492432163491c4d4b80e20f9c0374d479a8e59747214d479a8e3afc09a90149a8f04e409e8e169a831cbc1b14d3d844a0d3cb51935b2d7134a626a80dd013534763788722998b22c46c04c8f80f632f2509ca1300f6323c6738cc4991f001450980871ab92fce23c807097e300dc25e844e9427323c68e88b11a5202049608d250d9a1afc193832506361b4c19482ed05d613cc6738a131ad2374c62a84dd1a8e55946bd877d05ea2ffc5f8874b0706377c20e8bf29a53339c68e8cc528ee029a692c16f1a2705846894b9185d60bc407a8b909a3b339c6c94d138d7e1b4c17582f109d6031a449c7731125127e24f92bc9a1f059c9ae4d0b800a029a676c2ed05d633b2681c15100b533b620883b899d3191c9924ccf85de0bb4a1248df85da0bac46f8ab2995314442a748b191620b0c04480811a1e32a467380a698eb0e4c5a34c69864e0c9417782ed04e609e432682c0916334f4634807f1a1e34f4634807f116201ec63a92bb1a4a122c5638d1318aa340c255804f2bf2115c438929d1a52342c0b996a71a3a016466784dd19d2047c676846d0a6d34a669e8c6900fe22c403d8c7518aa) (ReplayFast.packedGroup 6 0x1556a228ea480e715dc1ee8651020a044c07a811f0aaa372402d847108ea01cc08c8e2f9c5e390c77a91931d8e02047fe4ef59e9a02048ce4ec7a32604ac040905a9c87450c7ec812b207938be7168e2f0102450c0a281331f4138be8c98edb025a3bd2716d19d028a04cc7d44dc9823e33fc08a81190026120c13d4d699ad201e48a181411fb135a677281411e99357e8a18fd9028239a262cd143028e04cc7104ad398a22c8c62c8c4118ae312c3088ad29a8f2dc42978b7696d711c423a8578959f38b48d04577820a0d442bb4651820a0d441ed8577883e34e435b825581ea0c3a082ce2f007e041423b811306a215dc08982550c6e041435b84771af205d469c463786a202cc32845779c720c3223ecd791a7110666b48d5e8533078c567417587b609da092cb3517b904160ba95e10c6e572408281ef0faa351a082c3510c6e0c3435b8b6b016638bc08982eb083215dc16f83510c6e0c3435e8b6b02ea016c0928e2f08aa0a6408995cb01ea54bc13b821507be11f4241857924b6299492b91dd020a3b1a6cfc38d153135ee5798aa1155e083c810457782ea18dc7178113053204945b582df05c21a74ae58351061a1af4af095c92b4a016c22a800501ea513ca97952d07be09dc23e8483195615f42d3857714ca357c5728ae70f3a2ba220cc419007e35e61508203290e09ea6a3c5a51952169a641d1e31b323b422bbca650aee3b2c68c91e08c6f18dc1048b6b016605d40928e2f05320b0caf08d79043e08846a38937128a320c36e82410cf608c44a64d799c5e01049b34d47807e0062641c93b126e3d544a2463796d60c24717835105d6320c38587250c5a18dc39197150831320e717812502ea2dac4a780b3008200fca25936696d70d4418786fd2b0e03f42038b6a82eb09540f480b902ee236c0ba42558226095405980b92bd6078c62fc005159d09561a8825501f92cd65788d9f16692f760028df91b323d72578cf171b3e390a12ac351061e1bf435b958702260bac20381e303d20952558cecb203a597c8f041258532044c1a882eb023e2ac409292a115e2561c1878bdd18be351c35b86fd080e095612a8c8295e3049408f8113016657aca26811b03c611d45784125823e01645588299024a07bc07a8cff823e15541034ab1823e38bc089826d0c521a74ae5805919062ac462f80f5023e0164089826d1c5e18a434e95cb19062ac416f95e119fe4f3413b4cff8d3a54bc1ef811f00b2044c1368e2f0c52572c6418ab105be57841a885a5289e1444aa3830d2b921af460d952d0af9317e1a88c5e990757ac08a941d2b0d2ac61a881130d3a572c55882df1636101c69c820304e52ac608f86b7061e0164af58c8319fe2ac46bc4cff828e04bc67f4c8386620cbc64b92a50266320a62dc03f2895211e239847f0a91081e4238c5b1b92050c1034c5b908e35ea578c35101fa047c089835105d602cc02d8af115c2316c69c5021845e19ea7aac22f00660d2436e95389d571f4c9734e2f85c20b7c0898e23a4fa09ca62dd5eb0236078c62d8ace995711dc6554dfb952a2adc1c68ada98c71574aa14c619222296262fc55503de03f2092cc5f024a38ba62fcc5f208a04ec8144c5f825e048c8504c5d886619544a14ad3869203442ae930a95972b2c8c591a495971d2c3a491d895932b2456985291595316e23d966e959f0f7455d4a7b94f6182430a8a8294f729ec3058ace983711c423d8c198a9e169a26bc4d70e7e1b5260bc66d0bb52fae38683df1a712f761a8830f0d6e0bacae5841903fa500214cc2df053109061ed870f048234e214cc2990226551a55dcabb03592bc61ee84072bd62c6a568cad1150a18345784bab83d257025c2c35101f92e0e5c08f0d010a3d525c0c07726412dfe71b8e8300fe37b25beceab00fe37ea5bdc0b924c12de60be96f502e9211e5bc88471c0204cc70948478256211a5bcc1411b912dae1a882eb061e1adc54e927296b729ec3088ad095ff2ccc5b54a9d83fa56f2328c30f0d7a026a14cc351061a1aec35b9587017202ccae495a52c6e180408982eb175634e420c83dd07be0f6c08a865105c22a7402c8aff0532305c5758c5b18ba317c1c5879d23510a665bc860b16b62a0459f8b7d16fe1cb41c582330cee0a625bccc1918c62dec5768beb18c21cb41c5867704620a6257fcc1b23522de43038603150a2d7457f80550202388a5bccb790c222e0c3ce8b8496f32bc45c08055041e3932599cb330c0a184c3078b8096672ccc304860d16f52cce5bc861518b519461709587017202cc1ee811506a20c3435d95c92b4a58dc30095e10ca22a769ef85f88ca3101c30080591666194454e8bdd234a16ec9e08e4d024640b25eed09f20412a7654f860315392eae08982df264e561c0899451040657d2328cbab0c0618443284bab97ba2a7c1c78baaa0472bc43038a849837306c1c683a314ee184455e4c1b98360e2c543861115e5306e60d860716bd2aee811811484872bbc55d838d153508f611e8242a8a3005c240945105b609eaa28c0170022514416f8244a8a30904240801704f5044e1ec81132b0e0d44a2880f5083d51461ec835102260c3435b8d3904060a84ac382eb26b657d4a24c48104e94c1e297852d1441090e12195f48223080c01a8110a58704fc145874d260d2cd603f8ea89523)) (q (ReplayFast.packedGroup 6 0xc3c10486fd18a21844aee88f91056093a121c18906a2041401e832b083e07a40f795e10a9601cc121838b0a56467a121c351020a00f4195841f03c62c2c0398189020204141a8803d0656107c07a8113020a0d4401e832b083e078c0f481ef2bc2152c295824319fe4aec82680a71c5d090e29581150232003423d847500de016c6b44241a07a57ac08c94fb1abd06260398351020a00f41958421083e078c0f781132bc206246208c0d16420404120838b178d09063cd87c3189256ac9e194ae83130d44082803d0656107c0f481ef2bc2152c039811303122dc4602838f22860b4c5e0418980e60d44082803d065610843cd841f03d2078c08995e10a5a062458f8c0b07a204041c7872d2676410c42e95eb121a0c3c36b821c831301cc2968351020a00f419584210f36107c0f181132bc21b640c48349048218443058243043a242412ac8f50e31090eaf0835113d6301c60486fd047a0c3a120c6d90a5a1e6c0f195db11e223cc99c88b3043a2c3c3e18c0f043f156c1eb95b6843b0e3caf3418995fa2d5c1e88101071e1cb49cd95e680e70d44082803d065610843cd841f03d2078c0f781132bc201cc10e821f03122adc5318ad515b229f436c95db11e24ce4ad587c315b906261a88105007a0cac20f81e903de087c10e80730842078c116833102261f0c3a089150f3606245308ac115722af41eb8a7083131d0448a81b905d21cb40c48a6715ca2ba453f83d10e060d24aed88f110aa4ce442482430f0d0626294818914d62bd42ad88b72b550626294872d0e822454af0854b05d61c0c38a88f311f623f445988b924da16541c6855314ca2a241a4824114de553c92d81890d7a1b3c26a851f20c509062ad8a5e843f08740398351020a00f4195841f03d2078c0f78421022657843e68abf15b624543e18a6c843b0d44082803d0656107c0cfc6f304a901ce300872500e60d44082803d0656107c0f481e303de57841848241284a067c10ac0f52605067e77a854b150229a45398a8714ba29f429480691ef901ce1a88105007a0cac20f86fd04a900f610a86010e4a01cc5d58637033e196410a8105043e18041a88271007a0104110821d0aee1944307894f003119464a580188aef250c00c421f954208545d5819f0cb201cc2bb83dd065e194408295e105d636e42a5821f205a3bd4566803f00da2a045348a73150e297453e87a90a5201a40e48f9108163c52534c61115de2aac5348ad70a5201a453d4a8195b22bcc5569045150a14a453dc2cd1e790c26184902315d90c261848a810c062a0a184c60b0c222baa10fcaa10aee0cbc5f5811314f600fc1a886fd061e58dc10f95e106112a6623c958894f70d4437e830f020a08543008bab033e19640398a7b25d250143468a989543041498187cd153303d421242158226194410a83512a8e571a538c55b14e12a3e56a87a915b12a2e36d86e715b129c638a8a7111e22afc99c95b695132a242ad8a5c94db2bdc8498ae714e22bca399c55305522992121c18906d108565d5819f0cb201cc2bb83dd0ca22fac082811304862a2c3998db92bc237ec373854b1b3e29b4294821514be2a8c547855b14e22dec54f42158cb608548ba4a6d957e2bdc8498a7116f62bca399c1130ca201cc5d5819f0cb204145f58a8b14da0b243994a718f462d6a399c2432bc2044c0398bab033e19640828beb0ca22a2c6fd86e70aee0f741e28a5f14e22aa43998db915311cce5508aa30f3a156c3994a8babc22dec5458aa1152a2a8c5478a9f0e5a1e748d48831120649b45524a8b842a551c7304a71ab4a0d44379830f12722a2c1668a71043a00f4afa42439756067c32c80730ca204140898243155d2deeaa395a4955f450c1a88aaf15560b2454d42439756067c32c80730ca2044c1a88243155f551cb1b4aa9957a2bcc1c68a9e954b1f5454c4a6d954a2abc1c68a8a922b1b743718af28e672a845518915153d19660f495be833f2dec32c819e857f0d24994419f833e19441a895c70df230e49ae877d0e664b1a0cfc0730aee0f74197865117d604140899029084a07a40f795e1033e2b5456d8add0f3e37ec8d4419f884a07a40f78a6d283e0afc5798af7155e2b9c84987a300d249240cf8f86857f507c84f8ae915522b94034879d1f0e0afc9ae86a4a13f14a492087a90f3e2bd2536ca6f14da299c3cf852924812456adb891511ea1c52849cae714da156c57b4d9f9572367c5734ad1a05a2b3253dca7b15a141165358069155940b68168613284d40b65768615150140a61758577065e102c5d580591b9302e40bb4bab8aee0f7408983511b92120c5d581189e833d04814807d0102431a814cf7501123c5a6e4c3511756372280ec5850b02422a7a0d0931e8201fc8b04db983de36e25adc715121f243c8324acd96b62b327aacb351f253bd65728ae30c2229fa6e4c651022615dc1ee95eb26da561a039c57707ba044c1a8811f00e607bc6e495eb01f93726af08113020a194403981ef084a1f3c950811f163632ac13b461788e2185a039c11f0aee0f7432881132bc20d440398dc92bd64a8458d854b279a4db4ae34c3fa6e2433a26bc4d70a5614b462144d7987e14bc6284309861202cc17595f52df211fc240959909ad2c760de81d3163a14bc5914ec7a11e43140408f149b9301cc5c24d699ad2) (q (ReplayFast.packedGroup 6 0xd4417583110d6e1af4939809b042b2454101823f04e50626a08818904762f420c4c52f0a5a2f02036c04126ce00f4036956501ea010420181e303de2974089803507620e941d9835106221adc35e81890b360b4c0cfc19f0d1a14b42948a7c833f2dcc5bb852b150d062607a803f00820b0c22a819f042a504404d81192756496c39b8b05156208d40c4823a833f0b0c0cf8e87014e15520cfc2c300f2021c7b980a7237d06263d4879f17bd01b61618a5d022600f41d883a507660dec1a88427008200fc1e283dd07be0f6c02c806d033e06222cdd08314bd067e16482d3168a2cec57c8a7316862cfc59c8b410dce1e7432d819e831306242d394110b362cc20c4c1891c7e01e478a4a5d807a0d4420a80fd016600fc52e4a5f9d820a0472b4a5d876201642028413082a0e940ba8d39122b080ca4382788d1b351c53f4215a82208542cdc52d047714ac5e34215966226b411d4175842a346c04180851ab5044e08987d5022607bc0ba85110b49068e03e8dec82eb044c0f7803d074a0d440ba81a301f905d601e83b30762044c0f783090c2e1a341a8859b035a4dec07e80b30a9e11cc65583a505d605d4200935b047609da3a7cd19170505d61d983b1195607bc1d2835102ea109a0d6c3dd0e9e06b2456ce5300fe37a2346c11303de1a323a7c005084d1a363ea85a48c6f19548e742af9d263a2a102c43705d634e49ad82050031044e01e83b10766152c88081130247095cb8a4113807a0ec41d9854b017a0bac0898403187a49ca089c03d07620ecc184854a806b0bac01e83b3076200d45f5811302461f5418482af0b4d0c261a880bd01f90a6618180fc830b0614456423d831622b2091c03d07620bac1a883b3006a2fac089812307b65822092ca5b008d048e1d8935d17d60eccb229639074a34e435b9377024606c40d1962b0621048e3888119024a08540918a651aca34840448db082471c4402a8b051a02048c690421598ee31fc0448c8a824b1c4434c82e1000a04945328b0500aa31dc635807f19150496385870f193234047aa8d2102460c22089d63903de10440f1840324e6343c9c18215022632646b280791985044e3888a65160a015465d8c7e806b00d454e803d076200d49ae86990822044c195833106a20bac002935b008e11540928035000a00f41d89101055e0e941d9935d0d323aac208841302265914120874f016608f40d182990b4e0c24ad1868d0c6e1b3a3a7c351006a00f420880fc8d9f38fc752807f1be91a367438b1d1c6d067e080874e806b044c01a9715220100d601e83b3033e3aac1d8935d06a20cac0828113074a0abc01a92050d1a1904213867103c603d423a8119285e1b3c48a90631f56050c28f4915922a418ca088a5d09ba3eaa48aca8515e62a7c56c8ae505a614a481e46cf8d1a1b3c48a8ae508322a043428214922b1b3ca1789152822297426e8b8f1ff6021c7084a5d95aa2b6c53e87a905a645c248ac555242e22de0438b8e8d9f1b3c39981290aa91cce7098ffd010e3f62367c131025a3dda32cd0db1d7a048c835451f9c22566c7584035807a0cac1a8833105d6067c0899557006a296407e403586560d4419882eb26b600d2120c473090219c201ac03d02265c541a883b3033e555c99e83b1055e3aac9ae832b020a0cc4b1c83a501fa11840598433006a0a6411d8070806b58e401a82151e8250bc120851f1d4618dc8f58ef48c6f135c58e85bd1c61147e1218b8f010601e47884243810a021c03d8f0884833b1c0c48e69010a457a0cfc03d07624d741a883b30656041408983312c720bac34b868b084e078cb8a9101055e00d49ad804708be03d422a934506221af435c952d0f2608540cf90050e662c1402a8554833f106411a941100e6299453f820f033d08d66a38ad30a5e2f0416980551ccd00d601a806e842b58e45b596430af1067e89f913d226e442c7e9955322410626041807d1be9044e01e8235074a08dc139410583de1f54213407395de2b5c2948ae2807b0d44082803d0656107c03980f504ae561a039c351020a00f4195841f042a0d44082803d0656107c0cf8351020a00f4195841f03d207bcaf0854b00e610843cd81e30372044c0c482430a3e305460e8b1716be14ac15f824111e223ec96788b92bc616542cc85530ab618da28fc07306a2041401e832b08421e6c20f81e303de06e4089852f0a3e304c58a87c30cb2307a28fc0730a5e0d44082803d065610843cd841f03c607bc0dc81130a3e2d6457d86590f862d8232cc72b0ab60f5cb78451f8a5e0d44082803d0656107c0f481e303de044c28f824105a62e9a120c24101fe03d4721451f822604141a8803d0656108420f81b903de078c297851f0f360afc47888fb259e22e4af185990b2a154c2ad916706a2041401e832b0842107c0f181130c6f02043e18c110552241c7be451f8f362c4c15f88fb117216642ca85530f862c642ab8b110552459c483844381023df2121c18906a2041401e832b083e07a40f795e10a9601cc121852f071e467a1c5c0ff295d0d961e8836484870ba40c48351020a00f419584210f36107c0f181ef045a090c62b8b77147e2c8c38186dd06920f441c5823d18a6182caed88f111f22324424882b01a2312c221830d0412093a221c6bd0dfa140c62884432a990e2e1a483512b0e) (ReplayFast.packedGroup 6 0x1afc1848cad197222c4960877519821d1cab2832506360bb41758421196a0fbc5fb8c0305ea0e1c14c8ca686131f6c36686bf010201f469d8d1725821dd46d6874706360bbc17682eb270a5594a77919d07de2fdc60182f5070e337c14cc16111bd06b66858c84833f1a4c0c4cccf2a2d02ce2b883eb01c21e543658506807b0f540668848806b06b401a803d07620ecc1a882eb0166100c07a92d70312152c0cf8c3d26b5067e2a586fd09e210d4268944a831302cc07a84ed007a02cc07a8035082255940cf81890b66039c17991671fae399c0a180af2295067e01e83b1016603d401a81ad08225594ad683b3033e0a648b34189816600f4ab281ad07620ecc169818905333ac40439216816700f41a8829901650966848901d211d02ce01e8259080a104c01a86fd074a0d4417583090166003c017802b26b61b0c2f08691058209ca184c4370bc21a5c2f140b3806a0d4496b80b3003216bc37e85e1006a0d4496b80b306120062200c07f1bd50c26315862924f909661a8803d0532096213bc2771c06374476b427784ee378c03f8e0e84ef37440428ee084b300d437e803d074a0d4410e82590c9e09da12cc03504b218a493e8351043a00f41d28272857f1cfc9d14259806a0d4412c41ad83de0d4401a87d5035a096611082e10c56109c1958270840b4ffc2f141ad807a0ecc1d881ef06121f5401a82050c5206b435485a70b4a19bc6544205807a0d440f787d5043a0e9471141ad807a0d440f780fd060602cc3ea8309006a1bf41d883a50766100431481ad183616942d3851126f608142f0423b9ef637fc0428f1c843b0f6c16f842683a70d2430a871a835b07bc0d685a7289a03f209ac127026231da090c3cf06c5044e1188250815f008c8f284dd015d044609a8e370fda382a04dc807043a38ac70981211c7d01ce7128e87025a382a01ac0352202048c05e86ff0226026c0398d38813700f401a80bd06a2100c07e40738d8a13ba036c7470b222f4201ac06d013600f41818111006a0ec41758059047601cc0e982591a162df42e088ac84b33a0c0448e630802318211dc259013600f41d880590606044401a823b00e5096607a809a8477391471b85c11c61074e64f8c7b0b82321a039c03d07660ec411d81d300e508ee04d803d0222044c01a83b100b23a1c07a8d0b0d9d026e1a8809b01f9087610e92ed1c05087609c81271c01026e04d8111007a0ec41d283b306a207bc20881e3080608740c480730cb6016411d828105a60b240cf8259190e393c69c82372a8d096620182eb0b720afc6378e1704b2381215fc40307620ecc26e8adb17ce04b411b8d39254a368c63d423b9cc6381c2e084dd1c962b6c6d1812d1c41087601e811102265594758409b8222044c01a803d07620ecc5c281ef01360624ab28ec08137100c20883b10766016464f8ec11d1a38647378d3909ba0b4c164819f046e026c5534135843a3fac09a90aa843b04f40a18fb6842b0f741ed8dcc822304440e9c1ef02261f542d3411591e61c6a088c03d07620ecc0888189042a01b41d28115176e2f645e18ba917ae2f3454d87a90dc6074c264821d0b3222e44854115807a0ec41d981110312085403683a506f60d441758115176a2a4c5d18bb3177a2eec39686e70f521d44484890311ea215438a82bf06ca180c5978b0317720f749324115807a0ec41d981110312085408983a506a20bac08a847d087208ec20890ab010a46fa11dc113047511f60c48bc1178e2e945e287a90dc222f447a8a951212087211dd14d010e46fa08ac6050c1e184c54f8bc5179e2f6c59b843903a6499420190aa822308540368035007a0ec41d283b306a20bac088807300aa2b2423e8439022a08ec1708ad084770b0c02a807323a2196c2aa411580aa11f421c823b0229155654582e105be35ec0cf447d95b62adc56c8a8f0c1e575cad888bc847708ec1438d531c72551c2aa93668477454c04391c4822b045402a823b08723b34886423b95b6196c898411584fe0a348b6411180da044c01a803d022a09fc1468dd522ea104420090df1a7201dc15081111f1904560298113006a00f41d2835105d611f426b823b0106045414390df024a100cb51423b9ac608ec71c95470aab19341ed823720a60b0226bc59b21e511f6089803d082200141e2907f00ee3caa1e2c261024908fe47c88f3118a4c142e486b109bd085603686f30e1600f41a882eb0e4a1c8c20a840501fa34e412e8a5880db00f41d2835100da1c2c3798723082a101407e8d390166085208acdd5050e325a04dc09b17d214ac5f3409b8a5e14b45f1406d81362974089803d07620ecc0368115031101b6036811322ce1154036803f047e044c01a803d0822001420b8b811eb108fe01e83b100b2044c1d28351192e39a4208840101fa34e40598d7884770f148ba409b94ba01b411d809b022600d401e83b10082016411f91751cd20f16146936721e508fe01e83b10226297411d809b0822001402c86cf006a044c52e823b0136001422a8417239508ee089811583de169a04dc035007a0ec41d283b306a2026c07e80b30606010401f8059033e0454200800500e6083c23e82359a0a31ec03b8cae80e7135c0394115884e0f6c48c86a48137078c01e83b1074a01049b3809b0232045424194ce813703d401e8403074a)))) (q (q (ReplayFast.packedGroup 6 0x5a4aa9442f98f20a2c640436788220d9a209c8b119da35ca1e9cd35190a0a2c2094189851a019c69a4103820600140c443678d9a1afc17682eb07760ee40b5877485cb181c9d8418983120b94644831585de0bb469642e5831232e467387db020601dc68b80671b0106260818a1303122b1c62a8d071b0e4e3469f41a5805206920c4c1891b76284c32988b102060b0c2a58c551a92323c65092c1158e33b46eb8da71afa1d346ca84572d810a662c2855e852b08c467a41ad905e23f4aed410383121afc19383250da6040c0d68dbb1ab20a641608cb92a2e0a5403e8d17258236b4172862b04d234ec6c08d2519be13cc26e8be50b824aec3ed42e5a5761a8a14cc1ad19ce11f20d6c1890206284c32986a50d4618d418a8a1305ca0d9ca8b8653035a0a621b3ca130c7a09a432988b1258210bc1b383d2885f34bc6a884b31ac10f4e56382691a0e13ba18aca1305ca12a432988b107a6545c9608d2519aa0c5421743d3814e591c66d42e59b2a35b450986530c75040e0c48d5d020636a4509865305ca14940538d9485cb0b942188a1309ca13bc01183d32d1913be50984e5271a020465644e5810232da218ca130ca60d9e0538d8685cb22c422a82e5286a341c280953085cb020465e4169958e341a081cd5d02060624193832502d2337c1728dad086213941608cb906ce3602272cdad064a0c6c23e966100561a5c68b842726c236fc1f985910b4e2802218c6a30ae236ca1b3ccdf08625ad469d83670b8233a43ed436799be06246dd8ce906cd10c60c48dbb052a1b3419285b30c4e0d9c34b866d0f2636fc5c98b970f3a2e521b3c4b7009e123c21587db0c7a516c46a884f0a1a33e45c884ee85cb05bc64495170106598468b41699aba06244588a130ca61a94172836702ca05a421843678312284c32986a51aba0b941b388b1010e4b0463642e585ca33ac2728315085e10c60438c6c885f22c417682eb085e336420a83b8885f284c31e8ce50ca6122c45886cd0d7e0dec3a690bb0efa23542178133199a565c0408ca6885f284c4a889531a4e53dc66685092c910c565098ce50ca6122c45886cd0d7e021c636815102ce33343be8cd900a214343a689b529290b9645882e5062a0d9c0b1808719010d9e45882f185d60bc494b43159a2622c2172c8b105ca34941b342e591620b94692808719290b96509863d0d9a1afc329837b0efa122c3a690bb11aa021c5cf8a13116205840a78c71136a349a081c18905da0bac2cd879b020635b46ac88b1062a450ca8f84151ac20ee48a18a130c7a22c40dc848b18ce0b9408f816702a6058c63e8cef19aa14349d488dd00362e843f3926f1a4e1b843968431085e2604460886307f50c560c481031ab2284c32986a30c0218542cd41038b3606246d48a130ca61a8c3008103062a185617682eb16562ca41be8389165a193c30a463b814e14960408cc687a716ccb5a431587a60c5450986531afa0a5465a80a71add0f4e509865307a635bc053808119690f4e50986531162122c193832505da0baca8f8153082a2c9c16080a71b16365467b897512e60eec28684a90e82525218aca130ca622c40b381ac8207180417782ed062a040c31d827886cf021c650431585da0bac3588a790fa6185418a8389071e29d218ac2ed05d62d1c1d08a76820718043cd82ed05d6040c18a8b55168e29dc3e187d30f9a1f545b08b5d16be2d6439586df28de14b4ad9431582061804509848b0f36149436287370d9e1c8c18a83cf07a20f4c16c883926862034331836716c61f0c5c443678e5a51bc58688f311660d9c9f58c348e6f122c3cd87410f9a1edc3e28663130225fc5b38b6311aa52bca379651121d1c8e08185250d8a1c8c9698b648e471f0c6a092d317151b3e17682eb0fa61b3a362c6010f360bb4175885910ba23d4486946f0d8a1f4c3e286ce8d8b2d8c3e6879b16c62a145c387d5186a14b45ba45258f360bac5a48a750f861f4c3e687d516a62d3c5a88b4b0e5e0f4c36c852d06c653fc3a841038c0222c40dc82ed05d60fb40818b470d9e0f1c3cd87c5169e0d141fc886511ea1c72081c3ed0c0222c40dc8a1309161e6c19c86c5078e0fe4432886110c623d442a9339116651bc08187410f6e1f14331899113262e2446a94af2ca24192081ca1309161e6c0c48327064a0c6c19482ed05d60ef46be84a90a4a35dc61a8c27132e26645438cf302065252292d2d3132e26645438b87292a1f442928b768d8b0fb417682eb116206e430086c50d9f0ef46b946c586721e6c3db87c516c22d7458394a28d630bb417586b1070231d2358c2ed05d629d41be8a768d1b14b43a8464f8fa61f145b2461586f61e6c192831b05da0bac3e187cd0faa107c5c58b5f16a22e1c5bb838728de2a1c47881df267256ac580459b8312339c35245718ca6284c17782eb048e09241118d3a833f333c63441898312067a2a5c005053106b6a8a81ad010e11f20c4c54b0d1e06222a5d2bb033f152c0cf45558c1229122a5cccf058631a2277c8b11a2e01f465c847d9a1636020cfc881033d104e6628ced1add067e209819f0d51104e34a840598d20a666858d50833f1a4c0cf82692d6a18a413490b518d1067e348868b0d26067c14c8d0b0056496466293632b1a0c260ee805a8533357414c8dbf0102332214cc7db0d9a) (ReplayFast.packedGroup 6 0x4ee2478d56826f29d446f813b027e04dc70947c9891e53748f245018f921402257c4af265d1ed61ad88988d5b1cc437687b50eed1a3636c872b0d190d1e1a386e5041a1ab4aa84a7f87ba077c20f4a7d814625d253dc35505c24cf253cc3b30f9a0d3416f94ee94ef1f14a5f46af841e196c37086112bba23e447988c5116617143578b9a87ef0b1c19c925d25c60fda53acfb511be380c0a28e3e94e71cd43be4a718dde176a537c6fb204d29b64e787ab139929ae3db92cc84cb0994025927d06a2088a46fca6b2722237c73c4a6b9f6a38d2129d2f704a529a601696b88c9345b40028f828a7b040c37d86c509d614f432443178a82169a06cc0d901aa15f217dc33d0dd2084430982fb0772211418b80e98fc203a2533d34107f5299636e871a94c71b643d4871885b70f6c16d8426858b1b9410682f729220b12530c33d013e1b941d0931894bf033c5b74a5d90ce265a12ac25510c9296e08b851e94b339ec13a42678952099a1f1c10f07c60ca24dac6e905ed266636d8716932f0b3c1e483fc93273b6c4c8c0791c111afe0f4937c87ef0f241fb42c5858a57422f7c3410b5208c410886e905ee20f442188c9118a20ac47585ef0b92171412686bf0c7a12bc24882d1269659dc331498184621834127414bab76052c40a885a92ff1c2418c889f09f520367d681291c5505360a581290299147e28f812910190636080818c852b084414a4975867a573a4b9c52f1f59254e05280a112412546825905508ae416248cd4d31ead245649b893d0422252a487c6e9042233d201ec707046600f2485c0cd2a9d2426a5892fd01d503be077803489a3440447484d118b5237e09c813f1c111aae1e4822f0682510a2e5d1d9279644222e3c5c70d56172a46ec67722f522ae2868133051622ac29a48ad8ed20c0cab04899846e1392440c5a12b5d04a6440812920b12206094888100f6001477e48858f321f5a440c129010e40ea42ec1992bfd213e0a1812920b6021c81e800500f63bfa41cc2492429203e2dd865e901b40240988faa900f029417c47ed83d6570a2cbc1ff0b2e4d9a3edc41f26fa4c023cac481002e1dfe1ec83db04f51db600880468ebb11cc02e475b8e4609023a8c6f709d51cde3aa876127451c8e3ae876f27451c86438929d10e615ec0a2874d0a6e11b432e46d384060acca0c430f8df20c3a368c08f0a1a1374a05886b10e249c43fe929d29c515be2b7900e8d9f08cc33b85ec8d9b1b6ca9940b98172561a0c6c3d126760634363c81d10b51afe11782cb04991ac60a9961e8ccf482c15393df02a216c4333463b885612243bf4561a33a00147a5863b1cee4aec8d286b1234e158487e86c704da513c8c7917f08ae1afa363c56121fa1ac48d3919d0c7639dc95d91a5000a3d2c8d1917f08ba1afe31e848b009e10ac2e0929b10e621ac437807f0af6222c84e94970d7d158631d8e7700b209841e28561008600c452d86c58c5211822b0c63b1cee467402e849d233e01641e2845522fe098495d91a509163fe4073811f05e602e42b08fde8d631ac4af490fc878b09841e2927d0096088c37e934e8d63467431d8e770d26468c95d91a5091600147a584ab22fe117435846bfa582467a358d6a910de01fc445909d09964b048cf858d0d2a46a2327c117040d18ee8ce807b010e4e4a30ac03108be01222fac2812285177639683648b374cdc7844585858642c42c280a71e31161604090c885fb4d5c40591e481330a1c04c808721910266141827f05fa1614673864700a60b0c96381ff2c5617640ba808700f24674788958f06e200ac82995592746026400c42fd85fa09fc2c2c08720f50bf60ff822904fe0a0c2c294472a6e556c812962b0c8e4b1c1f0880719ce0bcc17e94a5048258ac1b081ff010e43147dd90a70b36006c04784dd101d166e9ab93fb19a20234a914597a81208a22c2c49b0c8e339c338873b0eb61db483a8d0d274607fcb158dbd06ea34f4114403b807617d422745718e9a5b0206bc0d701f908ae52d822b1b924caa057c5b30446039c17980ae8abf124c9f9454b814e090a04bc0972055138e06785a50b4606e429084e28a4b0f643e783a90845142636e8c6311321c62280c3590e4113be36e84cd11810a9615280a687cf0f9c9f344e587ce5a72267c6e5072a0bda259c6f12c0111f60eb84c90b2d07660ec83cd0f4e03ac3c393390ffd10c63dd83b3084110be37995a688271bcc1a98310880b1b6c38d40e381c654321e9c0d700690ee637482112a6a093a1b3c4cf17dd0ca61d79480864f1d3468a4315862a00bc01696ca862b0114023825d24e50bbe29f84ea84e70bd45a6419f8c7a12dc44241898bce5b520b4c1e700dd040e0b4810319ce1012081cce7031205a408187db050231a40538d3483134dcc1348ce702d2067c351416999ce0c5462a87db02060bbc176841302d231e413982a5191d05a60818c550fb6062420988b105da0bac20883b902a6058c08f836707761f140b486950d8e547c24586bf0da21774193832506360bbc194828d1936325463692a504e6008416e8b331b8e0f4a209cd3b051a32220b4c7db18aa040c17782ed02d234ec1468d2d191105a634e87db11620d9c0b44189885e0a341478d3282d322c434e869318aa040c0c483d3085e349420992c10516350c6a48d4d19a6)) (q (ReplayFast.packedGroup 6 0xd143d28a49149e1b6c2d485c3115e0452587c66d117d2bee96a82788f2b22fc3ca8af31562260c3198a070ca610dc21a84330cda18d48ad8a0313f6281436d85a90b8622bc4798afb124a54b44ff8b0d888a46ca57dc34b08090bbe37b82ee917f2bcc57d88be9617294c3d08a50960f10cc8a383ef22f922fe575879515e62ac43298167086e10cc4c1899b15aa2b743d686871316263c34586310c4e3d7cadc8985131a25642a985670dc216a44c485c3088a034445f92cf09f51de6385848108e610dc23c8735232e1de2581c3eb25992c060b38af70f561e847af8a5295fb059c5048a070f3a1ea45058f5f14012be657c914107e6426257cc3ef07e242223cacaf315f21e5457dc62b04811e5657c83550752120400b87952c66108257cc3a9002e2be457d81030cda25dc4c682252b9225ec1098d370e462bba57dc0111b492be65798ab10752059c4cd868b0ce226543ce87a9133a262c1ef87930f2e3d7c39487390aa6159c4ac897d1312034457c834d12f60e24a8c94b095f30f7c99e8421037207b41bd818d126d19c6579848108e6189c3384af78f561eb451e4af5925e1eac4924af39562473a577c481002e2ba6a778ae908412bb60088bf295d7120400b827495d30f6413d4ae78cfe17da18fc31f256d08e621b8433149e08e44ce4ae5886e10cc502823913052b8e21b8433148608e44c64add93361e844ce4adb8ace13fa56cc70d15af1cc49d14ad3940e180c50144cf8672133a568c46f261e2a62560ca470c0a286a2aacac10aaa2852560c60515812b36506860514492b260408edc95630ea45588481002e09d415d92bb285d2afe50c8a1b0f3a2872558c60107521a9a536ca6d137d0ea600b83a905ba50621d4cac9156219b42198699086e1a3c2fb83a902ce2b1c5688ad5157e46141c68acd15a626943d589b695a710dc21a8ad713ee28241c887a513c62b4c52a4ad7886e10d41cf83990f3a274c4f38a0b15a71bf496a4acd95a626ca55fcabf159a182c5694ad59572266a569ca510732281a568c01705be5062566c43322fa17ac8c44ac9956219b42198699086e1a3c2fb801715925062563c437002e2b1a564c167086e005c16e82df156e2b1ea6086ef0bc12ac62198699086e1a3c2fb8481002e2ac45638a4304ea0b744c7861308c2285a558d1c3002e4aec745923715612b1e34c8481002e10cc13a82dd158e2634306846114292b1e21986050c0e11844c24ac18c06286255ec01725ce2abe989822287531a640b38aaf1b220ea43478d96875310cc6bf870d0e160ccc387847f08f200542f58a4b149e1e743d28783149a28146c7841107520ed462f937a955f1a642408017155e539455e4ab7956e293255ec011278e120423981030e4619c421b85e10dde1bf4219868f0bee118455e4abf936626c43058976957b269c4c28a1913aa285c305820d225d2abe34c8aae9573260c3d58994956f292c3d58a04956301ec7ae4aaf886611840089276955b27ec50c87ab14352aae1d48aa2955354bc19680fc954f11fc00a81dd20bd2a964ed87a713c92a8e240801704f12a868199441038a4faa54ac011008908ee23f84792b3215f20b3c75d02ce08ec54a4a9d8df2089a11dca9d047600148b88089010e392254ec07b00fe392254ac75d02ce3abc866808300ee45c4002823a9023150405d84ec871b0e341bf8383136d0e364d2838d14110e163ad89a5070a274a3adc37f06fa26822eac92506fe247a260c5d50eb5059e26081670eba3a420b3c16722e213040028f6100f64722260c47300ba10cc4088ea109823b44910848702ce45c400b80112caa00141308dff1cbe00a49f9920b1da520462609221152a059c8b880110866007c4089655000a320c123826100f6121c7ce8f6f242a3cd2408d221152a059c8b8801105621a3c20b44c1a4421304300816722e22a5468c881125763aea408c75d10212a0e37f84f0902313040b3917124422a5454144c182ce13048b84167a4424754239816710224af48084811953a3aea0b3ca9d1d762044239801108f24b0402d81671bb2376c0408f9128e201bc0cc81dd2db5059e239805b02a24b0454a81672352502c437888b153602749ba808120de50d45504a9d810e488254ac43323aa115c8ff48d180f23dea408caa308e6004423c843311a247248dd91e31d22116c04092c11a06016c95e8f6123b6414408f8ff100de522c047817f23c2041c408937491a310cc008965508e62a5454e8247002211e4219848708ba02045538ca51d42328c6ff806f1a960664b518aa5004a16f446885eb270e3b4a553c2c308e64b04681805b257a059c8d488b515412a562398433246a3b4490884872582340c02d92bd08ae494c838811f02ce2a5480f4a9d9d5e47cc9608d0300b64af422c922920c2047c0b38a9d200d2a96239805d1cbd2a5654a91a895472a8c008808700f24e1c7bd4aa385861a9a550ceef1f222a6c7824a9fa83e031254dc12b15352a768d48a9b891e2a5601186d095270044ac840db8926036a547c435002a03d4aba4a8b8aae255a544c94113ce0e3c5044a8781e200e2542cbad096a4742541d1d5082e3aea540c32126590a36897828d051639f253ac141003914e62ce92c88193163429c40958192025406048df8baa3ad244cc4a72251213e427931f1fd5) (q (ReplayFast.packedGroup 6 0x4864db820902ce29443d28a550e1a0d1438181110206217c51f81a7086e005c21a899b044a088c16886fd0bb64e8c96a86010c361ca44fb8ab705d20f1c1c68231049a209441488551092219499d812107ea29b40c086851ebe25ba58ec16714a21e9452a8481002e2c6613a8b178902005c87b873904f12c4e008847900de01c43428f5e961b028c2228fe48c4b0d7421a84330e4e54b42b68625146a286c5868a4c922b1bc4275484f886e213a1b8c01706e22454587c229044a18cc9734915802e4c4ca6043718932069c21b883106e2213e37785e29063120400b95a50f730eac13c43718ca2291c4db811102ce120400b89e30dd20e4492e8213108643e446283bb04ea0dc43408bc9149a16a42e48ac10c0e15b456e4651834e120400b86ed29361dd224cc111034e059c4a0884f0932253c32887ad0f4e25544ab86ed0e621dd2328c499129e1944a0f893c8ca3252424c894f109e04444a081a7086a005417983390ca2246c060891512aa1dec376837b09e61dd43dc89450e6a255c3759323127e20c441e491585e612644a7884f022225040d38167086e10d43a087a11596255c1de91d125aa1d1c3788feb01462512328c499129e213c0d38167002e3d8c3e3960112aa1bbc8e886330e8e089c48a91088933213c0888941034e059c23f8017002211e400a83450f561ebc3d289551292255c3bd87b92952499c39891d1262a0dec37b86f900ea24ec08b89350ca2031c49e849915e7071c0348f1289330f2423981b900b61264167806907ea37b477b8f591dba2194286884124ba448a427c1111282059c23f8437086a004423c801515da2bcc4a787af0f4a25244ab870d2952499c398810300ea24ec08b89350ebe4e8c8c686f9127e24f41be884e95e704444a08aed034e059c21b84350e162bcc4a487a712ae2bde081875f0d592bce088894115da1f1c48d853f128a0054061941f127a028c7f44aed82ce11fc2398435002a25542a787ab129e12cca0f86f115d303042784ae78dee10d42784a9d99b61d7a427c0691e8d1d3e00b86f515390ece1d992a2881f0044021415b847616920acc15702b2056c21195a907b24a7a0d1c47300b504463ae840f15d608741a683570646069c0d1884f0e9e10940818167086226cc08889b70f3a26e434286a4822310dc21a8015076a1d7c49c80c102211d3e300801108f20b7c17080710022011c22a874f16fd213e0d1873f80224cd2207c481002e19c40d1840f0e1618c439f801706b21204574473f8206100c18a440f834e040c0d1875d109e0af420884310e7e103a218c481002e1a2c71c83a52622088a207c403081e10443ae81a702ce10dc21a8015136626b449c87a30f5226e44db870d293a1cc4218875f2c161dd403986f7018d213e3ae81a702ce213c576816905be0f6c23794ef069a590434589b3135a1e8c57386851371213e24080170ce2213a573c7a30f5226e453589b6909f1d74a1746a1a31a09ea2e9c68504f5068e0d385d30346104435442bd8902005c88841a38902005c33881a3034e1a8454091d10206452c14382bd010610a48579085135d0af6008847900f2020c68882bd1e25068e3ae81a71c6e1e5435081a31cc50af60388d4b057a5a8c6d241a380224e1c0d147958902005c33847798ad64b8239fc169285d1a2e7f78ea68ba7120400b85d30ce30b7c13a466b886e10cc57345d38eba10cc008942f15da11bcb2a45cd9336286c52393b913c515a621b80170852176c182822280e7213c03941a7834e2bca1d4c247063f00442199654834f069c57b875d2861069e18f81a70ce2040c58983a902ce10dc21a8aa307b209042e992d50a4605a4213832306e21732291c5230ad229043ce8a3e8ad31e8c3d48a548a472944529879f147905a6008847902d10c861d28278863f0ea4589831f034e1a2c0818481002e148c1908569090211fc21a832f07be0f6439f85cc8ad30b0413a432187522c4c18f842502060c845764523834e0902190c3db29de0c8419180112db9069e338868b02062c4c3ca8569048e0ea40b3848108fe11cc21b8017002211e421987410cda2c3cae484c71a6e441488787230cd60c7c88485ff0b1a18e422a8523111e220c3d88783221609d46de83db034e0b02338c1030902005c38586710e461de413c4a61819a298258ac6f709e52c4e57b87950ad22c4616989a4961f005cb014681886e10cc340925e960f040482044c7898e083410789dc95ef0ea48a5479587521e548a54ab18c52189c55648bf917e29543d38a3e917f1eb43d08a4090bf1eb43d78a5090332bdc52887af147d1e5616b85688b8f26cc3d289b88b87262c3d394a9133915a645f85690dda1c2c3ca848108e610dc21a8479002a4a34a0f933f06360d7448e8723232e25ec3bc84eb12fa261c062837d01463f722b4c8bf15d652a40b3865315622bcc3ca8b0f117e10dc57584330d16497c2e189950c6a286452583a902062c443918b07088a28cc4d98a45086a15a440c885f1082171c92e85030412278419095c6962310cc3888d7f088a28ca2b4c1670ca62ac45798795161e22fc21b8aeb08661a2c92f85c314a61e9c51e89950c6a28641e682371496040c1d4847f08e610d423c866b0e46169c2d18b070372154c2228a330a0615a4065832d12da0b04031818e8b87) (ReplayFast.packedGroup 6 0xb4657c94930d41048605c81a7002e0b4409082250e0310dcb0d412185a202e400b81210dfa0892168c1a702ce137c24c8181042e0eec8e880b904422c743d587011489048630081a702ce137c08884990302085c1dd91d10172082421b843515aa0d043dc861b02422adc3d5874304622c2c4d992d505a227d4126882510aa49aa3dcc0170449137e53880b8882710dc37786270bb508fe00b8aaf045102e60c08499047e02e4ad28171082502e611f8217030212640d381670902005c05c87ab0f4a0eec58c8a548777059c2a183b709bd02e611f8217030212640d38167077602e42a184df8df24bec30943bb8902005c3dc40b982ce069c0888217047e126405c840f23a229441238701163d08fe0d3823f09be1f948e883bb14a21c0632d89b28777137c11f85b30fca12640c08167042e20642a08701022210dc21a87ab0f4a278c52a92d513ee0df41dd90f9042626da3f2c167042e137c24c81810a86184c3868545047e10dc21a81030ebe1f943d789e11122084c4d948918c2611cc87c83f106fa41dc4fa949323191f9608181670c261c3439893a30dae52a44ed8a3d138e1f944c582110c220b2c81047e582061c3439893a30dae1f92427c3e504f51f9621b843322b628ec30183390e3623cc41f925d1359184e3098a410f4a28f2309c7af0f4e294a2dac98b0f5e265226fc217030212640d3816709be150c37685b50c261ab499886e993161e9c4ce46138e16060421b84350ebe0c6c94645b589be12640c08543047e16cc10b81a702ce16d42638d348b6b1bb43858437086a1d7c9d186ad0e6a2a9410890f906fa27bc3d389f889bf08fc2d9821702ce137c4f183390dd2296450d95cd1336173410886130c3e293411885a90b92231c3f1882f05ee0fbc12644df89be091c0088a59008d137e11f86e1042e059c3d681810a4212640d391d10e8657344bd898b15ba0b9c2a089df130e262438484cd09be224444b87e50fc616d4267423f842e060424c8111034e059c21b801508662bdc11f8b1f109e291c4ee898d0f5a1e8451c8a4922b618cc2a08a5913be290c7b18a25142a28c449680c516192c7e56a8b1f148e1eac5224b1f8c5610a257bc4370a861384b798ab994721ebc52244e1886e10d4385884f14721e9c57b8a48847f085c0b3823f148e1eac5228a5909c2285252cc4330c621182270c24700224f1a11fc247034e0044abb8046842f04440d38167086e085c11f85e314ae10a442786f50dfa18045038a0913a61e74315833f2962282c4c188f921ee20ac98e89be847f085c0c08521093204440b38437086a10cc501810314b228242a18545140227f43738ab91306456c9548a05140e2b4c3d18a0b0e1a1d7c59089d3296223cc11f930509c20bd48bf4ab98222280c52c8a09034e474408182170302126421b843515722c7c3af84c71a6d2ae6088849903022964504854513fa1b9c2a18a01042e148459089d304222c8c503861115712c8e10b811114b2282424c81810a86280459089d3042243e40d386ed0eee1cd41c289e6964304440d381670df256943bb8a070e621e8c5054a59834e47440888b228cfb0fa43428832842f126400b8a59042e08941bd81111406069c8e88b1f13a61ba45878a070ad219f258fc3b71646282210bc11114b2280c0d3821714122c8c8e84b0f9406082421b80170866274c11384b122b6210c50288c50c0622562d485c8842f29640c08521093204442a18545140227f40888a030412005c44a8b0f140e4b6c10b4b0f8dce04440d381670f46282c398866b0eee281437c860313a62ae611f94b0912b044450186e70412069c0b38601112a281c3d18a0b047e1cc4a5887770df2274a44ac60114061b9c10480172552187c1138a05085e16a404e85c9112a138252cc181093204440d38167086e296455c85430dea1ddc50085db0e62282c3d18627140d2ae608881a702ce28248e8874922fd296624c81110902296455c83ab1c712ae650481670902005c1119313140e1e745058b17258d296624083af1c71060624c81810902044452c8b1f1411296608881a702ce2ae452c84291406172c3a391d094b3059c0d38ab91642044452c884f140618cc4c1820f134929660b381a71572296408891d1161e18ac5918a02961f04440b38a070f5228043ce8a0b034e1d048e88b2314062ac430d8b0f14092c8e32d89a4961f115408881a7086a10cc2f384450c7227fc52b931a9573059c0d38a590e82044421b8017086a10cc5388a070e061e7436c87a914162804587860104d2089455c8ab10bae186c1a492d5140a279c118844513fe159c059925b12c2364c4924b0f82ce069c3a0811123a21d1c503879d1416475c3358a050c162b5413086a894e3069c21b856914e2005c5874569802e189c3198224830312642b48180964344343a3910894b310cc8db87472369277e21a843315b520c621a843313b627944ef89d5088a2b6c4ec45698902005c2b48b2110620d743198a589063069c427816723a21d1c8848b231062196c263898c964744240d3884f12ee507c263456982ce069c56587410222005c0088b23044a15a49e38ab09647059c0d38acb0902005c59093130f7208a2590c1670f561d04240801716322c2a0c0c4810302126458fc1a70ef6217e00b8371875e09e20c0c3711639)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c28f42178dfe13ca0c0c11f08fe11cc21a838682430e6c08f81670f560fb405c847f08e610dc21a8433024214842a6854f09321ddc4f0889705ce0ce4372809f15ea58a451984f10e121ae437d90f7148a29b41e4814915aa456c1ad8ab7046603f44248853107a240c46784cf0b8216f43a985ed0e5a19cca3489f481fb032c06880fd03ca25b20a4c3c90e120ce41738211045e0b2c267883d107e212443180cb01a20fd44b681b907d64ef2090c39b023e059c3d680170866052409084ed02220d7c0d3889713be2964b008f6303021bbcae6840d0c3e14bc0968a1f144a275c5068987144e0844222902e834f276c0528a20830304442198a592c023d8c36b86ef2b9a180430f8181014a20c48fa4181944a275c4c38a2706720a52090c7ab13c202942768a288223254c4eb809f125102e60b381a70172047c0c08121042e0b4418d849923a2044452a87471fd6052627686a08223069c0c081670636044420980b9023e0b4424c821708fe00543d083cd13c6291c19c83930a7e24c40e7809f1f6e5794422883f102a218c3dc83f501fe045c0c99119029114fe0d3818102ce048418d81110826291c10b89e305a202e400b835f096628ac312840d014a2b741088fca822302e408f818106360b4424c82170222069c0b38a0913a647443a38feb013e029449284b313f90e0645f8a0b14121e7c500431b8702060437682d10e1602e408f847f08e610dc21a80151a8a016c18d93a30ebe1cd408d84df89be04a4739812b1c49137e7ee8fa5025e382a1c0c65103010b4610b81810172047c00a82d08243085c0c080b9023e005409082d1818e12cc060412182220e0416889d31412060405c811f034e059c21b843509322b2c1de92d50de227f429781208703060405c811f034e11fc23986ed0e622b643ba831b1a890b460c080b9023e069c23f847305a212cc2a783810172047c10b801503020b4425980c708e611fc2a789e3145602947f5852b147e225c3dc42d185a202e408f8181042e00540608499034e0e061c091d0893311fc23984350a9e1bc4278438181720e6c10b811f02220f0c8c542d18172047c10b801501820444239893113c6073c04f83931fba3edc1de92e12c163c3c3dc4217a83e060655180b9023e04440d38167002a06041f282d10eee1cd433d8f9b018e085c51489e1014a0e4c24c84df1fb90b460b3811103020f9405c811f034e00545038a0b0f3a282439a867b1f36274c06389fd0dbe0e04052877b262a0dec5878a0305a226921f2c61311c5060624080170e720f943c992090302069c35441818222059c2408017030214fc5038a090f3a282c2e987438e7243dc13a45d38172047c088853f02ce06045048a070f5228043ce8a0b112e069c8e887470e861d242408017112225842e98afc9123279c08f847f08e610d408083652082413442d83bd0a9e20540a681bb11d2249229fc0b9023e11cc02d80b9023e059c0c088190eee225c088853f11220f0c8c648918a7e060405c811f02220ef4448453f8172047c0b3818110321ddc44b81110a7e0c1c1df88918172047c0b3818110321ddc44b801111223d7c3498af903ca5632448c8c70f5627d4448896c918f27dc448896e860f10dc21a918d060e4b5244bc47f002a046c3bc81168eef2c2c3d587a514a914fe08f847f08e610d403983879506153a0c0c60103021ddc05c811f0222059c00a8387018e1bdc44b853f118e184c54ec70d0e6229c608193a2918f28043d18d871b122b5c50548978172047c00a80c7112b1bdc21a84ea870f02e408881a7086a085c4e9833f0dbe0e043bd837b296223cc41f8807162a27f21c0c167022202e4081838114161e8c500853f13fa02947f443818e621c3408f847f08e610dc21a80150ebe4e8c37b89fd0a9202949338fdd022e0e1c8c689e6842f059c21a87a5042e1bdc2784217870202e408f8473042e069c3bd80b9023e1f9623f801529911ee608f8473042d0e0605c811f02ce11fc23985490f721f947ee83f107260e047db89e513a2167497047e5823e11fc00a86a124ce045c8c687e51122274405289ea91230e0458347e592ba02944b247b9886e10d426f86a10e1a040c3af46a1945a02944f244df886e10d466e8a9c830302e408f811102ce10dc21a8015140e060426f853f14521ddc4f080c70726029466e8cdb0d411dde0d3867b15451a863af8fdc8cf71be439a83ad0eed137e21a87510902005ca4d84999452069c05c811f002e00543ba93150df229144f080c7014a08a44d982d184263f2a10bc05b00e5060608f847f08e600543098a3d0e1a1cc408193a30dee1be42a480c7145227842958121814a3faa05cc111034e059c2408473086e005c21a84990302085c05c84df02421a8433d85430a8a184c3868731020652a43af93a30e9e098c168467b8c02082400b881923a215043dc8ad5044e0d0430d8ab704621f943d58a2b13c61b7433d83ef11fd1f964f08a2914a21b8c3a48cf48f73180421b84330c56456c55b87b9118e22bc3f188f30fca27842678a508fcb1eaca5889e28f731ee43d58a2b148e16a436e85c88f73291452886e111291a8626f80b9042e069c0b38481086e1a842ed86b90dea1ee458590f7258d1ee60d3816709be1a8421b85db0dea085c3d58b1c8d43048405c80170451) (ReplayFast.packedGroup 6 0x23fc4f142cb88661b120d5c1cf03550b1e21a801509661bc468e830706a62ba20d5c0bd14aa0b145268a47017210dc21a82c70c6618c44cd8a1b087228ac37892d5035627da163c0bd14aa0b1452692e7058e286c2b689e3148e005c4cd822705c90b1e9738a470172005c22a843914561bc499882270b990b1630f866a838718c4af841ab896624c41a181ab283e278a0d5c60704620df448740e98de20b1c97340bd82ce10dc21987ad017a03a40d581c3129222fc34390f7039e28ec35c873914724cc44f7898b058a0e0c1a082310c0e18c4508831b121e276c163c353017e15a418841c3835602f407480b906c6073c52c868106b6277c1f4868521ee3d7c3cb86b90e521ce42a996012662070c14983cb0596261c5138929143e0b1c4f542cb88722634521892d146227c4163c3410462033c22282e912fd070e4c28a0d142a249c50789e9142e0d0411886e3019e1c2426682e9078e212a0d5c0bd01d202e40e1832b06c60e1c0d58a59039e0d6a0d5c0b913be1de47af81210d721ca4b008a59039e19cc1638985141a285450789e90cfe1b8c26682e90356285a163c67f073610e44e4898d148624b451889f105961c1c30682c68737270c4c38a2712522b3450f89eb05961c1c163c0cf058d0e1e05c93130ada0d6c09086b926610d6e50e8a49087228b2195c1670f5a10cc45f89c7016628bcae68167117e262c1628341045e0b2c300861f0c4e18c451d8a3914221114aa688cf105e09420e1c0bd01d2059c3d681c3117e271c4b395cd13160cac162c2c5039e28e2195c2cb02ce22fc21b84350c02187c3188a3b14221c1c18d84b30de224ac96a80cd13de0b1e17486aa858b16cc4c5801725ce19ac11389db05ca28ea0e1c0bd01d2573405e80e906c6070c0e7839914b202e419586010c3e0b1c4e4898d06820b14a0f89dc858f1b8432d82c708720d6a1b1c4350de20c1c57684ea858f26144e082c7142d0d6e4e18987144e0b1e1638341045e083c2d486b2865702f40748a5900223d8c02441cfa626189c56341c3817a24e405e80e914b2070c0e74307886a150448a41cf8022073c023801108f201d405c931306ba34741498af305a3272421c89c2852725a421c8964839f004423c807513822bcc4b141c3817a03a452c80111bc106fe21b8433142e456c4c24181903a20da074c1670f56253c3bb80e913ea052639c90f715d503a6074816707da1eac0a48af502ce06040b38b170eed060640c81eb12da0fb4008847914da01d4579414987061cb417483ed02ce1eac40c8777030203a44b683cb0686070c06681490fbe06d60d7867f0d0a2adc1198a6c835f08b40b38437086617fc55b8233046229b456a83e92b720b742a982c100c6063c36383628303059c21b84330e0e1c2455b8a330cfe17fc2b3832b0f2d05260b387ab01d225b41c183cb10b24b4a074c1670eee20641f687ab08660fac0f08b010ef215ac059949f0d0a27d45198ab7189e29b45f082e9070608cc074892f0686033c3ef88592b7603fc07ecb13035d03a60b388190eee15ac1f580d5162606d205ec1670f560fb400a811f073603f404e814910321ddc44b80bd018224bca1b80c3060e073c4fa83c7030225b41f5856b293e03a20c0c4350202052c29084ea817b047c0b3814910321ddc44b83ed013a0e6c3d58433030225b40df835b079602f4b1489e105a228cc17383392b9e27d438480d1107a20fc39c92e11092205c43190f70aa6063c1fa829314d90d6e0df809d0736047c00a80c714520c1c29789f5078e04040a54149823e00540a484b3283e031a0a4c11f002a21ea074cab702921c1c08f816710321ddc44b83ed013a0e6c3d58437086a148427492d513ea0ba41e382d1017a24bc1a181cf029604044b68b011b6e1a145198a6d019e08cc074831885a302741cd811f002a278406083392b9e20f442a85dd12da06061f581e5277d052638381670eee20641f687ab086a13ac95986ff294243dc4f08a3314da0b9c19c95cf079208cc41e884901a225b4090c3eb291903f608f81670f560fb405c847f08e610cc09082d101fa153c51483870a5e3fdc80a845908c22ab207ec1670f5613b407e818113c103f608f816710321ddc44b83ed07361eac21b843508660b9c19c95cf107a126457a9629146613c438486b90df643dc5228a6d0792052456a915b06b62adc07e8233109112661cd83392b9e21143f081670f5620643bb8435039e13c4a5095d314650e1e08f816710321ddc44b870d02060e6c3d580b908fe11cc2a78a290a5e3f840d18e1301360e1c7e884c1202e019c7ec807916263b921c3ce1302ce1eac1c390170d321cca1c3c20902ce1ddc1f680b90ca6019c2e08fd9148a2c7c1658a5721ee29b2168c73f05a10c6e05c8a210c4e10e451c42d185a20484a0f811f093213b405c816708662a4c1c3831b202a385c3a3935d11750c6e22c845d1fe50b46090941f023e126427680b908660b4418d8ff7202a116454983878736059c3d68a1113aa283450e8f630672573c4ef8927108a283c0e787e114bd0c6e08f80b908664c1c2978131145a296444b8a0d1f4e11647d742d18242047c24c84ed08660b44983852f026228b430f8631112e277c5138a0d1f4e111450f42d1823e126480441218242507c08f816708e620643bb88970302)) (q (ReplayFast.packedGroup 6 0x124551809f0292148a04fc1ef027a079c57581b901d625c44dc893307460d2c066809e827b0f641a683a50841027e49989e5013e04f2075c3df02d207bc0088685058208dc02140d9820201a46f281291da9018602480bd0902005c5038a5307be01841a680d90642108206cc0bd0f2a281a030c0bd140e2784030841101b2253c0d183a113c2005c17089b3132a088c02a820d1c99036616181e9125e0b7c17089b3139a26541cf822f068d018605e8a070092294c1ef801100c20dec9878da50841018605e8a070092294c4f0818d0022018406c892f12ea027c4a782bd261e010a06cca3d017a281c0248a53037211fc239801503c607a44b68117129e153402d852d029227d41e88101101a02740a54061817a281c0248a530902005c41e885500c224bc0f181e912da253c2ee874313e901860248a530866018406680cf12da02cc5194061908a1f844f0833d037203b2024c0bd02ce1e04024852301b21e7450380eb13c201840c6c1b903ce07bc0f6896d125e29844a7413da5ca573a030c1670f3a278409e872b00c22a8a09ec6e505860b7c17089b3139a26541cf822f0676083417b88431056092a030c3d913c21b942398017002a1094213837b074e0d541ab89b300c2253c4ca8223125e03040c6820d013e1f8c7e48fb31c0a243409e82870ea5063619b835505ee08344ca40eb809202f40b380d90f3a281c3c085230902005c1a680eb043a09ec1a683d9074a108a075c34d02ce1e7424080170372079c0f781ed12da24bc4a780cd01d627d41ec83a50ce21082075c72b086a10cc1c7818d0aa6157427f8a3281b3059c02487810a4602f423f8473002a2824528824d060e28ac06c893106960e040dc81e703da016c4b781170a9e255406180cd0142081c075837b074a1ffc4fb88550e5e0d921c0c16700921e0429180bd14120934240801707021dfc9fb438182ce01243c08523060e11fc2398c1881b311fc23c81ef006a03642d24307849a0c1ca6382e515290afe240847f065e0f6415f4307849a0b94008958c85cb10d4474424d8092294405e8a0902ce1e0429184370866278c19f86df049a0d54170915b149a0c1c300862b0c6a291c55f82e511e223cc464883f0d9e273c1ed846f05b604141bd81ed12620be404f8954860f059c0248781086e10cc126915b149a294400894c7060d093618f899b009229444f186df067e02f450481670f0218041268a4704220e043108a4d0b52530c4128827119222bc36788eb0b8a273c339865305be1a921c0c99b148e1804528833f157e18e4172868111f2273c415931c849b09345158049017a28240b387810a46120421a8479002a10cc30d86290df6293455f84f109d61504060835703de58a410e8a35139e1a241c0424d8092294405c8437002210cc126915b070e1b140234387886e10cc8ad899b13c6005c5238227087218441088a1b0c4244ba126c0b9086629341268387148e10e450d863508c10e1e0248a5102ce1e0400884330d8a18ac183cabf0c120c1c022424d949a278c0b380490f0210cc4cd824d0d8a2afc0248a510dbe074c47c882b067e26041b1c20d136d0936526899b14a2182c4f186df067e291c1089539298501261b19345039e0124523836306b202e450d84391a3a28aa024c1cf06c60d643c08167090211e4219879f049a28e452c8a15009207bc7b1821d2b32187c4e486891462290c1c0c677088a47f2024ca5900224ad43198048849b0d8c9a281670f3e0d8c1ac824d07020e1c68e8a20870f0d8c1ac8781002e10cc163941f13ae0e1c0f78f63043a5734acc840d0c3e2a644e18987143e289c33b8211088a446a1c3c0112b9a01221c0ca11058e2832126c1670f3e0d8c1ac8705017210d4219843914224ad4300861f0c66285c4c28231283e2754173833b0422093450785032b324e64065892712c62ad41eb927a849b084419d823102ce1e7c05c843914221b8439584cd070e1f8c417838105ee0934493837b058636e21c3c5a90e0a233c35a86cf05ce0ba44e089d513d20b7c1d294ee87030cf405c84390fc652ac4d343638f0202f405c816707020b1c4fe82cb839e296450181ab887227ea05ec0b902ce0fb405e87810f420e043bb8a59058e073c50d8a2b0872291a05ec3ed02ce02f452a81ab14a20b2c52383630c02180c3358ab686c702f452a816703560fb452883450596291c36d836306562324478871a86c702f452a8167035620641f68a51068a0b2c5238363155a277c51a86db0e063d7ca35896f13ee0f2c17480d10706214ca9f438382ce10dc219822d062217fc56a8ab70c6a08cc35382dd14d90d8e5288167086a10cc30782e511e223f446492cf06563d7c4b7946b13ee0d8c56d8a3486c71c0c068954f06a7059c21b8433045a17fc55b8233088a29b427d85532b710cae33986850cfe29b455b82330bd90b9630784048597059c1f681ab017a295440c8a51068a0b2c172876c8637186c3354311846208bc55b868114d90b960b384370866456c55b82e504662c5c53642e594a2059c55684370866456c55b862b05ca1824183c4332b320c42172ca5102ce2ab421b843322b62adc304862b0e0624c41728a2b14ca23f41838311aa4a28d2183c4330ace02cc970896f121627da172c62b086e10d437d92d50bc227dc1048221071a) (q (ReplayFast.packedGroup 6 0x124505870d017211fc21a889b1142227c41f954f11f612c49918383296216f44fe853d140503b605e8a0705ce0cfc07589e701a21c0c0b380ed1142227caa788fb062252c4300860915c903b605e8a0701a21c0c0248a0b017213ec2228459140a364c33f835281d7034405e8a070e06059c0248a0b086e10d439c92d528d643dc339867f14da2adc1ea8233109a0c64466889f296e239c50186fb13f903a605e80491416059c50387a91402159c4ff856b12c203442a9806113a60cfc38182e7016620444fe88e72616226c450860109de553c33585e9156d02ce1b080bd12c2281c076894080c3012405e8a0b0e1a059c21b843505d6507c50386d90f522804030894101d24e8c96a872913ce2a2405989ff01fa154c2b5896101d60d9406881bb10b2249444e82e511ce27f207ec0bd0092282c01e941f140e1b640b387a91402018444b810101fa2582080c435086e012405e8a0b01d24b54a0f8a070db2059c3d48a0100c225040bf80ed837a03aa059c435086e012405e8a0b01d24b54a0f8a070db2059c3d48a0100c2250421985670166496c4b080eb03762492074c0bd007a507c50386d902ce1ea4500806108fe11cc37f8c1880c302f40b38049141610cc07489fd00c22ab44ef89ff01da1ae437e8121140625840688461017a281c0b380491416180431a8ad506921c6c98588f10aa62324195879081db281c55689df13fe1c0c175870d086e10d49d192d50e52279c17494c70c022ac431a862114062b5455b85a9069213bc08a4061817a03a403089fc81d310d405f8541042d018605e8049141602e42408437002e10d421c8a030dfa2bea01ec0bd08fe11cc0dc803d00c203b4500813d01d21534a0f811081d302f4030803d039e280c05c810125ce03a431881ab13f9040605e803d00c203b4500813d0372274c0808110827b073c50180b906be12cc4fe843913f618c4393411193a60054492811113fa031429480a3201104460e78a03086a1bc40e184f3266227ec04e82fb1305040605e8061007a03b40e78a030dc2012450582c5140a11fc239854702d6055425986f103864634492933113f6279c19e89830c1a0e2414a40ed809202f40308a0b007a0b1c4ef89fd13fe1b8c07681eb124a04042ce941f13a60cf405184e2820307ac1638015153e0b1c4fe81eb124a1b8c0dc8167283e274c19e8a5f01462004804883f0e964c8a076c061017a00f416389fd017211fc239801108f200544a0854f0a5e03b4a0f96011ec607944e980c70dde1804037805b014a280c7728e13087201e468c8fd881db25044fe8015124a030c050900880c300f4024847f08e600541ac8061058e07b40f781690a9e030c076841102220f04080411188e6016c163847f0a9e0124a0f8a2d12ae279429780a502950406208840306f607b400a82c703de079c0b483590e1600444ef80e5066a08b409e8111283e0402088c1b9283e044209ec481002e0ad4a35411192be248c4e88a61127d040600a80c308fe045c088895d124224f44eb8101014225ca088c2e9002a030c239805b029204440a5852f1252259450f833d019a25d41e8813c8297421c709414985d2251449a891b128e0f4419e80cd14fa04f6384927a81db07b400a81ef018611cc02d847f03ce045c3858011040e255c1ef87bf13be0394081940e80c300f4024847f086a11e42198061065a0c941ef83dd07b20afc2018a4113f225c42bc86f30a0e279451b8389251501863ca803d06b20184210409f88fe11cc0b5854c80c300f43ca875d039e0904024848108fe11cc00b8279027a0e9c0a4823f0a9a255c52089b913ca2924296821309ad00f601e8795007a059c03087a90e06012405e84370022282c500809f124a0d2c07689e705d2052c57e81e107d615ac09086730d0a19fc349868f0562225c0db86b914da2adc2ed80cb079e08cc501884d119a52da0a5c0bd00c2059c3d48a01013e249407689e70e5a0ba41a58049141600f416187030372258406683d1029a052c1c681ae82970f4406682e906961c0c18c87e10295053633986850cfe29b455b8069053903b602480bd1416059c0dc873925c251ac3bc90f70aa6159c33f896114da27fc55b80cd07aa08cc076409f82ce01843d480bd14020124505803d0372120400b81e503d603ac904946a807b059c03087a90372012405e809f1416280401e873925c251ac3bc90f70aa6159c339867f12c229b44ff8ab707aa03441198069031e206c41a829e81db1c0c1a580ed0ffe4b3c27c8848807b059c03087a9017a027c500804914161c0c0dc843313ce0ba401e8afd01660794342867f13fe24945368ab7019e0d2c1e7823327aa0c6201ec0bd013e279c0b380610f5228040dc896101d607ac492838d0079052e1a580ec807b03341a5872d0e0600f43ff80ec807b03341e882e9009202f45058167109206bc342867f14da00f455b40eb802a11fc08e80bd12c2279c396894115120d94080885910b6210440a814d0a4214bc4fe80eb124a0b944e984ed067e0274ae740eb87a20ba402480bd1416059c06681b51731027e0b380610f52120400b809f04f2012409e80eb03da05244ab40eb8e06059c29189db12921ce4a3582e7067e07a40ef83a721ee19fc495896715a2271c51d80cd131601a41ea8233059a0a5a04fc16700c2) (ReplayFast.packedGroup 6 0x10cc31b41bf820610dc219915b048e00440df89fb053a01143da823a853b1e0424084790d12270416788dc84771e0421a801108f201bc11d896324b6283c2ae922b22f202047c94295820601240b482470066004423c8295037e0a7433986770d46270411b8a950f6a4a0c03782c107c258aa14ec011008a05a40ea8033086e10cc8ad8049052a27ec1e6803d0f361e143c0848108e6004423c829d053e01c434489c11e8a4594034807f00f6258c84b83091ce10a7e48b8867007a1e6c08187b512c6071c1fd8399134d0a7616a89a6852b53f42198655086653e48d841d5852e00440198045007a040c23c8aeb0eba075403781e302ea1ed20eac033002201141ed875d00920d5473d82370faa1f4c21b843322b6040c240847f08e650bc0ea84151c720dbc7a08175074e0cd42a6823901e2026a12ac55515c6285c3078a4a8473253c4a68609128507560198011008a1d7423f8473002a107c35f81e320ae31742a6864e82d300f40248247086605a43e987d50f86294c520823908c20af450e4169853a00f402484370866456c123803304aa06e40ea87bd0f8205a40eb8041052a2b9450389fb0c123d0214ac1db147628f414a8a1083ab06e41238a0b0472076c0ea8f41148224cc3e88a530c12010450e4255853a0124219824704aa08e42308033002210cc50e80452b32195451b8445228e3d4c04091b084ab0124219846102d200f43e087bd009210dc219915b00660044022803d0f36095414f8a4b140a272c51d8345132e4bfc531429f853e281c50082bd8c12132490d429f88660a5451e89cd09920b3c32a9148852b10cc3049151059e271cacc82951389095601e879b13f6270450c82cf07920d1436c825507f90a760248103002211e4038806f052e0a7438687b500890a7623c801100de01c42198a1d008a2b7c3da42978092531a0ebc29703aa075c5004297924a076c49542958c12132422291ec809300cc31582951546012401e86970f860a5c524829d014e474432d89b8853b00f434883d905390a5e14a8049007a1a4455183d900660a5c14ec83315d50a5e024803d0d2e0a5455183d906aa040c0198473002211e4038806f014e08dc5e5805d052e107ca0181930d8252b214bc03d0faa11fc23c87c30ae61a5c239841508620e9c1b789ab135a24e42a685570a5a1962024c29515460f6431a862b0c66180421b843322b6040c0198473149a294452380490f361a5c34887c314aa22f447888c90d9e273c11b82c1053a029c02e89b70862461a024c29515460f6431a8355020600cc024842714aa1c3418a42958c5618cc31a8601086e10cc8ad8103006612042398017017a1e6c34b869104d2017415e89af136226cc4d286db068a1c5c47e8867052a0a5c13c429588e60174008847900e2267ca178f430b820a5214bc9a70066004423c83e11066029c037829f052e11144d542bd8902005c34580a7287d0ad65288999148d0ac697f83fc853f10d42198d9c853b004423c80a700de352c6a99592852f00442198d7f2b250a56167899721de01fc78f403380660936240801729c902f605e803d1411090601e804914a908fe59a8af11eea02146fc422d845a4be4066896c845b4be451e892f12da0724402421fa5f2294a019c033007a1a7418f421b9c7a018603f8df2806710dc219899b0436291c10f822d006644bc3038a4d0bee1a540304033845a086c523803314a2266c108872513c508b60198a510c621db210fd367043700cc52884370dde086c10f85db0d362af210fc21b00662944008862d24e9086e0198a510dde10dc00885e10c5a011a019c0330436005c34d869d0e02088c2144033817a282416f80bd1412012452a83df0e1a086c4cd83490e060b0c21b80170022273c030822f28d61e4c4fb86b905d20f3c102831b041259041228a4d1a72182c06592790065086e24080170436087c030804914aa51ac13d421f9336086c4e7822f148e184410f421b9336086c11886811499086e523899b0c22086c10fc79b2bba23e441583490586094210dc0bd05be282210bc48326a904261788108822b051408a420d8f822c4a0f0c091150d074e32394d0838705ac44041bd8dd6201a082c357020906ee3cf821e836b1b740e941af8f9e086a0d5c5612285068e3768500831b134c2b7403b897600ea0c3c3df2d7900f63a0803c82d30b7433e414d891e332a01fc03f2ddd052e31e85be829300943b84121891e536a08ac49529c1044624a8d9a820312549b240fd8b5e2e32075c4912cf901d613e951c80c300f405e8a0905c21a4c18f403d80c200f403a8357002e0874a24407580ea0044219958d08c101d6030803d009211fc21a801108f20054219876d06aa0b8453d82db1502109c1ee83d912e201d408e963f030d02ce263898d12f6084c4bb4061809202f405c8437086a282c03089d30166073c162813d14062814492833d01d610e430289fd0de24b5499889e713060e24076c231121d03ae05e80b301d6280409e892500c211fc23989fb0386151c0eb811081d702cc05e80e9858e27f416580b88167059c05e803d140e1ea450085a5017a059c50387a9140201844e9833f0dca0b9c0248a0b007a154c2b3856b13fe258406880eb13ce1cb41c480b301d224940768aad01fa239c18b89fc81fb02f4503833f0e06)))) (q (q (ReplayFast.packedGroup 6 0x91c23f80110086078c52d41ef80661f3426c8159020a211c066824708fe10d400884790866010c0f180f30a0615d420c415980661f340ac8033076a00540f7835703d2572c211875d07b22de20f7c0cd048e103a0acc0330f9a1d7400a84d9018a07a41ab8033076a0334240847f08e610dc00884790172572c2118159084a01bc197832502f2465c15280cd048e005c0088223008e115420b8e54820b1364019847f002a1f3c08283b503da150c0c3875d02f2466c0ac410589b200cc00a81ef26060414061832d006907be066824709b2004400a80c702b6010c01987cf06ae07bc55442a5848e005c1118437049f02cc37a81e78cda178a0c3c033076a07b42a1875d02f9041698187cf002a4fdc1d981ef0185033608281870199068e0089056830f0b841aa879b15de056e5558032819b00cc21b8435019a26743868731030e040c33f815b0daa263c46486f50dda1be4478898d132a25ec30194b082b719cc398870d086e10d408194a90cfe1b544bc898f0dea1bb4119898d296e2652066c01108665954082879b0066068c4c5824f132a1e0426c80150c02056c0dc81ef03ce07b448e80c312b224dc1a580a1019a4c0c484897a82b700cc008801504a6010c1ab87ed0a4a056c1ee80d51575094e3ae8103017200cc008847900e20b7c21281750e46029a127c0b9039e2964127898c83471e6c05c87a3132a073c0d1898d0c62093e21c898484830bec2ad8958835b28e451e89db0db606ca082c0330f9a059a04fc737013e03be65d8cb318fe01ec6ad409f8902005c23c94d927e101261aa840e807b452c8b685c121e100ce0248011008e0af4318809f132a00f40a5803308e603bc8a58d0b05cd03be16989b2813f01240088047007a09040a5809f0f3600cc36c80ef020a0d240d6914b22da531c300862904a6170452142418866188423041ad869208c430581ad04a1041607780490022011ca63803300920044023803d029645b48a580170c5226342e0822521e103be082809f0db201240088047007a052c021879b08fe11cc00b843501de262ca6386010c4218a438a898f131a23e42d488c5054a342c1278241044e23a44c385470a523df40409216854b11cc0088479237a021c04480811d0a42a47ab805b03ba01ba127cd0b0b823e0c040921c848344742e480811a163ca20ddd12f226617ac889414b88661a5c23040ef85ae041416989ad007a1e6c04f86d9057a1804aed88f91056012400880470c52188434b810508fe11e4021959902961f0c2b98349059a06ec118824f133e1d740778a311492155c8e682a526a503be104803d0f861c4c04f879b0066084407789a083770ba44e5414b8692041438180490022010c04f803d008e10cc50082cd137e298c34088f9140a20ac118860b049e1184118959913fe280422a847f08e610d434b8629140608444e988e90a8e27f429484cd247a472c6e1814b2d6d041604f86d90e06012400880432b3200f43cd804708aa10cc3ea87c10d8a118430086970c4204140dd83492bb623c447c88f3119220ac16b8a0b13fe280c50282d30e5616a447594c30422274c17289fd09de36149c68dca837701241788982820b027c36c803d0f3601240828983133a26341a2872b0e2e23cc4598b9b12ed041604f86d9007a1e6c1a495db11f220ac1288231140a290c35789b0813f00f43cd80490022011c219899b013e1f443ea8a5114121184362834905ae180431082c70569027e02480110086041407a899b013e282416b80e7008e1154019847f08e63f5c8a581bb0a8e1534960815509b2399c9d6903a837713b46008a2a820b28fc04f8a0903b601244cd82d70066423204fc049133600f43cd8011008600cc3e9835714a2027c082841f06f606ec06a803513c65504479883f06c612c20ddc09f007a1f0c51f8a55037611fc23c857912de07248684105947e00f43e18a55037601244cd803308fe004423c83db1a960f744e7857912de0b3405ec0691e7d027e51f803d0f8629540dd80490022010c23f847308f2005420a81e303d215e408b875d12aa1534567403d80920044021803308fe005401e80bd04820f7c1ab81050eba0b2c99e80f503c607a404f81170a3e255217dc5530aae08ec4c442f185aa25da174c681136106ee2a9855b0aae25bc11d8a3481df26b44d989b92bba23c44799339116606ec4ad80ef06f60ec4346893881df0f7400a834d061a0c2c20f8a7f0dfe03bc06142e780ba2e3a16dc9fd03a22512165d34704810b1e47c8a4d1056044a162c1ef25010b060538e62857f007c32242bd886601240089654853f27345038af312d90a768d290b72a1654aa14bc07d00f238ea14ace6500ee422a0b4c07f1e75012614b8169143610dc219915b149a01240088295088a28d4acc8044852b286c21991f9158218243178a5084e328044e38af312cd038623f843508f210cc27f850301c215e20d9c33f0366550211dc43508660384283423988fe11e40cb857883ab294c2ab8a3c82d30124219846102d106fe239805d02e905a60ea81690f0200f402484370866456c123803308fe11cc0088015037e0c8c198870b04e21f5c022823b04aa088402e817503ca415c2d081eb0786193c11c423b8866359c6d08db51b22115c044823b03ca348a0dfc04902d207540198295037e) (ReplayFast.packedGroup 6 0x5f404e80a303b628e44ed81ad042626b2051ca0313a606cc10989a4814300d450381db147900f60b3809b007a16448b380831d6100f601986f90dea00d400b8a0114720fc41f991430ede08a401e409b80661bb404d80a3006a059c1f28105140252a405089c6820b059c01986f90dea00d400884790f5e280c4e994a900e226fc789806912c22c0c339867f140a180c11994b119ae52da051c03502ce0f940198a0729522734050c2cf2119026e039809b00661d843b286f90dea00d400b89d30452268416a90b71c65026e85480330eca05f43b086f90dda1bd401a80170142281c522809b045226cc16a90728143027401987610f361bd436b80352a8206cc19f88f3107e0be404d89af0722280a04dc5c121a901ce01a8033002a01cc0eb81f901361e6c05086d70dee1d9437a86ed0df250dc3b08137123625144a5894f127a028c7db8fc50b8206ca050c105006a01cc0eb81f91a2e00cc56c809b0f3611fc21b8435002a02844a0891b12ae045c3ac87370daa29cc394811b204a03841a1895708fe11e42b98947019e155c0ec91a1215a11f454d90da822f11fc23c871126ee34842ab89468143026c01a807303ae07e468b803301422b8468f81350fca4092050c437086a1d640504105813600d403981d703f2345c0198437086a25240df8ae10143041436a409b806a01cc0eb81f91a2e00cc23f8437086a00540b380ef013628044a480a102961b5439a92a90236262c81282d7269902864a4803503f200cc00a86f70dda1be4a1b815b06f604da04dc167006a01cc0fc81d70066005405080bd0186026c37686f9037a0f9204dc7a7006a03bc68b803302962b6404d8957145a1a8408b409b890211cc21b843508f20bac2178ad90daa0dcc04d8956814300d403981f903ae00cc44a89251282005406189fd0a5602847df41178a563efa039c0350066005408b837b00e61bdc3b286ed0df2059c1f280c702b606f44a089fd040e274a0dec015018e1ebca548a29129e27844e6852b014a0b3c7ec415b806a0f940198a011292288451e89db03a20d140de883f2952218c4e382cf261101ce08b8035006601cc500894903a2056c0dfc03514020dec0198437086a1e6c3b481030eb22b64387870b148228ec51e83cd068a0fe443288f5034e28e42ed86010e39069e36d86030e2d01ce019807302b7059c99f814b806a00cc54e83e481df1c2c38683e480e7045c0198437086a1da4081875915b211fc23c9377006a05d40fa80ef03260cbc1998711151e342c0398d8f1516251a039c1b71a1601ca08bc15b002a00cc23f83770236592421b8435022e1be41a8830f25d629cc36a80110296415c0df41178066225400a8035018e045c4a0894518020b5449c41178066225400a80c708fe045c01a81370326069c0f781e313fa081e29580a5201107be4eb852b2012467c0a08eb083c70e4c8a182d5132602944d441a7802a031c50089db034e0e4c76d89912285077e4ff8557141506be16a89ab0aae26e20d1c2411339061e019962b0ef9056e01a803302b601040c380f5112a081c4a28941126e0b5c600418782b6010401a8b1b1282252449b82d703b642320adc035002e004423c801502b62c6c4a089490aee05d40ed84c91a2e422c1678297127657ec789415b8066005c008801501ea22541038945129215dc2648049aaba46f201ac481002e1dfc0ad87950066004401a87cf058a4c0421040358f2a00443ed8795006a00cc0c38a21009228b40d187cd0841068e20d835902ce1e8c51440498092061c4238035128a1e5401980110f7652742108df12916065c0ef8e2e830f061c0d781a283bf005490041af806601240088015086603d406080432b9209a4230418795ce00ca082c47f002a1cd43ab811b163503c601980df886a0bba05ec895006501260198435002a0ed405e80df020601242a181af030e1d740f193f72a5e1d44062404981be040c02480bd00660ed401a80111442151405d877b0eba078c980842281bf01240198035086a1f3c0788a20809302f401983b500921f34212404983be00cc05e875d0206037c0f18105076a012421141e3876a120423f8473086e11e419783d907ba465c94f40df81be00cc1da803503de078c20483df0ef6151451641ef820a01220f1c0df017a00cc1da8035086a108c3dd80f11459037e019843501e200cc01a81df01be059a0efc7cd006505661f18278820b02f401983b50f9a120400b877f2a5d02ee05d86f7019903c637b854509d502f601987cd02ce077c0f481ed076a00d405e86d70dee1bd43768a211252289451487a3145a52a498789c3130e0b341178611045902f601987cd02ce040c0f6803515b202f40668a21145a037e3d195c51451033621a854509e502f6081803315b21f3423c801103be01bc0f481ed076a00d421a801502ca1dec33680df08fe11e42bc8017017e572453c8a2112ca28b44d482251386156c17082c9017900d606682470022041401980351872010a01ac033020a4c0c26c8015018603c401a4105820a1364019847f08e600540ac805b108e031c0f181ef043a026c87f8136843b1f342408017127a028c48d8357043a09d20f7c1e309b200540ac80c708e6016c01987cd04a609da0d3c1a71291078e0f78159020a252426c8015018e211c239805b019a)) (q (ReplayFast.packedGroup 6 0x1dac01a8437086a0bac36a8323061e01bc0eb809b0a8a07e468d409b908e059468d406f88fe11cc61c930c807b11cc02e803c80ab27844fa833914a60df4a51886126724194ad5855303aa026c4b6403d807a00cc02a809f0dda02f40378166817b091c01a803307ca52a4171409f80aa091c081803d006a00cc0088ad900de059c1f29333013d02ee01a80330e82282c52785ef13c9027e01a81670e3e0f92037c69d07510156081803d006a00cc008843300aa2b6412689830dd2059c34e965480ab00f401a8033086e005c21986f50dda1be402a8a071406260c4e9915b134a08a4502821315a623fc897837b0d3a1a643bd405580661be437686d700aa00f40ed806f13c225ec3d783450e320b7447e8a5d137501be008806f0176010a037c05503b600cc37686f70dae00f4161806f013e02ee240801729ca00f204fc339130e24dc2da8393014a299a037c33900aa00cc376803d058601bc1f1824d132a16d44ac954125fe072a037c0330dda1bd402a803d00de25f44f889f505ba1ebc4d189bd07220fda037c33900aa076c01986ed0dee00f416183c706fa0fd443288f500de26544c385b5265101be1be83390dae0f1c02a81db007a0b0c1fa886510820be404e80330dda1bd435b810308fe10dc21a801500de04740bd875902ce1ebc55c925d136501be01986ed0d6e00f401a8437086a03540ee817d0eb224440b383eb07c9015601a80330902005c500806f00aa07440ac894880e700d450082c3006601cc04f87c5267d027e01a8a01147a052cada88e080e71bd437680bb1471015601a8a01007a00cc02a89db013e1b5c37a86ed147201cc05d898a80e70b744d689c7079201ca05dca3d0c224bc44d6409f806a280419c8103058600cc21b843515b229041e6809f0daa1cd44f7837d07ea219442080bd0176059c1f292a9039e262c51c8211136902f633689ad24ba28e202ac103007a00d401986f915b2015434d869902ce4b9c1f24055820600cc37c8ad9006a280401e80170176059c3bd83e5076e29dc9548949135a28e44c5822500aa083c72a40bb82062b6452083cd058610dc219879b0d2a1a743e285db0bee28f451c81351475027e50082c3086e1c3c38580ef147628f40b383450d361a741fe85db10ca28e447a81a680df00d4500803d0066004423c806f12ce071c1e58aa30e6a027c13882dd01761be41d6942914e502ee4c589ad020610dc00b843513b6088c1528073046a1b5c36a409f806600d450089670796071c0fa81f7017630e451089db0dd626b4039c339058610dc1c883f510ca210492e82f71472082437a8204807b02640b3803d00e600cc2408437002e10cc08187c50f6e027c05e915b017e032c0708278826f02ecaa087190dba275a070c035006611fc21a847907c60ebc0fb8579228602ec92d8175072227844f289d712ba056c4ec40cb806a00cc23f843508f22a8c1f181f70af202ec92d82d502e902fe0dc803500661be41db8c39069e30a405f81f7061e08841f1809d019e038406586c1030d03868a180e113ea27c44f98135868a0ac40d340e186fe17544d989a906860ac4aea40cf879a0f1c4fc40cb83720b5416789b31352247c4cf94a7046e396c0658334817b00cc01e8073006a120400b80bd187205640fb40bd806610dc00b8223049e01cc01e8099013e02f409a80170446059c01987b70f8a00d421a80cf02f604f411c86b90ec204dc5b681f724b605d485b829d01c239820bac9b3137226a44ad89ab02b70d14284413d813202f409a816700660044219813714e61a5cb2a413780e600f40088aa7008504d601e801501ea0312066c43703cd02fe05f80cc82370ff416b81a2813f01cc0198481002e0dc4081809902ce00f4019811b0eaa027a08dc09902ce046c0198481002e29cc13c411b806a269401980170dea1be43b287611406274c114829d1cc242dc10980e1850a392a04cc0350066120400b809901c104162408017006600d4070c3e5295209d2050c0351622260a04cc033006a03bc3768437086a040c36a8735154500f601a8033007a02643cd810315b20f94050933f03ad0286019879b006a040c56c83e52552028484680a3859e0b5c2e18978814300cc9548035002204f4021409980e602640678032813300f40198437086a026417680e0813301cc0bc80ff02ce026401a803308fe4a7c3e287b7140e27d452983c70e5e0da442b89130f0e154c0ea809b847628ca04cc03d00e600cc05081670136345c0678099014626b2067c48110bd028e039803d0142059c04d8d1700662b640518437086a026406789a301c31cd40ba86d4819f26e41e6817d013a05e407f8345006611fc1b0872f253e038442b94af0eb630e405f891f1352529c99480cf11e226ac99c823b0aa61e1a070c345122623cc99480e113f20f343c385530aae08ec4f640e190c6244c1e383f907fa0df40708105035e4192082c9e5017e28b2051c03302ce00d405189a5013302646848e3322861cdc14790948133026463b8e350e6e0a142c240a3806a00cc21b84350eb22694684809918ed0286389814a813700cc03980350f36026c0ed81c912c20f8c551409b806600d40eb8c391402276c0e3954112ce23f41f1886713de238416a89ac807b01cc01a80330dae1bd437686f90136028401e879b0eca) (q (ReplayFast.packedGroup 6 0x540198a5900221f1c022401580de026402a80b902ce00d4039801506b61e940508a28802b01bc01a805508e600cc01e808b0a86016c0818437002e10d400880150e1a499ca54820d15b2225c3af86f9231a031c04d8963138215dc06c89e8813700f410680332952499c03780550172026c039c06f006a00cc0088072811701bc01a8055017200cc008808b14520284039c6f5019a49d4039408b80de00d404c80550172059c3d2808b06b6027c516408b81320d1403780350206015401e80330e62499ca54820d15b2528498a808b0c02168c2a980a500de015405c809b88660a4c04d806929a5026e037805505a202e2045c08b048e026c037803500aa00cc398931502062b6401e94a124ce09542d1806f01320d142a980a3014b2834507952712c5028e02a80b908661952045c09b00aa00cc398931502062b6403780350e9e18e457f808b225d026e0198437086619fc9488a6a811701540198731262a040c56c86f9016500d601e8055006610cc23080112b1a1fb431086350c0202640b380350116028c37c809b0dce02ec3d2894f014a0e5c2e340bb933a293c16b8231043d029652989951496253c1e6834105ae08c40e892de814710cc23086210c6a1804362809900aa059c05180a50f4a29144ca8a4b13c20d0407640a58866118431086350c021b1452480bb1339028e01e8055006610cc23080112b1a1fb431086350d8a02640b383ef01461e94524899d149e08c436640a3929e0e4c4f0408b814a022c019810315b21be401e92670f0201542198461002256343f686210c6a180436280990e8225ac4b48959126a028c4ae40a58066040c56c86f929521e0401e805508661184008958d0fda188431a86010d8a02643a089bb139627244bc893b01470e4c2f7408b813200cc219803d08c218d408186210022005ca548245041a1c34ac6848115e6213c9394035807a0154019843308c20044ac687ed0c4218d430080990206059c01a80151452261c513894505b60d143d282d7046228b412892672952083456c8897105a20a44b289c30df21fdc43283cb00d2031c0458a8d07e9027e08180330dea2b6402a81cf013d028650c84391489027e50e80330dea01cc30d862b02062b6404c8a53133a293c36e82d70462202204dc09900aa059c019843701361e94522866d2971026e081803315b2026c3148a488137040c0198ad900e6292204cc03d006a00cc04d86f713fa015405c86f5140610e44fd80e9140e1be44e9833f0132004421984610c6a1884ac68983140a1fb41188941014a0ee204dc03d013600d402a80e9140e028c3148a030c42281431a898304620284366409b814600d402a803d017200cc4fd809b130618ac04f409b806a028c4fd80bd140a015401e80e9140e00cc12383490c7203341048981105e23f40da809a817b00d402a803d017200cc30d809f813e280a051d4c7006a01cc5018055017200f401989fb013f10e404dc0df13f9026601a8055007a03a401984370c02026437a8c16813318045038ad3140618445724073806610dc60b406f81e200f202ac0330f9600f601a80550132059c019803d0eae1d8c500847f086e10d423c81030f6e1b54388937703be371202ac03d006a00cc23f8473086e10d402a879b01de01bc08180730a921bdc56c86d507ca1cd4a0f839c80e710dc240803d006a0154077847908e600cc0378103232e0dec3cd801700220054039809b07ca52a4038827b07c64b848c685fb053e1ebc138409b8066005c00892a90826089c61c958d25cd01ce21b8481007a00d402a80ef08f211cc019806f0206465c1bd879b086a01cc08283850dda1ab436a8aa50e6a0e444d14073ab4a0eea037c055006a03bc01e8033086e10d4037809b03ae0fcc0ed81c71872040c4ed89670ebe0f8c8a189ef00e609344c5409b80de01543cd80b9006a03bc01e8033090211cc21b843508f210cc081875f232e469404d9143013e426c051805d1c69028e332919c813f469401e80330a8a1e6c05c847f002e52cc0b28067013e10bc95484130d5a1ba41138aa509c20844726409fa34a1e6c05c8067007a11fc0198545296600d400b83bb07ca1cc49798ab90b72170473e8cb11c99026e02a80350066028c16792a907ca52a44e387af139901be0818033007a11fc23985490dee00d402a879b00222b641f292a90966010a02ac03d006a00cc21b843502ce1dac3b1875700de040c56c86d500aa151404d809f259213c204fc47f08f24ddc3888d211a1a027c05e8393022e255a05ec9e50aae276204fc9db0726252204dc1d103b6252202ac03d108e059c04d806f006611fc23c871106660cbc385870d26ee01544ed8a21148228bc51e83392a821424478896710aa0f8c0ee89ef03620df41c5405582ce1c34388809b00de00f4290803303b601541a2813711f623f445c88670b2a1664264809f146e283c1e680410235027e0ed85570ab228744b8804107c6267406782d707f9015623f847926ee1c34385832f0e2200545298a3300aa155c1f1832929d2348204dc09f013611fc23c9377002a01bc062803503ae00f401987670ed611cc68d8d7519c637146e78d8903ee52cca49849102fe324c67e828f1201027e019803d0eae1d8c538409b80de00f40198763086a00542a28ae880df00cc01e87570ec6) (ReplayFast.packedGroup 6 0x117406f814c80d712dc0c582ff0fea01aa0a9c087014104660a98118853f142c06c41d5892e17f40ea8e82853b3ab403c8f788237058c07a852682271224a4c406f858601ba067c113019d032e08d80ca814b008c05242538926094a0ebc49503ad0536243814c852f00ac9f6429582365c2a114c4a504510a4e0118aa0851f0094a8840b3892a02ca13dc4950e4109d60ac94228193122406442718fba4da20dbc6fb27b904f609e81b6808f011c132935a81c71354071850684bf2344757425984b21624b5840b5816a5522075c031097619fc075845284a309448ce42559a5200620f9c1f3275e07e2129c01f2cd1090e38896588427084c751420d841a00860108243011210020f7c1ef233909461288ea5028a383a128c14702823ff20f7d26903de3a920eac48d03a901d62de8074849f16f406c413982720362126d35f0b0230fa122c145041d033624480cc841b083428c859a80eb01d48f240d9891e036201dc45500764a12120c07f001508ee0408ede847311748b5423581023d6206cd1e511520362119cf730cc23b82117c4dd0f9100e60cd8038844b050c112422d88aa415a115c6951bfd08a625384ab1ed1089e144821e844b160c285820f89ba008c090415982b21a3c10740c38946030a110c6b7250d087e2de821d89260afa107d2bb040f081c45b8df3041e081a109c0791ee1081e1038f708423092413e82f50291053e07a90c1029e14740ca8ab281c30384475420f81022e3a106c2970529081e8ae80791d450816939920c83df04cc71341598c824e1c007815880eb4a4c03a41e7825204bc7d441e5834223ba0e9c15303a5042608481f083c7098443e40c18606058c06041df88ae3a120edc4e90c85076622d8eb483af1434b6441d5890e122474341d19bda50d474441cf800a3cca0e5c0051ef907260028f84838f4b2408f8108837f00147c741bdab3e3ac20dac0051e5906ce0028f2a836353549ad41af82ca042429c41ada47e160492341a7856e06760ce8dcc82f305e47c6406f80b601ba067c4bf022e193406741a38b1e002a0cfd20f25763baa0c4c0051f15061e95d906c82fb2a6cb31918282f711d4238878f034215f20bcc0a723b1057e28b815e82eb191c39d415f82be074a0b3c0051e5105761a6830a82b70a2c19340f9ad4a0cd407c96ec82b30aec13a414d88ba5032008c01114d1052e00884d0827b00449f2413780220f9a09ac0112e2d04b600883d281c7004407140d78022035a08ec0112be900fe008803e823700447cf411780224e82089c011251d0416008936081df004494c40eb802213d205fc0110909006600880188017002c05f807b000a3c4a06fc86f11162262065c011005607fc96583011ba5031eab38bbe8017002c71e40bf801638f401ac087211900861218e330102379a005c00b01d6008401a80d520f100d6010800b01d601640ae902502e642e485296a71f72137421592bb217a1704a3982fd10d60d8469393df217d008600590a501d64aec85e88b12136008483c805d00b20f1424e811f08aa42e408280b11f710086005802111b642e2010c00b257642f42e0848b00423ee426e872123c9008600592bb217a17042458d6b204a466426480b2801703bc014842d009e03ac06592bb018e05ccb53805900ba02fc08f815d08ee409408980d5006a42ac83b8fb70a1a0084047863f054e42cc0cf881300164f6c9ab40d580b209849e883ab1ff100d622b805902ba409402e8477023e4aec0b980bf2d4e00a421681170a1a035408d808f01be4f8c0119665281618fc2bf806910d60a9c3f98877222e00d208dd6a71f79045e22b8477005210b4255804f1f7e41fc04780232bf221ac43787f324e221dc3ec888b11da07ec86d8275052233c488b4113a162437c7e2845701be5994a05857f0b0201a443590e50fe621dc88b40d58a1a12ac027863d029a18ec2e08fb2818f03ac07788b1018e016402e811f08ee127408995e90c320f149638455052202c431480d5022e046c08290b30cf242ba08dcfc70cf23f0a08bd0e10cf2437206ad0a30cf24282058c1ff00ba11dc95d8d6b01aa02c2089c0c7215203ac02e849d08ae15840898d6b022e122c7df907f05ea0a2c2e09295271a07ec90590e0822703ac077805d08e212742b0845708ee044c08bd19920f9044e22b907f051657e49c6886b21c221dc9ef82a7089646342f38688820b122c26e8023281621c43fe825f0b661c82078c261045503be0658f1281db0a2cb6040eb819603a67898081211902c6008805927a207fc02e830108ee4b1c9f883e10d721b249ad947b01624fb42ed40e1a5a2044a06fc457235d036626e853281ab1b049f840cf8e7a09e2065d4770195033628585810a69032e0638653014e42a2063d2bb21a903160128838817f122424590de817b1d34245866308c6235a05dc0110126006205cc0051ead02ce3a688aa814b04b436840a3a29e029c79f40a1810237ca04fc5412d99026e04d809f010e01e485380a71e21027e04d908b0a96422204dc077010a020c79c8d0b2291026600883e92e2d022e82981e51b9900de01b9413097a0a440c4845280e7016c876806f850a43e202dc28b0be90156145938c807b3d3c0b68ee8806b48bc7cb807f21cd00ce785900c802f115c74a4015a8e64ae40754011807a))))) (q (q (q (ReplayFast.packedGroup 6 0x3de70b8e0d018a381206ec087002901e60a9801480eb1d343ee8bd8802b01e47fa8079002a00ac08180752b1a03ec079957d01ba360c829407580f2005403a80dd237e3f9c95d91c31b061a8c8e282950006441206ec079116a005203ac49f02c2051cac193d6802b01e495d8015237900ee9e8938f00b20ae403a4003850a0bd412485bb0005005690b80792aca00ec00a879b0d4a17c403c919d0ef61d2c098826901ee01242768b7305a6037207bc103257a03d40b092a724fe0034017802d0946192c9dd80f703e605ec2d14131802a46743a583ef0f361dec01d80792d5601242768c250262449480182f502ba2ffa098d19d1ff650540a881e90605005600a9217243a00ec03c9565233a09a4142874d2d56012427680dda6ce4f442eb8a73178d0056910803b00f21a44b558049002a01e401d80dd022300c422f944f0c465a1422740dd80f200ecb5586912aca46742358131243a123c215874d0292167c06e811129a64164027850d2dcd04462b8912702223f320a4c14929a640d402782dc802b48949138015223d06a62e0828e829315c488e403b8d4601e4326956500764f44963805907c2058403ac15102923a7201dd21700f255948ce86a301825aac02484ed007623dc7168ffb060e0c340188655153500ee8ce86a300ea00c401d81a880eb04c4214865508c201d461687dd245906a6018919d026206a489291210fba08b20d4d19d0ae248720a4c6b90d92176c2cb413184fa0a1489240758a1601d48928fcd18660b7a03ac13100ea051491887dd0e9a08ba098d0032dfa15c203cd1bd00f21e6c06081030426029c01581311916069c36992732b19051e01580f52b1904c63cd943502b2040c17b9605028e46740989121206a36c413f82b51ffe597c9114131a86a1e6c0ce84190b46487c3c1813117a5051e90b828303524862090c0f50c29030635481590d4d01e68de812100f2029c34b922080f33a8c0908079050e097c7a140798242097c1668121065e05240f7965f1e8601e40a38ee1018246720f7c121029201e491994d28293048419781490d2e23420a4c1491e860a7403c863d2d6e3c9a0a4c21d00f2534a090c2131d4650d412880a702b21a9c0908283233a555c09882db115a11842768049220504c613f911c824350d4128812105b61184b2384ed00922eca090d43504a2029c0ac86a703aa0484276804903de555c3b48253023e0efc5d783c306de0b5c1798131025205248004251814e056422a8655282654c45f8890705663f520f7c25104a6115434186548243029c0ac86a72c8e598495f84611aaa504c483823722e650f4090811f03de1da41e14121a42e486c090911c843b00c410e425f8d2e097a062c459018908767a18d0b05960872197c69111a10cb69608ea28657115caa943298b1a48f20ecc1d91d2902f624580bd08c611b4abc84ca864f161c79d943522d10c9625584a71bed0c8e2558dee86433c947b38f491dbe0bf62e082fc85030a1414095651e410c7eab28f4c863700ac17743198916129422b93492bf10c5e248954523c9030607a80c1001a4fb2188cefd1dc602948c184151e950c3e7818eed014a3d42184c45d1f0102b6286808f27d64d5c29b80a9015a0ffc19e8859100652f20cbc59f25820544681819716d607d43dd830884ab1134ab98254861b4124818807520b90c262769414860f123c7fd8023243a1d3482c850d1536023c29b8455114e01143fd93d88607123c8ce8303014a4162181d19d08aa5884025921d223a559c3a682f517fd03760a88d030a36065c06e938085fb137413d91e48263447c098903081bb0374a3f4147828e0a1c00f959d05fa487a174c0f505d10bf63f7857b1bbe3d0a17dc0171d625a4c70842f9a9e6384217bc02b08be3554b68421fa2d2007c60082ed29ae21bc445848d22ce45bc2c09652824309fc2de821f0cc21154b238ffa80031604285812100024f4a178d2071ae2111a177d38722a90bb611c914a856f0adc8a542eba2a2116c22e914685d3058c0fc42e788e211ec0e1412b804604ac047951b101623b2172c0a71e7508ce9608e830b4205ac20a92c903ea3f9c0bf819312024122026d2c11d06441402684b5233a0b94824850f04d608cc3f342e5a20a4b0474181551186064caf78fe704fe46740a09317152d005631e8014859f168496482cf254d0b86960821283af02047c14105aaca16047ab802b2b2e4e2c0d3810503ae35fc170917d208e0c5431e813308aa02f20ebc581085a0b949ba8889110e22949a181d71bbe349c82042e588aa362418a41d7a09e075c8c442e1a3724e2c7a942df822a22a4a0542dd8a16124421596e8845b142c142874d05ba44747fd822d2d810b760a2822e8467498c9c591c6843b01e47938f730b8208cc82b92a708aa091c9cf821d03f604c405d8efa85b73e8c48342d58b0248f2168c5891c7903369ba8d7101990656a0383bc80e300aca788070823306541b68118859f00bc016840a859b01e47b940e38026038a165c281050e394a164c4dd04f6502a163c05b0ae10b1622e82812d821d34ab291a080075b644118002857f117c34140c181ea030215ed2bb1ce10aee0da90f4856f115c8ab419d8f2e56e40ce4215842a108215ad66102c603d442e93c4854b0a9475a42b185ea29d440f8002854b) (ReplayFast.packedGroup 6 0x1d2c8ba408d8316023c17f858b020d00ee001914b00764aec00ac003002a399a01dc03b002a000cab28e6680770054001803b2582399a01dc6a3014200ec001916d000602348b340bb85ea11840638bfa811b000c003808d22860b1c87840a18006450c3518007002a39b473784a11cd211742dc874d0592381c1638e4b029e31640ff80cd019e39aa046c0030471005600380031679001e8ae8003800e005401594170142000c9608103034e02ec64380c50142001c015938700064b0405d8e8f00c6074400a82db1d02321c74181ff003202340d38103018259543518e8b048e5a8c03880cb0c8e58ac008827506c2389426f85b30a1e1414469810a8177021c00381a7002a00aca0b80a10206360c05d80c5adf60a5c134862101e600fc82992c48177028400394352382360c00a82db005607fc00c80e3034e4e1ca0b800302060304b2a86a30b42095cb5180712c564d64008919d231a0a0c58240a1802a0284053960500060284053849b002a0b6c01580c12caa1684062876704ae5894b5d80f3016f00aca0b81ff034e191c87493f0814302dc00180a1017503160ac80708177000c19680b7810e000ca108015014e126c0ac9435034e191cb02962b04ea030433685a100e24674a0d828304a2036a045c0312ae211441b393b280e3126c3b385a1020658c4aab81c32a52501c28a85132c8a1f5c385955880af4e74b178898809b03043b584152a4205ac2d08103286a4b240fc8c3d01f617948809433032a1f5a00ac0032582040c003802b286a4e1c0d3804d002a3554a0982f7097a241c15980c10d4603bca0192730b421d9c05b851508361e6496487d700ae0d740c6804b08a6115430e8e8500e2121c7088eb51caa084473b40719ca63aa48ce8e0f0b7a09241394015809a001c00192c1002a01c474281a72582040c05381750c5218ac369804b192649ca038c007002a013400192c11d0a051c30092c1014e1a5c1968e77258250d475d8487002e00ac9c3819d07de38440118eb91d66161c3c18899191a3244444888f10da220ca6b843f0f621ecc37384db0e8a395417a85b7118223cc38d8337061608545fc4015800e00ac9c3800301821a8c00a8003009a4b0474280032582001c0159387009a3a8c749848701161184b2380711d6a084472a408b9cfa39d473f80c51c9901c607b8e1a809b021c02691bc80af0c4cad2830b069a1ae4442404d810e007c249804d000e069ca1a8003020601c46aa941305ee12f448382b301825364a01817f0b4202dc20d919d25920a0c0f3971300ae1fac128886880e3013400381a70006040c038808b02ea18a431586d3009636ac939408b800e00ac0268071034e040c6d5808b0c4218d4b5d80fb01e600fc82992ee8117467414181030d2e36aca1a921900564e1c90f819d092602ec06e80fb01e6022a06ed435028e467414180032432007c249804b27c2091c13786232bde08540f380570fde1f9c41d842b20b2593c91083ef0f060b6433a8c2a81771a5ca1a80bb055200ac9c394350d2e06740a381a702061b4c582927302fe064c67d890119c102ee081804b04de08540fb8dab10b901c602680070056000c06080150006013406087670b42126c0039435233a0a0c128846101b611ec038404d800e00ac9c381030d461a9417b8087000616849608d0b0d1647445429435238246c4119804c816f00c400a40a1a582028203cc04b21d6588a037c465095d005624d87670b4205ac0ba81c32a42105411095090a260f0c2789163016e0062003c0032582054c1708003800e472c03c8003002a559495d802b270e016435181610291005603c92bb000e474400194350056018c03c801502064e1cab286a300de0afcac6810501f603ccabe8d8f20a5001e03c88b5000701e495d800302623d5a001c079000604443518079000600540988309055a00c4ab2803b01ba3e2c0bc8f2b1e9a05ec14082492d5251f4b5b81a92d823b94435800703f611b41d0838924e202ec0858efe81bb3e0c18482811e9615c4794403b80b2058401d4003802a000c0408f56800701e495d80150886000c03c80dd2aca5aac0a4c26926ce3fe4314937f2c41037603c801502625aaca6980dd1ed6559419040ddaaca129406e8f83090e502c437888b099616349ba828102920c447a581971efd052679a8571235104c6040801480070054098823500f24aec03c86a32d56052400a813100f25aac56491d101023d7479180032aca3d1a098c079257601e435196ab029201e4b5580150262480c0ae808102f70054243807902f23cbc7c58f2b0502092414782f5063d05760408ee4826301e495d80c100f2005435196ab02620526ab2803a82631954243813111ee02041884131aaca04c40a4808106423daa0a4c4570102502c437888b26ea3e4c7ca82c51e5904c611d80dd88ae020476d8eeb2dae3b6203cc07901ba3a1203cc01500f2021c758407980f2029c0ac943503aa005408180dd17aa04c417b82512d8602564838199005612f4a6c810305ee504c6aa943501ea598411b9173012a130c22940958c8e177c2fc86bb0d9202540b193f0826301e4a1a80a702b2005406e8bd503aa04c40a3869702920bec7658e1506563a620a4ce9f1d92386c22b93e2826301e4a1a80a702b2005406e8bd503aa3a4c23096472d85)) (q (ReplayFast.packedGroup 6 0x21f40fa869f09ca54840db81228217000c006803101764cac25c8243035e0592067c1fd2b7a4dfcaaf40bba5823ad400681030175003e8978ecf051a4e32006c003001a57a4067400d8006167496080cf04c20034208936f02d621f407d81f504c2040c0ff8657192604da006c003019e0034007802f2c0e06bc01686c127d207fc2ce810b0c96085c9f8402f8c320594b97400f8d3a000a006c17b0006033c13081030b3a4b04b2a8c9d001a003c01792ad0bf6032c9b7816b10fa03ec27281f482f7180434f86010006033c13081030b3a14440bd887d05ce11843c59377008d05ee00180cf04c21804b2a800d0bf6003c065c2610c32032c36485ad27e10596130861926fe3fe2067c1b90a42028205dc003006212e4121859d017610449b7816b01e607d40d084e68177062c960800309163a1422e96a910e615ec2b0828b2e0a3ae2050c00b0006040c05080bb02ca05ec0c98693000612fc067419380061a4c75f417b817612fc0018601019e18040018e871d2e57e4439857b01ca1a5473c8ec505165c820b2c00b0006395c0b28693225d059600184bf0c02033eab2805d00b211dc33340bba58202ec0c580cf0d26000a067c0031d160abc0728695232a0a349098ed08177000c30084290316033c072818b0b7618040018511097e16749bb81af258250d48ca80bb004a3a4ca8d96c110e621ac3a4882110ee1a546ff8e1d04323a840fd8449054e4e1427b92ab0ae6539c3c683788177000c30092c1232a062c2dd8511097e16749bb81af1d02382c22d80ba819f18049608003051603948ca40a18016040c0bd80a1019e559489581650326472c0cac0032aca0654b60938d235a1d2434e9254832b115c8fa41938516467a0b2d1d724a246ac9018054819f000c7438ebf1d2e395c18c869d0379028600185110b3a028407a81af02ca4dbc36093771bba432a050c18b032a4b04a1a80cf03263a0405080172719064e06792c103be064c7424195a5823ad20c9d2c1271a3ae2067c00304da1674960828b1cee10449b7816b05c60c741509273187a4de4067418ba58239520bdc00b286a122c0bd818b2d5606360c68e568317000c9608c93035d05ee3008429001650d4001848b031605ec2dd818d2aca06540c980c729f22fec17a919e832b3fac80c8ee51b823fda0c6ce871d8637d46e08e9682f7442489d81b3222a05ec7e8418b8c0210a40059435258216740c5888d031a064ca7c8bb683271804230418da5821804001828b232a4dbc0b5869f2a421dacb8e418b9c9e39746f48e511c0a05ee011951b27ea06920bcc4112272058c07a81a129d600340d840e5854e193425f9145097e104432682a724164f7c1718013001e16c4101836b12221a24939819b01ca159c0fb4177800a086a050cf6d00f63a7a037c029095217ac03780a082eb00146f9415d8d363e1a0a9c69b0b45053e95d8df282931a7475d4147810a01820a2ceb10b023aca0a0c2d5248904c670884dd1d6104be0b587732ce24dbc8808892824f164c265411988aa4fe2088c28b0a75042e0b29701279a47ba083c74901d9041631e84870856143469388d51146565432e40f78956129c051405784c6121c34e887d1d760a4402b40ef8e8e044c234865c81c713b461640e1a41607ec94a40dd890e5aac958830e81b70544a4440cf82d65852065d3672c363fe2062ceb3119638a2015c0850055030603f90dc816f153c30b824323e102d609f8133204902860d2845b10f1025e3a6828b101d02561b7864703a61ac413c847b031a003c9a840718912594a02dc8d502b5013628d8119012e582a022c74d028a0a2c05e403b8e8e08aa015cf1902b23c6a00cc08f0046143409380d923ca4c940e292ae802b1d3424785c128e60054439846d2d05005624794dd28e5001e0ff8059003202d40bb40038006452c01d92bb0076056400a94350006040c003802b008a0b6c17b804d012a016a022c02b000e121c01d8015286a018c0019159056e01140a3869722e20c9c265888910da3f5c011950318021dcc0b58e1e808b00ac003803b02b20054a1a800308c2591c022805b843e399a022c0c10076056400a8071009900ae0018e67002a00ec0ac802b02060bdc0608045286a094425e94d905b6000c8a18007043e016c24d87670b420282022c10305ee504c16d9661012a08dc2d0943d259100ae00380030056399c001803b0d2e45c400a8147286a45648a1848700c60adc19384cb11121fa47eb960514ea43c2015c0031cce00ec0ac8007002a50d400184612c8e3f5c17580c1228600ac10f849b0ece1684b1280a1008a59540798257016d02860a09435018a121c05090f0818b45e411390f481430504b128289044e036c81f847b23d2240202dcfdb1f923e84097822680770054685803a802b005401dc0032295005600a92bb002a559400a92c10076000c081914300b600c491985f108be513c022905721e21a94063825d0c4618ac0798c0109da11443888bef08161af4365916d0efa17045fe8c43072a308a02dc003000e0054960803b056e0284b55805b029243c202dc0c522ee45d402d938c818b450c163916c8143000c00382b722860054960803b0c0219cc34891710ef602840628c0109da30c436286210c6218d46218c45188e2dcc1a480e0818b5aac00a40a18e92) (q (ReplayFast.packedGroup 6 0x452a006c0032151001e006800f0076006402c80070086035c017c02f01aa1582003c075019e02a4b538d6b000e1582054c09908aa016408f8005015203c42c7848b2816083c43784671116132a054c09908c200c499580e708aa016408f8d3101a23ef4011940b10e21ff4054808f01924092068c37b02c901d60689233008601d400540d7ad4e35ac071402f86f600ba021c05d08e20164130956525625aac1e280d72656010c0f5937881af0984b6940d1819e034204cc05904c209941e2804b24fa5a9c06b4041800a46bc09d807f0e9a03247794019801e0064561803b000a0034020800b00ea068c083809900fe246204cd2c301320286b53856081334b0c94d807f10e24a7400280a10132032602f8560814340cc77140999586001418c8ef88083003c00c803b2aca01042b0809915864ac48cc874d12a21a4c099810523ed0266561809908ae444a04cd6ab01320284453886f28163f3a050c2c32aca06ac02c869d023e032489a40418372006456180a0803310a401d87dd001e0014006804101a202cc02c810901d603bc00c809d00fe00f200cd1a32016017c26e801920cd03be2c7800508ba01fc2b0805f2d4e3bf48d78ee281d70164075816d0ac103ae2768d3128e6288c439886b10de15ec44590d30856122c22e80ef2b16436434a90d681671f740758d6b02124664264845d0166419a084d07d020f01fc0b340eb800a016408f80eb0516005469884dd01e301fc77140eb8fba44bc22e82c91f9d039609f8fb281a301d486740c38fba13b4026828b178634c403ac07f039501360d9807f20fd010601d800f001a559402685612d5613b4ab284290fba016402e815108e211d4061803104864ed4021830b0082167c0f6877b17ea01d2061c7dd0caa11846169199013313747e7404d801e55940dc803b001a02848cf8031276a5594026830b0972090c21487dd00b201740a88475008601042cf81ed0ef62fd45ce8bb1072a2f62020c25b097200c412181030132010493981e504a9026625c80310486040ca7581f70aea101c27e8910808711d49da8103008603cc0f581e903ba0b8c5b585751a520262026c4b90062090c081804c8077003c01d80d1246602f4061800a81c70f1431480f081a3033c063400780b20dec1e284610062033c1308006819f0174238805904c2040cab296ab078a1184018824326564ed40f581e903ba033c9ca82e307d22daa05ed5652d5600ba022c03908c100ee007803b01a2031cab2917f0e9a038c883828b01ca115402280bd1fd204cc9f4904a81cb2b0c8d9842d1b1209b40818693062a43ac8e981a102b643ec46a8d272095038e2c6869d23a9034601d8ac3000a00347ac807f0141025eb55809680d31d349a1910704e20a2c32f403b801e00ec03480c7a152030e03f80b8812f1154016c0c7005901a6214810300d200c425c8243009a4ed4ab2830b005b45fc88382711fd20a2c0164069aaca10a400284612d56031c034809729f2473a04bc0c30916132c444934301a23fb47ee80971f9503468bf8045220d030e25284ab1ea501a6264917f220e09c47f482f517f500ee214800f020600140068d8d1eb2172c03f90ab0142559401893b50076013607a816129d6042201dd10923020a2c7f5830b005b0bd45ce400f82ee003c081802d006212e4121803b04da117cab885f32512081201dc00f005a12e40188243007649dc995803f84c210443c49289007d00ee7428e9b001a003c01684b90062090c08584ed026201a421580050916396421480d1144621cc435887110de15ec94e888b2b163ae434a81bd0996119c255803b0a6100b6034800f1d0a003401680e504da038c0988017000a049c21581030916030c34e81bd09962224443886d2a0610ec70d8c6f0b66349c0268e0081c7058c08584a324fd034694d95031c09030e34e81bd1d2a0c6472a402d802e10440dc837b0586040c23080c3026213b461080d104c2078c93b927d024a2da40168223060a176c07193a70d860aaa071c341041216ac34f8c2f04621e6c12592dd07f5034672c842901a1030e07a816302164f8406140d18262038a034c00d1d61003e0bb800d1d0a003c09185f11d36041c25f86730372128416185532bd20a9c34a81171cb210a40de877b23be2fb462880eb0ac615946328c4d164a0f5c0688069053606040c741079cf257a434a8e57020e3b12093c4a50645048e091800f1d0a0034af486950ef6477c349801708c239642148c3a8247003c0dc95e90141003e742800d001e00e41618eb10246115474d81ab2e4a3ae472a874d1c2218f42e08316801f3a140068017024e003c0918137adca00ba091ceb90ac2015472a400f802e1184091800e824f005c002848b0c0216e48ca8461024606342148a9118764e942fb8c370376015475c412384c218640e68ff926fe012a072c1030d260392085c10302f100860b2932a8027122c093400d91b600340098021014e0832010ce370042022416040bb82e20802009c8db002500e60189233265607340b2401382ee003605d800d00064b6401884b90486040c905801304064ed49398039066902ee001800d006212e412181030b3a02ec22f826d2ae217cc102840703424e5c1f482e28177000c00680310972090c0d781030b3a02ec1309277282e4cac085841102d6) (ReplayFast.packedGroup 6 0xdc0058589007a008c01680451e92534c01c40458b12001422b80390d263d4201cd2c3007100b634981ce8047001431e802d1e923c940118f66805b001422b802d05e2158201ec8db001d00de56180051eca2b0c00294d32aca4b0401b80390d26037201cc693037d00de002802d0b020c640b3402d9e5601547a6402385160402009c005158608a47ad81b51ed257e422b886f1116008c00580130d3a3e62011c0051eb6008c3498f96802f00340078017158602f41204017800e003c0068ac3002e00b4120803715861a4c8fe4037aaca4b041618457006e06ac3499199247d00de3499132805b005c561802d048218f4215804f15860b0c24592c12aca00dc01c9459231e444c46a81108073559496086731586464488a828b032900de31e842b009e115c2a8912b00aa06aa016c01715860904011cac32aca468481a80552259005e00b869323a5005e56191cd04822b0c9609565236618f4027848b220e472c2b084ad00b5003e7428d0b040e3a146858df300fe38f4003800d1d0a342c759800f028a008c6f99233002e10ac0278eb10a16099caf48eb88047001c00681451d0a342c1928eb1005a39546498103006e1154011402d9d0a003472a826d0586001c685832503560bf470881210071003e0038eb31d0a00340079233002e00b43498eb90c7a015a016c00d026e003e00680071d0a342c192800f1cee324c081802d08be008a016c02d0073005c01b8e54801f00340038e851caa0a2c0078eb90be23a5418c802d8b0e0522007c5c11926040c215848b0c7a4e349c4801711aa003c0624023882236ba007c45f241a03cc136815500f2022cb0b85f304090036003800d1a1600b401180c9000e0034016800f0047342c01c8023009a018402c8097007a017424e804500fe01a204bc04500ba127403080690b12025c02f807f03120614780409780ba127403a8119235501a605680b480c3011402e849d02060dec03a845500c202c404b406185be0182026c0230072342c3ee804d11b602a405980b500d25a9c03f8f4e80d301a405ad0a12d4e3f0a059c0ad0b1202cc2858138816701fc0c440ada1ba428478b8581047a017c81240a98072008c46d80a900fe02cc0c440a98166437204bcfc300d301fc774406181820622026c0230072342c022d0e300fe3e4a011c0390206342c022805d093a013401180612d4e02c2030c05d093a02a47df807f1dc9008e253845d0916008ca8d824d2691013602e849d009a4684b5380a900d1013602e849d02060dec02680b100c101362dc845d059201a2022c0391a160114026809711b60284253845d0176160401b8fb300fe3b6204bc45d0916008ca8d886f11165a1c9ba88db219d013602284a70852117401c80ad11b6030c6b5824d006e013405a80968187129c22e80bb0b02025c01b80e48177129c22e8fd11f7e162401b40ad88ba027416f88db0185011622e80390586342c2458045234205cc02f96a700d20164030940b09ba047c011886b10e249c43fe929d017602b422e824f08ce00da056c58f015a4092022c45d00720b0c685804500c205bc034874d01da02ee15d807f210101a67c4807f21b50186773807f1f81011646d80608073559401c804500d2559496087dd017646ac2858581018e5aac7f140c7a542036205dd6ab2582402c89780250fba122c05d923b04f6110205dc4dd24750116ab2804500d34ac40ff80ca808b5aac01c956525820b0c0348045035501a622e84a72012160401b8fce808b16e422e84a709160b7c895828b00aa00dc17a80e1035900e692195650072011403a40618b72117424582c9226e0a2c02a82f501c2493a01cc5b908ba55948d092c12d5600e47e99199202500e61649238805b00346858103040e00346858007064a122c74d8039028a132c4448eb5001a21b474d802d04c2122c2dc843b02625a6c0e64039801a3a6c01c8d0b000e0c94245806105a2132c444886d047e00b4130800d1a16546c011827701760732030cdf700fe390201cc02d04c22c240068e9b1a16001c192848b1d6a16e401c814502625a4201cc039001a3a6c01682611a16001c192848b0b72018408d806909962224436843f00463842034c16b04c2046c20881e30afe161c9b781f519263aec07d84e52a4229bcb8a40618b7209846858007064a122c03084cb111221b421f843b00461364b948e1080c309842c38df3192639dc75d82cf1c2204ac714815502ca377201bc48b2d5d00b60068d0b000e0c942458e9b005a0514034402d807200346858207001a342c00383251d3600b403080c6805b3a6c245802d00d215fc2c385611d7605ac2088036818f122c16896af1c6100b674d848b005a01a6265888910da4a6c72a402d9d3600b201cc0071d6500dea90876b01a64dba016c5871caa3aec02a86951d71003601682c3001900b6003802d1d0a236c018848b0072000c12c914f21120bb407b914d099601fc44788871e6e239443f890702fe0a6427b803705dd00e606388db2aca00e403440978e9a0332034d565085247348e5856100d2222404b9374805b3a148a580b90482452c23095652d5600b403ac3c500b100b6214802c801f029c03a400d81120032003c007001e029c03a80c9811205a403ac00301d100ee001908c801f001c007401980be40e2007c00d0112)))) (q (q (ReplayFast.packedGroup 6 0x6c22a8461281600c4438932b0ffa0122008c4930b7a0a24158400b801600da007c0932c5607fc965837500220c0409a4005803e001400780a70079003e00792bb000d003e00780030106003200bc0390a1a4fa40224013807a002e00581590081002e00580171a9e002e00980650015004e03d800b8016004cb5580068027001c007800d0ca6002c0b796a700320134af48695004a00d42d3877b051601b2005c159007a002c009800b00eb01e4020400b801601f2035c04f0a1a060c086400b801601d400380410072009400c85c100d501d6003807f0d26118403a9565013101fe01e804100fe01e4009407f80fe00f42f88041004a00e40038f3100fa236c00c806ba3ca0bf443588710ac249c43fe929d2aca017c006806b008901feaf4807d8006003c03dc07d001901e60338d4e802b000400a40738e76076c9e7407183fe2414180809100ad0126073804880af339c02b401585160052037c203287501ae26e829280d3214400140658586000a030c41102f2054c174405b823a04f40f84055809e023c02a93ea80af191ca0c943b27910156032820a809302ac482400180020122028c0011c590136000919c808b000482c4043800236aa020c001243900fe0009218807b00048de403b80023ffa01cc0011ff500de000921e806b0004910403380024122016c0011f5100ae000921a804f00048f3402580024472011c001224100860008fcc803f00047b8401d801600660009216801f00048ae400d8002430a005c8db000f3a8c000c001010a00040038005000600d2003c00100a6081c00c800c8003000495d800b0112001c0028e668017001c0028003001a0afc0054007800e053c000400d801a003c00e8005010a000c0008159010e425a00ec007001a000400786530056000c003800d000205640e4400f801e003400e8089000a000c00081592576391a00ec00f000a003400081590579003e00680070002056495d8dfc801b0034043800d011200341618003007100360068037010a399c00092bb000a051c006c03b000e0014007800d1e2600040038005061200741308b090d363df477195531f0d007600092bb000e00141848bdd090e12a40b38f7d2d5221bc445811302b9003600380051e26000495d8007000a0c24243869b1be63e1c00f800d2c6205ac3b98f7f01be387a006c01d04c22c24006846100620082006c00d0001007600092bb000e00141848bdd090e008c0b38cbf2d5221d443787f11116594c2bf812f1e9629d400e81c71dc5008e00092bb000e05d2007c005000e3d5a006d3a72871001e03d80012576008c03f807b00c6000495d8207001a000495d800f000e38f400092bb2c0a3a6c13085210d362c240de82f900e1003e03180012576081c00092bb001e0094758802d1c7a000400692bb0062009c919815926563a6c2439607282e03cc75d8eb30b0e2264443887f05fe4b2c15181650542025495240278d360002012c00d001e00c400092bb010238dc6438e632c0e49dc995803f02ca0032007c00d00024aec031865314260564005820704c2581458481d908c259549d3812524fa012c01388df044650ac09681e30d360a4433786690cda003cb189529098a3aec1f080bf1d66011c28b858700d631ca007ce97037a01ba006c07f00f6003401c800100061a6400080032576001c243869b0066009475982a51d750036006800f007338f401bd2bb000100360068001006e4aec71e40378956000400192bb005a001c74d81d5006212e41218653142600cc01b80f5161253ac0f08911080e07dc2bf84cb111221b47784037804a000400192bb03aa12ac098843d10de222c265869b037900ce00092bb1ca900b69f78000801b003400540238002056475c40198d320002006c00d001f000434c8002801b000495d8159000e121c72a8e951d6a370475c400780024aec7424001800e003468581d70002001c03f86488003001c000807b0c9100060038001005a559486a40018046003c003802d21aa01d422a8007234a5aac958805d093a016408f800d090e001c01980370282006401c819f1f62000480d4039814a09142858186806f010c067402d800e3ada007c00f0047001c0019094801f00342438007003243543248eb7226212ac012800f005a132c0118889201a21b40b0814d087a492c26c826d24fd00b6006800708ba47ec561924a8047121cb67400f8a42003424380070afe050419484c9249a107406d906902fa003c8064019800e4354b6f8eb6801f03d481b400da3a2001e0038085000e003c00b8d0b001a3c4a00bc0670005003e0078087000d004e001809a801f001c042800d001e42240028f0c801f003405c8002801b01ec003c00d000e003c02e84771c7209a49b385cf0bae3fe402c83ab269e52ecb1040078026000c0068017000e022400582bf1e25001e01e8017000e004c001800f001a096405182e500463cdc8a6831b057e451c216850b0c7a00b401b826700a2006201bc2bf056d00b68a180730201008e001800b057e3c2200bc01300fe020401d4013801e003400980d5020602c40174013802e001c002800f001a2b0c00980b9006e002c2c4802302e65a9c02c811f005a3c947b38edf0b820a7a016d6a702e6162422b8319000a06cc0208ed88047001c006800f002e004c56180050172) (ReplayFast.packedGroup 4 0x191c03780ff0926040c07a905708aa5aa443a87f104d6013408584111a5601840b18ac500e603e404f80fd00b500460158001007200a403b855f001a01a4012400f8016040c00080630022004c01480390086011400d86550056105c2af800f0049006e00080390016018c00cc6011a321154b928d4e8027009c008c00b000200c401c8043008a353c08193fd276e4a9a005c05300c6081a000cd4f000200f2001c013006d0006001800b00ce007c123826d04c201040158025002201340009631025e057c34d803f0afe0114094808d0069000600f826d0056091c1308025002201342de804300ce0104081842b0036027400c800102864794330886b10e221d456292710ffa0154488804503221ac200fc0670856006c04e80410086007c0128047003200040a1869b006a012422a8d99044a597ca058227007e21ac4388875009a5b1493887fd00aa0112023c01f004a010c0338041008e0126025927d01f603cc02b4047892611546cc96a90c0221ac43a846124e21fc453a804d27de057c01f942d0089007e02180670082027434c801f008e11840ff8031282e4cac24d81032b7a088ca1585d90ba2052c3b9816b016d011e081826524ee011c93e92ad28560b8c3b98f06803f00640a1801f0096049493e80ae803f006404e80010d32)) (q (ReplayFast.packedGroup 3 0x2401c4011802a017c026800d0012006401c874d000618f4329807d0a4200f400887dd062d004602c82610021005602f804d001a04fc004801900fa1484017803d002a0092009c2fd0026008a00cd2bb0081004e285848f085618f4009400980fa0284004813f00190026004800c801710aca3a800a801301640ab92bb008201140c18003096e125431e874d001223541bd8103016218f4012800b0079004ea3281148023017c9e893671ff2043c37e937f25ea29cc0e0400f805a4794019400b85161fe2000c003007a003c005800100c600e400c800b00ea004401380310056010c00080390016018c03880251a9e) (q (ReplayFast.packedGroup 2 0x9417e80170015003e01e800d000618f400484b7009e004cb55874d092a00ec010850b0015003600184b7001218f4ab296ab256201343a6805d08ee014424a8e3903fe0d849f886b90b2e16cc32e88d511b24dac437800e801300340088009000612dc95d8041092a18f400a806b00890056215803c8013) (ReplayFast.packedGroup 1 0x1400180010039000e00080072576010400480032aca0132001c03d001a000c31e8495001212dc027874d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35062 : (runProg 6 (evenMask 217) (s35062,get4 s35062 0) p35062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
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
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h86 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R Z7268 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z4528,Z7782,(R u65 Z866 65)⟩,⟨Z1634,Z5641,Z1634,Z1634⟩,⟨Z2647,Z6901,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z363 8),Z3666,Z7406,(R u8 Z363 8)⟩,⟨Z1108,Z5082,Z1108,Z1108⟩,⟨(R u101 Z1899 101),Z6058,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2839 120),(R Z6992 u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z621,Z3868,Z7519,Z621⟩,⟨Z1347,Z5206,Z1347,Z1347⟩,⟨(R Z2219 u108 108),Z6276,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2998,Z7064,Z2998,Z2998⟩⟩,⟨⟨Z725,Z4271,(R Z7691 u98 98),Z725⟩,⟨Z1503,Z5409,Z1503,Z1503⟩,⟨Z2437,(R (R Z6538 u98 98) u104 104),Z2437,Z2437⟩,⟨Z3211,(R (R Z7154 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7296,(R u1 Z43 1)⟩,⟨Z924,Z4596,(R (R (R Z7802 u44 44) u104 104) u108 108),Z924⟩,⟨Z1654,Z5708,Z1654,Z1654⟩,⟨(R u120 Z2679 120),Z6920,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z472,Z3724,Z7440,Z472⟩,⟨(R u85 Z1175 85),(R Z5100 u86 86),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6094,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u120 Z2907 120),Z7008,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z672,Z4072,(R Z7541 u104 104),Z672⟩,⟨(R u91 Z1381 91),Z5283,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6332,Z2329,Z2329⟩,⟨Z3100,Z7084,Z3100,Z3100⟩⟩,⟨⟨Z760,(R Z4320 u86 86),(R (R Z7713 u44 44) u108 108),Z760⟩,⟨Z1519,(R Z5443 u86 86),Z1519,Z1519⟩,⟨Z2477,Z6588,Z2477,Z2477⟩,⟨Z3268,Z7176,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3566,(R Z7343 u98 98),(R u68 Z187 68)⟩,⟨(R u91 Z980 91),Z4672,(R (R Z7822 u44 44) u108 108),(R u91 Z980 91)⟩,⟨Z1737,Z5800,Z1737,Z1737⟩,⟨(R u101 Z2729 101),Z6941,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z506 u66 66),Z3776,Z7460,(R Z506 u66 66)⟩,⟨Z1199,Z5137,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z6146,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),Z7024,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z688,Z4148,(R Z7633 u98 98),Z688⟩,⟨(R u27 Z1399 27),Z5337,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,(R (R Z6376 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3158,Z7114,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z782 8),Z4384,(R (R Z7743 u98 98) u104 104),(R u8 Z782 8)⟩,⟨(R Z1551 u86 86),(R Z5474 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2560,(R Z6628 u104 104),Z2560,Z2560⟩,⟨(R u120 Z3298 120),Z7197,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3614,(R Z7376 u104 104),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u68 Z1027 68),Z5061,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5860,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2776 u56 56),Z6971,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3818,Z7477,(R u91 Z557 91)⟩,⟨(R u120 Z1245 120),Z5171,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2139 u44 44),(R Z6204 u104 104),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7045 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,Z4212,(R Z7663 u104 104),Z708⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨Z2406,Z6470,Z2406,Z2406⟩,⟨Z3195,(R Z7136 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z807,Z4460,(R Z7762 u98 98),Z807⟩,⟨(R u91 Z1590 91),Z5529,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2591 u98 98),Z6712,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3337,Z7242,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R (R Z7272 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z883,Z4548,Z7786,Z883⟩,⟨Z1641,Z5675,Z1641,Z1641⟩,⟨Z2655,Z6906,Z2655,Z2655⟩⟩,⟨⟨(R u8 Z373 8),Z3690,(R Z7424 u98 98),(R u8 Z373 8)⟩,⟨Z1112,Z5087,Z1112,Z1112⟩,⟨(R u37 Z1907 37),(R Z6070 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2858,(R Z6996 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z642,Z3876,(R Z7525 u98 98),Z642⟩,⟨Z1353,(R Z5216 u86 86),Z1353,Z1353⟩,⟨Z2276,Z6304,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7070,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z737,Z4284,(R Z7695 u98 98),Z737⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨Z2444,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2444,Z2444⟩,⟨Z3245,Z7158,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,Z7303,(R u1 Z101 1)⟩,⟨(R (R Z934 u66 66) u86 86),Z4612,(R Z7807 u104 104),(R (R Z934 u66 66) u86 86)⟩,⟨Z1658,Z5741,Z1658,Z1658⟩,⟨(R u120 Z2685 120),(R (R Z6925 u44 44) u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z481,Z3746,(R (R (R Z7446 u44 44) u98 98) u108 108),Z481⟩,⟨Z1180,Z5108,Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6110,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7012 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z676,Z4088,(R Z7545 u104 104),Z676⟩,⟨(R u91 Z1385 91),(R Z5314 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z6342,Z2341,Z2341⟩,⟨Z3105,(R (R Z7088 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z768,(R Z4336 u86 86),(R (R Z7717 u44 44) u108 108),Z768⟩,⟨Z1530,(R Z5448 u86 86),Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R Z7180 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3572,(R (R Z7354 u98 98) u104 104),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1002,Z4692,(R (R Z7826 u44 44) u108 108),Z1002⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨(R u101 Z2738 101),Z6945,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z511 u66 66),Z3784,(R Z7465 u104 104),(R Z511 u66 66)⟩,⟨(R u8 Z1204 8),Z5148,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2029 8),Z6166,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2939 121),Z7029,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z692,Z4164,(R (R Z7644 u98 98) u104 104),Z692⟩,⟨(R u27 Z1403 27),Z5341,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,Z6394,Z2377,Z2377⟩,⟨Z3173,Z7119,Z3173,Z3173⟩⟩,⟨⟨(R u8 Z786 8),Z4400,(R (R Z7747 u98 98) u104 104),(R u8 Z786 8)⟩,⟨(R u27 Z1558 27),(R Z5481 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2565,(R (R Z6640 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3303,Z7203,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3620,(R (R Z7380 u44 44) u108 108),(R u8 Z308 8)⟩,⟨(R u68 Z1031 68),Z5067,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1880 37),Z6030,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2780 120),Z6976,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z586 u4 4),Z3833,Z7488,(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5177,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z7049,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4232,(R (R Z7668 u44 44) u108 108),Z712⟩,⟨(R Z1473 u21 21),Z5373,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2415,Z6482,Z2415,Z2415⟩,⟨Z3199,Z7140,Z3199,Z3199⟩⟩,⟨⟨Z815,Z4476,(R Z7770 u104 104),Z815⟩,⟨(R u91 Z1597 91),Z5570,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2598,Z6887,Z2598,Z2598⟩,⟨Z3373,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R (R Z7277 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z898,Z4564,Z7793,Z898⟩,⟨Z1646,Z5686,Z1646,Z1646⟩,⟨Z2662,(R (R Z6910 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z7429,(R u65 Z434 65)⟩,⟨Z1148,(R Z5091 u86 86),Z1148,Z1148⟩,⟨(R u37 Z1911 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2890 120),(R Z7000 u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z656,Z3881,(R Z7531 u104 104),Z656⟩,⟨Z1357,Z5250,Z1357,Z1357⟩,⟨(R u101 Z2304 101),(R Z6312 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7074 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,Z4301,Z7699,Z751⟩,⟨Z1511,(R Z5425 u86 86),Z1511,Z1511⟩,⟨Z2451,(R Z6556 u98 98),Z2451,Z2451⟩,⟨Z3258,Z7162,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,(R Z7312 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z945 27),Z4628,(R Z7812 u104 104),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5759,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2690 120),Z6932,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z486,Z3752,(R Z7450 u98 98),Z486⟩,⟨Z1184,Z5115,Z1184,Z1184⟩,⟨(R u37 Z1971 37),Z6122,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2926 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z680,Z4116,(R (R Z7549 u44 44) u108 108),Z680⟩,⟨(R u91 Z1391 91),(R Z5320 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,Z6356,Z2350,Z2350⟩,⟨(R u121 Z3132 121),Z7092,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z773,(R Z4352 u86 86),(R (R Z7733 u98 98) u104 104),Z773⟩,⟨Z1538,(R Z5458 u86 86),Z1538,Z1538⟩,⟨(R u121 Z2529 121),(R Z6612 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),Z7185,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3578,(R Z7361 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1014 u4 4),Z4724,Z7838,(R Z1014 u4 4)⟩,⟨Z1815,Z5841,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6950,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R (R Z7469 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1212,Z5154,Z1212,Z1212⟩,⟨(R u121 Z2100 121),Z6176,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),Z7033,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,Z4181,(R Z7648 u98 98),Z699⟩,⟨(R u91 Z1423 91),Z5350,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R Z6454 u98 98),Z2381,Z2381⟩,⟨Z3181,Z7126,Z3181,Z3181⟩⟩,⟨⟨(R u8 Z791 8),Z4424,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u8 Z791 8)⟩,⟨(R u27 Z1565 27),(R Z5492 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R (R Z6652 u44 44) u108 108),Z2574,Z2574⟩,⟨(R u120 Z3307 120),Z7209,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3637,Z7394,(R (R Z349 u69 69) u72 72)⟩,⟨Z1037,(R Z5073 u86 86),Z1037,Z1037⟩,⟨(R u101 Z1889 101),Z6038,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2804 u86 86),Z6980,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u68 Z593 68),Z3858,(R (R Z7505 u44 44) u108 108),(R u68 Z593 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5184,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6248,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),Z7053,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,Z4252,(R (R Z7672 u44 44) u108 108),Z716⟩,⟨(R u85 Z1482 85),Z5383,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,Z6500,Z2427,Z2427⟩,⟨Z3203,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z824 u72 72),Z4492,(R Z7774 u104 104),(R Z824 u72 72)⟩,⟨Z1622,Z5589,Z1622,Z1622⟩,⟨Z2626,(R Z6893 u104 104),Z2626,Z2626⟩,⟨Z3380,(R Z7256 u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3463,Z7281,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z908,Z4580,(R (R (R Z7798 u44 44) u104 104) u108 108),Z908⟩,⟨Z1650,Z5695,Z1650,Z1650⟩,⟨(R Z2673 u56 56),Z6914,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R Z7434 u98 98),(R u65 Z447 65)⟩,⟨(R Z1170 u21 21),(R Z5095 u86 86),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1915 37),Z6084,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2898 120),Z7004,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3891,Z7536,(R Z668 u69 69)⟩,⟨(R u27 Z1377 27),Z5257,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),(R Z6320 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),Z7079,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z755,Z4307,Z7703,Z755⟩,⟨Z1515,(R Z5431 u86 86),Z1515,Z1515⟩,⟨(R Z2461 u44 44),(R (R Z6574 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3263,Z7166,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R Z7333 u98 98),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),Z4652,(R (R Z7818 u44 44) u108 108),(R u91 Z971 91)⟩,⟨Z1726,Z5776,Z1726,Z1726⟩,⟨Z2697,Z6937,Z2697,Z2697⟩⟩,⟨⟨Z497,Z3762,Z7455,Z497⟩,⟨(R u85 Z1189 85),Z5131,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),(R Z6138 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z684,(R Z4132 u86 86),Z7554,Z684⟩,⟨(R u27 Z1395 27),Z5328,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2355,Z6368,Z2355,Z2355⟩,⟨(R u121 Z3144 121),(R Z7110 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R Z4368 u86 86),(R Z7739 u98 98),Z777⟩,⟨(R Z1547 u86 86),(R Z5468 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2553,(R Z6620 u104 104),Z2553,Z2553⟩,⟨Z3293,Z7193,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3593,(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨Z1019,(R Z4960 u86 86),Z1019,Z1019⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨Z2762,Z6955,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R (R Z7473 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R Z1223 u56 56),Z5162,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2117,Z6190,Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z7039,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,Z4192,Z7655,Z703⟩,⟨(R u91 Z1427 91),Z5356,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z6462 u104 104),Z2389,Z2389⟩,⟨Z3188,(R Z7131 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z796,Z4440,(R Z7756 u98 98),Z796⟩,⟨(R u91 Z1580 91),(R Z5497 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z6670,Z2585,Z2585⟩,⟨Z3317,Z7232,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3645,Z7402,(R u8 Z356 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5077,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1894 101),Z6046,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2829 u56 56),Z6986,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u68 Z605 68),Z3862,(R Z7512 u98 98),(R u68 Z605 68)⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨(R Z2193 u44 44),(R Z6262 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),Z7059,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z721,Z4260,Z7678,Z721⟩,⟨Z1496,Z5403,Z1496,Z1496⟩,⟨Z2432,Z6512,Z2432,Z2432⟩,⟨Z3207,(R Z7150 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z829 u72 72),Z4512,(R (R Z7778 u44 44) u108 108),(R Z829 u72 72)⟩,⟨Z1629,Z5607,Z1629,Z1629⟩,⟨Z2642,Z6897,Z2642,Z2642⟩,⟨Z3412,Z7260,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R Z7269 u104 104),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4532,Z7783,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1635,Z5661,Z1635,Z1635⟩,⟨Z2649,Z6902,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z367 8),Z3668,Z7407,(R u8 Z367 8)⟩,⟨Z1109,Z5083,Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z6060,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2840 120),(R (R Z6993 u98 98) u104 104),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z628,Z3873,Z7520,Z628⟩,⟨Z1350,(R Z5212 u86 86),Z1350,Z1350⟩,⟨(R Z2220 u108 108),Z6294,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7066,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,Z4272,(R Z7692 u98 98),Z726⟩,⟨Z1504,Z5410,Z1504,Z1504⟩,⟨Z2438,(R (R Z6540 u98 98) u104 104),Z2438,Z2438⟩,⟨Z3219,(R (R Z7155 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z7299 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z930 u66 66) u86 86),Z4597,(R Z7803 u104 104),(R (R Z930 u66 66) u86 86)⟩,⟨Z1655,Z5719,Z1655,Z1655⟩,⟨(R u120 Z2680 120),Z6921,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z475,Z3742,Z7442,Z475⟩,⟨(R u85 Z1176 85),(R Z5101 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,Z6098,Z1958,Z1958⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z673,Z4076,(R Z7542 u104 104),Z673⟩,⟨(R u91 Z1382 91),Z5296,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2332,Z6336,Z2332,Z2332⟩,⟨(R Z3101 u108 108),(R Z7085 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z761,(R Z4324 u86 86),(R (R Z7714 u44 44) u108 108),Z761⟩,⟨Z1520,(R Z5444 u86 86),Z1520,Z1520⟩,⟨(R (R Z2482 u104 104) u108 108),Z6590,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3270,Z7177,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3568,Z7347,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u91 Z982 91),Z4676,(R (R Z7823 u44 44) u108 108),(R u91 Z982 91)⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z6942,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z507 u66 66),Z3778,(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z507 u66 66)⟩,⟨Z1201,Z5138,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6152,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),Z7025,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z4152,(R (R Z7636 u44 44) u108 108),Z689⟩,⟨(R u27 Z1400 27),Z5338,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z6378,Z2371,Z2371⟩,⟨Z3160,Z7115,Z3160,Z3160⟩⟩,⟨⟨Z783,Z4388,(R (R Z7744 u98 98) u104 104),Z783⟩,⟨(R Z1552 u86 86),(R Z5475 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2562,(R (R Z6629 u44 44) u108 108),Z2562,Z2562⟩,⟨(R u120 Z3299 120),Z7198,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z300,Z3615,(R (R Z7377 u44 44) u108 108),Z300⟩,⟨Z1028,Z5064,Z1028,Z1028⟩,⟨(R u37 Z1873 37),Z5861,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2777 u56 56),(R Z6972 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3823,Z7479,(R u91 Z558 91)⟩,⟨(R (R Z1248 u72 72) u86 86),Z5172,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2140 u44 44),(R (R Z6208 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7046 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z709,Z4216,(R Z7664 u104 104),Z709⟩,⟨(R Z1469 u21 21),Z5370,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2409,Z6472,Z2409,Z2409⟩,⟨Z3196,(R Z7137 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z809,Z4464,(R Z7765 u98 98),Z809⟩,⟨(R u91 Z1591 91),Z5552,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u98 98),Z6884,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R (R Z7274 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z888,Z4552,Z7788,Z888⟩,⟨Z1642,Z5677,Z1642,Z1642⟩,⟨Z2656,(R Z6907 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3691,(R Z7426 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1113,(R Z5088 u86 86),Z1113,Z1113⟩,⟨(R u37 Z1908 37),(R Z6072 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2886 120),(R Z6997 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z643,Z3878,(R Z7526 u98 98),Z643⟩,⟨Z1354,(R Z5220 u86 86),Z1354,Z1354⟩,⟨(R u37 Z2278 37),Z6306,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7071,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,Z4288,(R Z7696 u98 98),Z739⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2445,(R Z6546 u98 98),Z2445,Z2445⟩,⟨Z3247,Z7159,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3512,Z7305,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z935 u66 66) u86 86),Z4616,(R Z7808 u104 104),(R (R Z935 u66 66) u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5746,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2686 120),Z6926,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z483,Z3747,(R Z7447 u98 98),Z483⟩,⟨Z1181,Z5109,Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z6112,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2916 57),(R Z7013 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z677,Z4096,(R (R Z7546 u44 44) u108 108),Z677⟩,⟨(R u91 Z1387 91),(R Z5315 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6344,Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z7089,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R Z4340 u86 86),Z7719,Z770⟩,⟨Z1532,(R Z5451 u86 86),Z1532,Z1532⟩,⟨(R u121 Z2516 121),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,(R (R Z7181 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3574,(R (R (R Z7355 u44 44) u98 98) u108 108),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R Z1010 u4 4),Z4700,(R (R Z7827 u44 44) u108 108),(R Z1010 u4 4)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u101 Z2740 101),Z6947,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z512,Z3786,(R Z7466 u104 104),Z512⟩,⟨Z1206,Z5150,Z1206,Z1206⟩,⟨(R Z2032 u56 56),Z6168,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2940 121),Z7030,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z694,Z4168,(R (R (R Z7645 u44 44) u98 98) u108 108),Z694⟩,⟨(R u27 Z1404 27),Z5345,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,Z6396,Z2378,Z2378⟩,⟨Z3174,(R (R Z7121 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z787,Z4404,(R (R (R Z7748 u44 44) u98 98) u108 108),Z787⟩,⟨(R u27 Z1559 27),(R Z5487 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2567,(R (R Z6641 u44 44) u108 108),Z2567,Z2567⟩,⟨(R u120 Z3304 120),(R Z7205 u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z326,Z3632,Z7383,Z326⟩,⟨(R u68 Z1032 68),Z5070,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1881 37),Z6032,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2781 120),Z6977,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3835,Z7501,(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5178,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6226,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2956 57),Z7050,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z713,Z4236,(R (R Z7669 u44 44) u108 108),Z713⟩,⟨(R u85 Z1475 85),Z5376,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2418,Z6484,Z2418,Z2418⟩,⟨Z3200,Z7142,Z3200,Z3200⟩⟩,⟨⟨Z816,Z4480,(R Z7771 u104 104),Z816⟩,⟨(R u91 Z1598 91),Z5574,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6889,Z2600,Z2600⟩,⟨Z3375,(R Z7251 u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,Z7278,(R u65 Z31 65)⟩,⟨Z901,Z4565,Z7794,Z901⟩,⟨Z1647,Z5690,Z1647,Z1647⟩,⟨Z2663,Z6911,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7430,(R u65 Z437 65)⟩,⟨Z1154,(R Z5092 u86 86),Z1154,Z1154⟩,⟨(R u37 Z1912 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2892 120),(R Z7001 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z660,Z3882,(R (R Z7532 u44 44) u108 108),Z660⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u101 Z2307 101),Z6314,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R (R Z7075 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z752,Z4303,Z7700,Z752⟩,⟨Z1512,(R Z5428 u86 86),Z1512,Z1512⟩,⟨Z2455,(R Z6558 u98 98),Z2455,Z2455⟩,⟨Z3259,Z7163,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R (R Z7313 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4640,(R Z7813 u104 104),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5762,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2691 120),Z6934,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z488,Z3756,(R Z7451 u98 98),Z488⟩,⟨(R u85 Z1186 85),Z5116,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),Z6124,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2928 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z681,Z4120,(R (R Z7550 u44 44) u108 108),Z681⟩,⟨(R u91 Z1392 91),(R Z5321 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2351,Z6358,Z2351,Z2351⟩,⟨(R u121 Z3136 121),Z7093,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z774,(R Z4360 u86 86),(R (R (R Z7734 u44 44) u98 98) u108 108),Z774⟩,⟨Z1539,(R Z5464 u86 86),Z1539,Z1539⟩,⟨Z2541,(R Z6614 u104 104),Z2541,Z2541⟩,⟨(R Z3289 u56 56),Z7188,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z247,Z3579,(R Z7362 u104 104),Z247⟩,⟨(R Z1015 u4 4),Z4728,Z7839,(R Z1015 u4 4)⟩,⟨Z1817,Z5845,Z1817,Z1817⟩,⟨Z2753,(R Z6951 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z541 91),Z3800,(R (R Z7470 u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R u8 Z1213 8),Z5155,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2102 121),Z6178,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z7036,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z700,Z4183,(R Z7649 u98 98),Z700⟩,⟨(R u91 Z1424 91),Z5351,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R Z6456 u98 98),Z2382,Z2382⟩,⟨Z3183,(R Z7128 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u8 Z792 8),Z4428,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u8 Z792 8)⟩,⟨(R u27 Z1566 27),(R Z5493 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,Z6662,Z2578,Z2578⟩,⟨(R u120 Z3308 120),Z7210,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3639,Z7399,(R (R Z350 u69 69) u72 72)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5074,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1890 101),Z6040,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,(R Z6982 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z596 68),Z3859,Z7506,(R u68 Z596 68)⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R Z2168 u98 98),Z6250,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2976 121),Z7054,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,(R Z4253 u86 86),Z7673,Z717⟩,⟨Z1483,Z5388,Z1483,Z1483⟩,⟨Z2429,(R (R Z6506 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3204,(R Z7146 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R Z825 u72 72),Z4496,(R Z7775 u104 104),(R Z825 u72 72)⟩,⟨Z1626,Z5599,Z1626,Z1626⟩,⟨Z2630,(R (R Z6894 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3382,(R Z7257 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3464,Z7284,(R u1 Z40 1)⟩,⟨Z909,Z4584,(R (R (R Z7799 u44 44) u104 104) u108 108),Z909⟩,⟨Z1651,Z5700,Z1651,Z1651⟩,⟨(R u120 Z2674 120),Z6915,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z455,Z3718,Z7435,Z455⟩,⟨(R Z1172 u21 21),(R Z5096 u86 86),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1939 101),Z6086,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2900 120),Z7005,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4052,Z7537,(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),Z5266,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6324 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),Z7080,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z757,Z4308,Z7704,Z757⟩,⟨Z1516,(R Z5432 u86 86),Z1516,Z1516⟩,⟨Z2464,(R (R Z6576 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3264,Z7167,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R (R Z7336 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z4656,(R (R Z7819 u44 44) u108 108),(R u91 Z973 91)⟩,⟨Z1733,Z5777,Z1733,Z1733⟩,⟨Z2700,(R Z6938 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z498,Z3763,Z7456,Z498⟩,⟨(R u85 Z1190 85),Z5132,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),(R Z6140 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,Z4136,Z7555,Z685⟩,⟨(R u27 Z1396 27),Z5331,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,(R Z6370 u104 104),Z2356,Z2356⟩,⟨(R u121 Z3149 121),(R (R Z7111 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,Z4372,(R Z7740 u98 98),Z778⟩,⟨(R Z1548 u86 86),(R Z5470 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2554,(R Z6622 u104 104),Z2554,Z2554⟩,⟨Z3294,(R Z7194 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3595,(R Z7371 u104 104),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1021 68),Z5010,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1824,Z5854,Z1824,Z1824⟩,⟨Z2771,Z6956,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3814,Z7474,(R u91 Z550 91)⟩,⟨Z1232,Z5163,Z1232,Z1232⟩,⟨Z2126,(R Z6194 u98 98),Z2126,Z2126⟩,⟨(R u57 Z2948 57),Z7042,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z704,(R Z4196 u86 86),Z7656,Z704⟩,⟨(R u91 Z1428 91),Z5357,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z6464 u104 104),Z2392,Z2392⟩,⟨Z3192,(R Z7132 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z797 8),Z4444,(R Z7758 u98 98),(R u8 Z797 8)⟩,⟨(R u91 Z1584 91),(R Z5500 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u98 98),Z6672,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3321,Z7234,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3649,(R Z7403 u104 104),(R u8 Z357 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5078,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6048,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2830 u56 56),Z6987,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u68 Z608 68),Z3863,Z7513,(R u68 Z608 68)⟩,⟨Z1331,Z5196,Z1331,Z1331⟩,⟨(R Z2195 u44 44),(R Z6264 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2980 121),(R Z7060 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z722,Z4264,Z7683,Z722⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2433,Z6522,Z2433,Z2433⟩,⟨Z3208,(R Z7151 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z830,Z4516,(R (R Z7779 u44 44) u108 108),Z830⟩,⟨Z1630,Z5611,Z1630,Z1630⟩,⟨Z2644,Z6898,Z2644,Z2644⟩,⟨Z3415,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3436,(R Z7270 u104 104),(R u1 Z10 1)⟩,⟨(R u65 Z872 65),Z4536,Z7784,(R u65 Z872 65)⟩,⟨Z1636,Z5673,Z1636,Z1636⟩,⟨Z2650,Z6903,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z368 8),Z3670,Z7408,(R u8 Z368 8)⟩,⟨Z1110,Z5085,Z1110,Z1110⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6062 u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u120 Z2841 120),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z639,Z3874,(R (R Z7523 u98 98) u104 104),Z639⟩,⟨Z1351,(R Z5214 u86 86),Z1351,Z1351⟩,⟨(R Z2221 u108 108),Z6296,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7067,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,Z4276,(R Z7693 u98 98),Z728⟩,⟨Z1505,Z5411,Z1505,Z1505⟩,⟨Z2439,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2439,Z2439⟩,⟨Z3233,(R (R Z7156 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R (R Z7300 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R (R Z932 u66 66) u86 86),Z4600,(R Z7805 u104 104),(R (R Z932 u66 66) u86 86)⟩,⟨Z1656,Z5723,Z1656,Z1656⟩,⟨Z2682,(R Z6922 u98 98),Z2682,Z2682⟩⟩,⟨⟨Z478,Z3743,(R Z7444 u98 98),Z478⟩,⟨(R u85 Z1177 85),Z5103,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),Z6100,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7010 u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z674,Z4080,(R Z7543 u104 104),Z674⟩,⟨(R u91 Z1383 91),Z5301,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2333,Z6338,Z2333,Z2333⟩,⟨(R Z3102 u108 108),Z7086,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z764,(R Z4328 u86 86),(R (R Z7715 u44 44) u108 108),Z764⟩,⟨Z1527,(R Z5445 u86 86),Z1527,Z1527⟩,⟨(R (R Z2486 u104 104) u108 108),Z6592,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3271,(R Z7178 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3569,Z7349,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z985,Z4684,(R (R Z7824 u44 44) u108 108),Z985⟩,⟨Z1773,Z5809,Z1773,Z1773⟩,⟨(R u101 Z2734 101),Z6943,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3780,(R Z7462 u104 104),(R Z509 u66 66)⟩,⟨Z1202,Z5142,Z1202,Z1202⟩,⟨(R Z2009 u104 104),Z6158,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2937 121),Z7026,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z690,Z4156,Z7640,Z690⟩,⟨(R u27 Z1401 27),Z5339,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z6388,Z2374,Z2374⟩,⟨Z3162,Z7116,Z3162,Z3162⟩⟩,⟨⟨Z784,Z4392,(R (R Z7745 u98 98) u104 104),Z784⟩,⟨Z1553,(R Z5478 u86 86),Z1553,Z1553⟩,⟨Z2563,(R (R Z6636 u44 44) u108 108),Z2563,Z2563⟩,⟨(R u120 Z3301 120),Z7199,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3616,(R (R Z7378 u44 44) u108 108),(R u8 Z305 8)⟩,⟨(R u68 Z1029 68),Z5065,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1876 37),Z5862,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2778,(R Z6974 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z560,Z3824,Z7480,Z560⟩,⟨Z1254,Z5175,Z1254,Z1254⟩,⟨(R Z2143 u44 44),Z6210,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2953 57),Z7047,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,Z4220,(R Z7665 u104 104),Z710⟩,⟨Z1470,Z5371,Z1470,Z1470⟩,⟨Z2412,Z6476,Z2412,Z2412⟩,⟨Z3197,(R (R Z7138 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z810,Z4468,(R Z7766 u98 98),Z810⟩,⟨(R u91 Z1592 91),Z5553,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2593 u98 98),Z6885,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3341,(R Z7248 u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R (R Z7275 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z894,Z4556,Z7789,Z894⟩,⟨Z1643,Z5678,Z1643,Z1643⟩,⟨Z2657,Z6908,Z2657,Z2657⟩⟩,⟨⟨Z406,Z3692,(R (R Z7427 u44 44) u108 108),Z406⟩,⟨Z1114,(R Z5089 u86 86),Z1114,Z1114⟩,⟨(R u37 Z1909 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u120 Z2887 120),(R Z6998 u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z645,Z3879,(R Z7528 u98 98),Z645⟩,⟨Z1355,(R Z5221 u86 86),Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z6308,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7072 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4292,(R Z7697 u104 104),Z747⟩,⟨Z1509,(R Z5421 u86 86),Z1509,Z1509⟩,⟨Z2449,(R Z6548 u98 98),Z2449,Z2449⟩,⟨Z3251,Z7160,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3514,Z7309,(R u68 (R u65 Z116 65) 68)⟩,⟨Z936,Z4620,(R Z7809 u104 104),Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5755,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2687,Z6927,Z2687,Z2687⟩⟩,⟨⟨Z484,Z3749,(R Z7448 u98 98),Z484⟩,⟨Z1182,Z5112,Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z6114,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2917 57),(R Z7014 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z678,Z4100,(R (R Z7547 u44 44) u108 108),Z678⟩,⟨(R u91 Z1388 91),(R Z5316 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6346,Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z7090,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z771,(R Z4344 u86 86),Z7721,Z771⟩,⟨Z1533,(R Z5452 u86 86),Z1533,Z1533⟩,⟨(R u121 Z2519 121),(R Z6606 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,Z7182,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3575,(R Z7356 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1011,Z4704,(R (R Z7831 u44 44) u108 108),Z1011⟩,⟨Z1813,Z5826,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6948,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R Z7467 u104 104),(R u27 Z518 27)⟩,⟨(R u8 Z1207 8),Z5151,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2067 57),Z6170,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z7031,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z695,Z4172,(R Z7646 u98 98),Z695⟩,⟨(R u91 Z1421 91),Z5346,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,Z6398,Z2379,Z2379⟩,⟨Z3178,Z7122,Z3178,Z3178⟩⟩,⟨⟨(R u8 Z788 8),Z4412,(R (R (R Z7749 u44 44) u98 98) u108 108),(R u8 Z788 8)⟩,⟨(R u27 Z1560 27),(R Z5488 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,(R (R Z6642 u44 44) u108 108),Z2568,Z2568⟩,⟨(R u120 Z3305 120),(R Z7207 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3633,Z7389,(R (R Z347 u69 69) u72 72)⟩,⟨(R u68 Z1034 68),Z5071,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1885 37),Z6034,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2790 120),Z6978,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3841,(R Z7502 u98 98),(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5180,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6234,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),Z7051,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z714,Z4244,(R (R Z7670 u44 44) u108 108),Z714⟩,⟨Z1476,Z5377,Z1476,Z1476⟩,⟨Z2420,Z6486,Z2420,Z2420⟩,⟨Z3201,Z7143,Z3201,Z3201⟩⟩,⟨⟨Z819,Z4484,(R Z7772 u104 104),Z819⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨Z2616,(R Z6891 u98 98),Z2616,Z2616⟩,⟨Z3376,(R Z7253 u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,Z7279,(R u65 Z32 65)⟩,⟨Z905,Z4568,Z7795,Z905⟩,⟨Z1648,Z5691,Z1648,Z1648⟩,⟨Z2667,Z6912,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3712,Z7431,(R u65 Z441 65)⟩,⟨Z1158,(R Z5093 u86 86),Z1158,Z1158⟩,⟨(R u37 Z1913 37),Z6078,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2894 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3883,Z7533,(R Z665 u69 69)⟩,⟨(R u27 Z1363 27),Z5255,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2310 101),Z6316,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3073 u44 44),Z7076,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z753,Z4304,Z7701,Z753⟩,⟨Z1513,(R Z5429 u86 86),Z1513,Z1513⟩,⟨(R Z2458 u44 44),(R Z6562 u98 98),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3260,Z7164,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7314,(R u65 Z126 65)⟩,⟨(R u91 Z964 91),Z4644,(R Z7814 u104 104),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5768,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2692 120),Z6935,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z491,Z3757,(R Z7453 u104 104),Z491⟩,⟨(R u85 Z1187 85),Z5127,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z6126,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z682,Z4124,(R (R Z7551 u44 44) u108 108),Z682⟩,⟨(R u91 Z1393 91),(R Z5322 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2353,(R Z6362 u98 98),Z2353,Z2353⟩,⟨(R u121 Z3138 121),Z7094,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z775,(R Z4363 u86 86),(R Z7735 u98 98),Z775⟩,⟨Z1542,(R Z5466 u86 86),Z1542,Z1542⟩,⟨Z2548,(R Z6616 u104 104),Z2548,Z2548⟩,⟨Z3291,Z7191,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3589,(R (R Z7363 u44 44) u108 108),(R u8 Z261 8)⟩,⟨Z1016,Z4732,Z7842,Z1016⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2758,(R (R Z6952 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z544 91),Z3810,(R (R Z7471 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R u8 Z1215 8),Z5158,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2106 121),Z6186,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7037,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,Z4184,(R Z7650 u98 98),Z701⟩,⟨(R u91 Z1425 91),Z5352,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2383,Z6458,Z2383,Z2383⟩,⟨Z3186,(R (R Z7129 u98 98) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u8 Z794 8),Z4432,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u8 Z794 8)⟩,⟨(R u27 Z1570 27),(R Z5494 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,Z6664,Z2580,Z2580⟩,⟨(R u120 Z3310 120),Z7213,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3641,Z7400,(R Z352 u69 69)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5075,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1891 101),Z6042,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2819,Z6983,Z2819,Z2819⟩⟩,⟨⟨(R u68 Z602 68),Z3860,Z7507,(R u68 Z602 68)⟩,⟨Z1324,Z5191,Z1324,Z1324⟩,⟨(R (R Z2169 u98 98) u108 108),Z6252,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),Z7057,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z718,(R Z4255 u86 86),Z7675,Z718⟩,⟨(R u85 Z1487 85),Z5400,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,(R (R Z6508 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3205,(R Z7148 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z827 u72 72),Z4504,(R (R Z7776 u44 44) u108 108),(R Z827 u72 72)⟩,⟨Z1627,Z5602,Z1627,Z1627⟩,⟨Z2639,Z6895,Z2639,Z2639⟩,⟨Z3390,(R (R Z7258 u44 44) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3465,Z7286,(R u1 Z41 1)⟩,⟨Z911,Z4588,(R (R (R Z7800 u44 44) u104 104) u108 108),Z911⟩,⟨Z1652,Z5705,Z1652,Z1652⟩,⟨Z2676,Z6916,Z2676,Z2676⟩⟩,⟨⟨Z459,Z3719,(R (R Z7437 u44 44) u108 108),Z459⟩,⟨Z1173,(R Z5097 u86 86),Z1173,Z1173⟩,⟨(R u101 Z1940 101),Z6088,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2903 120),Z7006,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4060,(R (R (R Z7539 u44 44) u104 104) u108 108),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),Z5278,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z6326,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u44 44),Z7081,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z758,Z4312,(R (R (R Z7705 u44 44) u104 104) u108 108),Z758⟩,⟨Z1517,(R Z5437 u86 86),Z1517,Z1517⟩,⟨Z2465,Z6578,Z2465,Z2465⟩,⟨Z3265,Z7172,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3563,Z7337,(R u68 Z175 68)⟩,⟨(R u91 Z977 91),Z4664,(R (R Z7820 u44 44) u108 108),(R u91 Z977 91)⟩,⟨Z1734,Z5780,Z1734,Z1734⟩,⟨(R u37 Z2703 37),(R (R Z6939 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z501,Z3764,Z7458,Z501⟩,⟨Z1193,Z5135,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),Z7022,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z686,Z4140,Z7559,Z686⟩,⟨(R u27 Z1397 27),Z5333,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,(R Z6372 u104 104),Z2366,Z2366⟩,⟨(R u121 Z3150 121),Z7112,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4376,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u8 Z779 8)⟩,⟨Z1549,(R Z5471 u86 86),Z1549,Z1549⟩,⟨Z2557,(R Z6624 u104 104),Z2557,Z2557⟩,⟨(R u120 Z3295 120),(R (R Z7195 u44 44) u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3596,(R Z7373 u104 104),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u68 Z1025 68),Z5057,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,⟨(R Z2774 u56 56),Z6957,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3816,Z7475,(R u91 Z554 91)⟩,⟨(R u120 Z1234 120),Z5164,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2135,(R Z6196 u98 98),Z2135,Z2135⟩,⟨(R u57 Z2949 57),(R Z7043 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4204,(R (R (R Z7660 u44 44) u104 104) u108 108),Z705⟩,⟨(R u91 Z1429 91),Z5360,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R (R Z6466 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3193,(R Z7133 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z804,Z4448,(R Z7759 u98 98),Z804⟩,⟨(R u91 Z1585 91),(R Z5506 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2589,Z6696,Z2589,Z2589⟩,⟨Z3326,(R Z7238 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3661,(R (R Z7404 u44 44) u108 108),(R u8 Z361 8)⟩,⟨Z1106,Z5079,Z1106,Z1106⟩,⟨(R u101 Z1896 101),Z6054,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2834 120),Z6988,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3864,(R (R Z7515 u44 44) u108 108),(R Z614 u108 108)⟩,⟨Z1344,Z5199,Z1344,Z1344⟩,⟨Z2214,(R (R Z6268 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,Z4268,(R Z7688 u98 98),Z723⟩,⟨Z1501,Z5406,Z1501,Z1501⟩,⟨Z2434,Z6526,Z2434,Z2434⟩,⟨Z3209,(R (R Z7152 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z859 65),Z4520,(R (R Z7780 u44 44) u108 108),(R u65 Z859 65)⟩,⟨Z1631,Z5619,Z1631,Z1631⟩,⟨Z2645,Z6899,Z2645,Z2645⟩,⟨Z3417,(R Z7266 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R Z7271 u104 104),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4544,Z7785,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,Z5674,Z1640,Z1640⟩,⟨Z2651,Z6905,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z369 8),Z3689,Z7409,(R u8 Z369 8)⟩,⟨Z1111,Z5086,Z1111,Z1111⟩,⟨(R u37 Z1906 37),(R Z6064 u98 98),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2850,(R Z6995 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z640,Z3875,(R (R (R Z7524 u44 44) u98 98) u108 108),Z640⟩,⟨Z1352,(R Z5215 u86 86),Z1352,Z1352⟩,⟨Z2222,Z6302,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7068,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,Z4280,(R Z7694 u98 98),Z733⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨Z2443,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2443,Z2443⟩,⟨Z3234,(R (R Z7157 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3509,Z7301,Z88⟩,⟨(R Z933 u66 66),Z4604,(R Z7806 u104 104),(R Z933 u66 66)⟩,⟨Z1657,Z5737,Z1657,Z1657⟩,⟨(R u120 Z2684 120),(R Z6924 u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z480,Z3745,(R (R Z7445 u98 98) u104 104),Z480⟩,⟨(R u85 Z1178 85),Z5106,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z6102,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7011 u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z675,Z4084,(R Z7544 u104 104),Z675⟩,⟨(R u91 Z1384 91),(R Z5313 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,Z6340,Z2339,Z2339⟩,⟨(R Z3103 u108 108),(R Z7087 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z765,(R Z4332 u86 86),(R (R Z7716 u44 44) u108 108),Z765⟩,⟨Z1529,(R Z5447 u86 86),Z1529,Z1529⟩,⟨(R (R Z2487 u104 104) u108 108),Z6594,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3274,Z7179,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3570,(R Z7353 u98 98),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z989,Z4688,(R (R Z7825 u44 44) u108 108),Z989⟩,⟨Z1786,Z5814,Z1786,Z1786⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6944,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z510 u66 66),Z3783,(R Z7464 u104 104),(R Z510 u66 66)⟩,⟨Z1203,Z5146,Z1203,Z1203⟩,⟨(R u8 Z2020 8),Z6162,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u121 Z2938 121),Z7027,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z691,Z4160,(R Z7643 u98 98),Z691⟩,⟨(R u27 Z1402 27),Z5340,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,Z6390,Z2376,Z2376⟩,⟨Z3172,(R Z7118 u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z785 8),Z4396,(R (R Z7746 u98 98) u104 104),(R u8 Z785 8)⟩,⟨(R u27 Z1554 27),(R Z5479 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2564,(R (R Z6638 u44 44) u108 108),Z2564,Z2564⟩,⟨Z3302,Z7200,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3619,(R (R Z7379 u44 44) u108 108),(R u8 Z306 8)⟩,⟨Z1030,Z5066,Z1030,Z1030⟩,⟨(R u37 Z1879 37),Z5907,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2779 u56 56),(R (R Z6975 u44 44) u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z565,Z3830,Z7481,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5176,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2150,Z6222,Z2150,Z2150⟩,⟨(R u57 Z2954 57),Z7048,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,Z4228,(R (R Z7667 u44 44) u108 108),Z711⟩,⟨(R Z1472 u21 21),Z5372,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2414,Z6480,Z2414,Z2414⟩,⟨Z3198,Z7139,Z3198,Z3198⟩⟩,⟨⟨Z813,Z4472,(R (R (R Z7769 u44 44) u104 104) u108 108),Z813⟩,⟨(R u91 Z1596 91),Z5557,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,Z6886,Z2594,Z2594⟩,⟨Z3372,(R (R Z7249 u98 98) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R (R Z7276 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z896,Z4560,Z7791,Z896⟩,⟨Z1644,Z5679,Z1644,Z1644⟩,⟨Z2661,(R Z6909 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z411 1),Z3694,Z7428,(R u1 Z411 1)⟩,⟨Z1115,(R Z5090 u86 86),Z1115,Z1115⟩,⟨(R u37 Z1910 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2889 120),(R Z6999 u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z647,Z3880,(R Z7529 u98 98),Z647⟩,⟨Z1356,Z5249,Z1356,Z1356⟩,⟨(R u37 Z2291 37),(R Z6310 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7073,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z749,Z4296,(R (R Z7698 u44 44) u108 108),Z749⟩,⟨Z1510,(R Z5424 u86 86),Z1510,Z1510⟩,⟨Z2450,(R Z6552 u98 98),Z2450,Z2450⟩,⟨Z3257,Z7161,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3515,Z7311,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z941 27),Z4624,(R Z7810 u104 104),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5756,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2688,Z6928,Z2688,Z2688⟩⟩,⟨⟨Z485,Z3750,(R Z7449 u98 98),Z485⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z6116,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2923 57),(R Z7015 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z679,Z4112,(R (R Z7548 u44 44) u108 108),Z679⟩,⟨(R u91 Z1389 91),(R Z5317 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6354,Z2348,Z2348⟩,⟨(R u57 Z3118 57),Z7091,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,(R Z4348 u86 86),Z7725,Z772⟩,⟨Z1536,(R Z5455 u86 86),Z1536,Z1536⟩,⟨(R u121 Z2523 121),(R Z6608 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3283,Z7184,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3577,(R Z7360 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1013 u4 4),Z4708,Z7835,(R Z1013 u4 4)⟩,⟨Z1814,Z5829,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6949 u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3792,(R (R Z7468 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R u8 Z1209 8),Z5152,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2093 121),Z6174,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7032,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z698,Z4180,(R Z7647 u98 98),Z698⟩,⟨(R u91 Z1422 91),Z5349,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,Z6400,Z2380,Z2380⟩,⟨Z3180,Z7124,Z3180,Z3180⟩⟩,⟨⟨Z789,Z4416,(R (R (R Z7750 u44 44) u98 98) u108 108),Z789⟩,⟨(R u27 Z1564 27),(R Z5491 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,(R (R Z6644 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3306,(R (R Z7208 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3635,Z7391,(R (R Z348 u69 69) u72 72)⟩,⟨(R u68 Z1035 68),Z5072,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1888 37),Z6036,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2791 120),Z6979,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z592,Z3854,(R Z7504 u104 104),Z592⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5181,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2166 u108 108),Z6246,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),Z7052,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z715,Z4248,(R (R Z7671 u44 44) u108 108),Z715⟩,⟨(R u85 Z1481 85),Z5379,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2421,(R Z6494 u98 98),Z2421,Z2421⟩,⟨Z3202,Z7144,Z3202,Z3202⟩⟩,⟨⟨Z822,Z4488,(R Z7773 u104 104),Z822⟩,⟨Z1621,Z5587,Z1621,Z1621⟩,⟨Z2618,Z6892,Z2618,Z2618⟩,⟨Z3378,(R Z7255 u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3460,Z7280,(R u65 Z33 65)⟩,⟨Z906,Z4572,(R (R (R Z7797 u44 44) u104 104) u108 108),Z906⟩,⟨Z1649,Z5693,Z1649,Z1649⟩,⟨(R Z2670 u56 56),Z6913,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3715,Z7432,(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),(R Z5094 u86 86),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1914 37),Z6080,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2896 120),Z7003,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3886,Z7535,(R Z666 u69 69)⟩,⟨(R u27 Z1374 27),Z5256,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2311 101),(R Z6318 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,Z7078,Z3074,Z3074⟩⟩,⟨⟨Z754,Z4305,Z7702,Z754⟩,⟨Z1514,(R Z5430 u86 86),Z1514,Z1514⟩,⟨(R Z2460 u44 44),(R Z6564 u98 98),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3262,Z7165,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7315,(R u65 Z127 65)⟩,⟨(R u91 Z967 91),Z4648,(R Z7815 u104 104),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5774,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2693,(R Z6936 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z495,Z3758,(R (R Z7454 u44 44) u108 108),Z495⟩,⟨(R u85 Z1188 85),Z5129,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),(R Z6130 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z683,Z4128,Z7552,Z683⟩,⟨Z1394,(R Z5324 u86 86),Z1394,Z1394⟩,⟨Z2354,(R Z6364 u98 98),Z2354,Z2354⟩,⟨(R u121 Z3143 121),(R Z7108 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,(R Z4364 u86 86),(R Z7738 u98 98),Z776⟩,⟨Z1545,(R Z5467 u86 86),Z1545,Z1545⟩,⟨Z2551,(R Z6618 u104 104),Z2551,Z2551⟩,⟨(R u120 Z3292 120),(R Z7192 u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z272,Z3591,Z7365,Z272⟩,⟨(R u68 Z1018 68),Z4935,Z7843,(R u68 Z1018 68)⟩,⟨Z1819,Z5850,Z1819,Z1819⟩,⟨Z2760,Z6953,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z546 91),Z3811,(R (R Z7472 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u8 Z1218 8),Z5159,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2112,Z6188,Z2112,Z2112⟩,⟨Z2946,Z7038,Z2946,Z2946⟩⟩,⟨⟨Z702,Z4188,(R (R Z7653 u44 44) u108 108),Z702⟩,⟨(R u91 Z1426 91),Z5354,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z6460,Z2388,Z2388⟩,⟨Z3187,(R (R (R Z7130 u44 44) u98 98) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u8 Z795 8),Z4436,(R Z7755 u98 98),(R u8 Z795 8)⟩,⟨(R u27 Z1572 27),(R Z5496 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩,⟨Z3313,(R (R Z7231 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3642,(R Z7401 u98 98),(R u8 Z355 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5076,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1892 101),Z6044,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,(R (R Z6985 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z603,Z3861,Z7509,Z603⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨Z2170,(R Z6254 u98 98),Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R Z7058 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z720,(R Z4256 u86 86),Z7676,Z720⟩,⟨(R u85 Z1493 85),Z5401,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,Z6510,Z2431,Z2431⟩,⟨Z3206,(R Z7149 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z828 u72 72),Z4508,(R (R Z7777 u44 44) u108 108),(R Z828 u72 72)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨Z2641,Z6896,Z2641,Z2641⟩,⟨Z3397,Z7259,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3491,Z7289,(R u1 Z42 1)⟩,⟨Z918,Z4592,(R (R (R Z7801 u44 44) u104 104) u108 108),Z918⟩,⟨Z1653,Z5706,Z1653,Z1653⟩,⟨(R u120 Z2678 120),Z6917,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z471,Z3722,Z7438,Z471⟩,⟨(R Z1174 u21 21),(R Z5099 u86 86),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1941 101),Z6092,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7007,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z671,(R Z4064 u86 86),(R Z7540 u104 104),Z671⟩,⟨(R u91 Z1380 91),Z5282,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z6328,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7083,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,(R Z4316 u86 86),(R (R Z7712 u44 44) u108 108),Z759⟩,⟨Z1518,(R Z5441 u86 86),Z1518,Z1518⟩,⟨Z2471,Z6580,Z2471,Z2471⟩,⟨Z3267,Z7173,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3564,Z7339,(R u68 Z176 68)⟩,⟨(R u91 Z979 91),Z4668,(R (R Z7821 u44 44) u108 108),(R u91 Z979 91)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨(R u37 Z2708 37),Z6940,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z504,Z3775,Z7459,Z504⟩,⟨Z1194,Z5136,Z1194,Z1194⟩,⟨(R u101 Z1998 101),(R (R Z6144 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),Z7023,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z687,Z4144,Z7560,Z687⟩,⟨(R u27 Z1398 27),Z5334,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R (R Z6374 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3155,Z7113,Z3155,Z3155⟩⟩,⟨⟨Z780,Z4380,(R (R Z7742 u98 98) u104 104),Z780⟩,⟨(R Z1550 u86 86),(R Z5472 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2558,(R Z6626 u104 104),Z2558,Z2558⟩,⟨Z3297,Z7196,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3613,(R Z7375 u104 104),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1026,(R Z5058 u86 86),Z1026,Z1026⟩,⟨(R u68 Z1854 68),Z5856,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2775 u56 56),Z6958,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3817,Z7476,(R u91 Z555 91)⟩,⟨(R u120 Z1236 120),Z5165,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2138 u44 44),(R Z6202 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2950 57),Z7044,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,Z4208,(R Z7661 u104 104),Z707⟩,⟨(R u91 Z1430 91),Z5361,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z6468 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3194,(R Z7134 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z806,Z4452,(R Z7761 u98 98),Z806⟩,⟨(R u91 Z1586 91),(R Z5507 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2590 u98 98),Z6706,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3327,(R (R Z7241 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3663,Z7405,(R u8 Z362 8)⟩,⟨Z1107,Z5081,Z1107,Z1107⟩,⟨(R u101 Z1898 101),Z6056,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2837 120),Z6990,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z618,Z3866,Z7517,Z618⟩,⟨Z1345,Z5205,Z1345,Z1345⟩,⟨(R Z2217 u108 108),Z6272,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2982 121),Z7062,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4269,(R (R (R Z7690 u44 44) u98 98) u108 108),Z724⟩,⟨Z1502,Z5407,Z1502,Z1502⟩,⟨Z2435,(R Z6536 u98 98),Z2435,Z2435⟩,⟨Z3210,(R (R Z7153 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4524,(R (R Z7781 u44 44) u108 108),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1632,Z5623,Z1632,Z1632⟩,⟨Z2646,Z6900,Z2646,Z2646⟩,⟨Z3432,(R Z7267 u104 104),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35062 ok35062)
