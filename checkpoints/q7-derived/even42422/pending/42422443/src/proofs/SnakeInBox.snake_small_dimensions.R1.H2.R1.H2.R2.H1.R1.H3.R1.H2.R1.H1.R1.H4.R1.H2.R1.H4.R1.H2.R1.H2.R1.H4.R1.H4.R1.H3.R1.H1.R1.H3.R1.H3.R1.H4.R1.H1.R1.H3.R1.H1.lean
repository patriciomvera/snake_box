import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 125356406513826) (lf 1135039060579942512) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233317385855844362) (lf 9298167925027583557696) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1958123) (lf 129751902421006) (lf 1958123) (lf 1958123))) (node (node (lf 3288604687) (lf 3195229) (lf 3288604687) (lf 3288604687)) (node (lf 8781505959783715618958) (lf 7822257242551085383708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038389123694614) (lf 8855473108646722584676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926084153393) (lf 9445723842328297963546) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85232590957989897410068490) (lf 1035935126880305176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 1116985074618040360) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 135800692736036) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200477940) (lf 1153043558988234820) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1144024264971190316) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 9445426597056309575692) (lf 57731139018789) (lf 57731139018789)) (lf 70927023611969))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 9150539907251877609496) (lf 1384489) (lf 1384489)) (node (lf 7315628109) (lf 8412679177889687191624) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623227781164) (lf 6493974571253223391252) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46731190542357) (lf 3539303) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703081) (lf 8265096193911231774748) (lf 7583703081) (lf 7583703081)) (node (lf 8120885321) (lf 1112485874379390988) (lf 8120885321) (lf 8120885321)) (node (lf 2056437) (lf 108862389141536) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 1080971123422527516) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 7822320299542938452008) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 135804584968260) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 14899019870) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346527) (lf 1008913531800387648) (lf 4362346527) (lf 4362346527)) (node (lf 12953575585) (lf 1035953265466703916) (lf 12953575585) (lf 12953575585)) (node (lf 61029942616103) (lf 7305703363693911605260) (lf 61029942616103) (lf 61029942616103)) (lf 141304358969585))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 12483674274) (lf 756690502258327580) (lf 12483674274) (lf 12483674274)) (node (lf 13893165199) (lf 9371909876321398472788) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574767) (lf 8117459186528457113620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417827) (lf 9298185919634883772444) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1112511163281424398) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 108862657576996) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223348365) (lf 954870334661230632) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845856923) (lf 8855446054063609479208) (lf 16845856923) (lf 16845856923)) (node (lf 9371950412022486253726) (lf 2023528) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17249050861)) (node (node (lf 864779649745649816) (lf 963886881576763476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 62129454243913) (lf 140746884644876) (lf 62129454243913) (lf 62129454243913)) (lf 9482761497348356702400))) (node (node (node (lf 1278093) (lf 3260743) (lf 1278093) (lf 1278093)) (node (lf 11879702695) (lf 954848888547016732) (lf 11879702695) (lf 11879702695)) (node (lf 6241820741) (lf 9150593984532266614870) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762366017742) (lf 90170288537626) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 16443154581) (lf 8412616104405159706654) (lf 16443154581) (lf 16443154581)) (node (lf 14698569883) (lf 135800424005664) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 122057602613296) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431771) (lf 136352529055788) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551351525532) (lf 1080959575597105196) (lf 138551351525532) (lf 138551351525532)) (node (lf 140752589668572) (lf 5682263784414951669772) (lf 140752589668572) (lf 140752589668572)) (lf 140203773386943)) (node (node (lf 1351717) (lf 1035951072684589152) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8265096210403906191418) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 738668408778031118) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3457315) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 1925325) (lf 9150666030031676768320) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 9445723835731228196878) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 9371783744745506291740) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951430) (lf 9150666050922397696102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363505) (lf 90170691190816) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008776339) (lf 1144021517937393688) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 11811577904) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140754200477880) (lf 120959567364166) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7010483411371519295630) (lf 1116999922052169780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 1117009263874179116) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 87970325725196) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525345))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 8486511163792654336024) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832738445) (lf 8412724213885960978504) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823949) (lf 720657311219318804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840616371656237074) (lf 3309929) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132503030849705) (lf 9298113862040845713436) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510256153) (lf 12013633548) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 129753110380576) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 878300893987373086) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 9150485872852442087464) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 135805658841156) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889558125) (lf 15838576744) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830173) (lf 1116999922857476160) (lf 6509830173) (lf 6509830173)) (node (lf 12953526449) (lf 1117024657037197356) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 792710507210866700) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751857))) (node (node (node (lf 13490266265) (lf 3506497) (lf 13490266265) (lf 13490266265)) (node (lf 128655344124066) (lf 7379454319987958022172) (lf 128655344124066) (lf 128655344124066)) (node (lf 1071978770998018190) (lf 9298167936022699835476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110621361578709332567638062) (lf 129752305074196) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838675991) (lf 3252619) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 135799618699284) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682637) (lf 1035935127954047016) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953542813) (lf 8855464068462118993960) (lf 12953542813) (lf 12953542813)) (node (lf 53332690051105) (lf 15973376110) (lf 53332690051105) (lf 53332690051105)) (lf 16980549853)) (node (node (lf 1008911880453079192) (lf 1080980471888609364) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1859779) (lf 8855464071760653877294) (lf 1859779) (lf 1859779)) (node (lf 57731273269289) (lf 9445732841830971326476) (lf 57731273269289) (lf 57731273269289)) (lf 3318163))) (node (node (node (lf 13691486349) (lf 3195211) (lf 13691486349) (lf 13691486349)) (node (lf 97318524477583) (lf 1080949679992438812) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 9372062999808240975958) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 10335322138) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 3383707) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 9298113863140357341214) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 16577200160) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 140749300564016) (lf 1040503) (lf 1040503))) (node (node (lf 86441664369572614550765582) (lf 878307492130979886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 1135009369000722476) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652128) (lf 666609715228344332) (lf 140752589652128) (lf 140752589652128)) (lf 9445881518900173848766)) (node (node (lf 55528894308389) (lf 1144037459110920203) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 9298113878533520130106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8707601871202370748430) (lf 1925227) (lf 1925227)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 1026904284635430936) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 9445804900524521013262) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 8855301932278463594524) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 9372063014101892137072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124990128) (lf 792721499911225376) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 9371729708147047514152) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 1112510066051481648) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 130855172161606) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 954870335869190202) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862469153) (lf 1035945568885194796) (lf 70922862469153) (lf 70922862469153)) (node (lf 129757741858980) (lf 8781370831999322030092) (lf 129757741858980) (lf 129757741858980)) (lf 70926621089857))) (node (node (node (lf 1171591) (lf 3473719) (lf 1171591) (lf 1171591)) (node (lf 97318121824421) (lf 9372062965723380514840) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 9150611991234194735176) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399416036) (lf 792714902841458708) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 99516071190675) (lf 3244397) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880040) (lf 8412724189696705167388) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510157849) (lf 1112511163147206668) (lf 6510157849) (lf 6510157849)) (node (lf 2056403) (lf 8707854082677108604960) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397525) (lf 1026927928028200990) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8486457129393218813992) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 14764703795) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768221) (lf 140753327095916) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954589) (lf 963880284506996808) (lf 123705863954589) (lf 123705863954589)) (node (lf 17248559281) (lf 1144052852273938476) (lf 17248559281) (lf 17248559281)) (node (lf 1108012517094375590) (lf 76972793823244) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 141303956250817))) (node (node (node (lf 109962438312070) (lf 3195205) (lf 109962438312070) (lf 109962438312070)) (node (lf 59926403915789) (lf 8486258964412544385052) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 8707854076080038838292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3449251) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741530148) (lf 9372062967922403770396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107586587) (lf 1112485875318915098) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 9445804912619148918820) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345237) (lf 1144021519011135528) (lf 14832345237) (lf 14832345237)) (node (lf 16980074653) (lf 9298194933431208296488) (lf 16980074653) (lf 16980074653)) (node (lf 8657838173) (lf 17181892736) (lf 8657838173) (lf 8657838173)) (lf 70927023726687)) (node (node (lf 6644080675) (lf 1008923977362178134) (lf 6644080675) (lf 6644080675)) (node (lf 97926681079912863791333380) (lf 9372026949020989390894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 81373390077966) (lf 66527500738633) (lf 66527500738633)) (lf 3383707))) (node (node (node (lf 3154370575) (lf 3162451) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 7822203199355556839452) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960574963860) (lf 9298185957018279116896) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926084202605) (lf 120956614574106) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416458905) (lf 3309953) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 9298167906335885885470) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 1112518861070893088) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 14764703812) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 1008913530592428078) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 1080969471201902636) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 8707529812508821061644) (lf 15772459235) (lf 15772459235)) (lf 70927023841393)) (node (node (lf 88255274414894044227608580) (lf 1117018065000661092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 9372080998813587701818) (lf 7047028807) (lf 7047028807)) (node (lf 8255299691) (lf 9530015758) (lf 8255299691) (lf 8255299691)) (lf 3424537)))) (node (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 9150485864056349065240) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 8117261028144852451348) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161240211) (lf 3162467) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 8486403079600620503068) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167513) (lf 806229005090111500) (lf 5839167513) (lf 5839167513)) (node (lf 1007733) (lf 8707655924293503942688) (lf 1007733) (lf 1007733))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 7822284270745919422504) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 1112519961656279088) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 14764802140) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214846493) (lf 1144021520219095098) (lf 2214846493) (lf 2214846493)) (node (lf 11806492703664705503264) (lf 1080987063388209196) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892455) (lf 8117306059743079727116) (lf 1892455) (lf 1892455)) (lf 116061638510497148122693696))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 11879653541) (lf 8412426952121298173980) (lf 11879653541) (lf 11879653541)) (node (lf 6375989263) (lf 9298239987019668127816) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399366860) (lf 9932668948) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (node (lf 131954281685160) (lf 9371954881531346681884) (lf 131954281685160) (lf 131954281685160)) (node (lf 12691792315561036808216) (lf 1112479277443743758) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9224480056518695862450) (lf 8117360116132747804708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 107213658357800) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 9371900844932887904296) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 16577708126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980599005)) (node (node (lf 106113677893785) (lf 1080973874818842696) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 8855301942174068244526) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 122055186694156) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171700928))) (node (node (node (lf 221195) (lf 3342661) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 9371702679952213475356) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 9372026969911710318676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407411994799) (lf 6051252716781923729434) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 12416622741) (lf 1008893184392396830) (lf 12416622741) (lf 12416622741)) (node (lf 14832853147) (lf 16577151002) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 1062946276330995760) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 123158389325868) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980025501) (lf 9372080988917983051816) (lf 16980025501) (lf 16980025501)) (node (lf 141302345490653) (lf 639588117464072204) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887647)) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8855392017465150701620) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 87970459942926) (lf 66528037642281) (lf 66528037642281)) (lf 3293453))) (node (node (node (lf 113261375774854) (lf 3211609) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040583343) (lf 9150368772665060474908) (lf 16040583343) (lf 16040583343)) (node (lf 134155184283796) (lf 9372026976508780085344) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926084202545) (lf 130852219371546) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85231410240267290920763402) (lf 878307490654584856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 9372080983420424912926) (lf 1466519) (lf 1466519)) (node (lf 105181121517887267174711324) (lf 11006271524) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8121131113) (lf 15972810820) (lf 8121131113) (lf 8121131113))) (node (node (lf 122606352326799) (lf 878304193998700596) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 954873077803057196) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 693631312992616460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808609)) (node (node (lf 125906229469349) (lf 1117019164512288870) (lf 125906229469349) (lf 125906229469349)) (node (lf 876621) (lf 8412670166292385923136) (lf 876621) (lf 876621)) (node (lf 16846266603) (lf 108861181181966) (lf 16846266603) (lf 16846266603)) (lf 3244315))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 125356406538405) (lf 1144046255204073539) (lf 125356406538405) (lf 125356406538405)) (node (lf 1695949) (lf 9371954901322555981888) (lf 1695949) (lf 1695949)) (node (lf 1925347) (lf 130851414065166) (lf 1925347) (lf 1925347))) (node (node (lf 3288604685) (lf 3244381) (lf 3288604685) (lf 3288604685)) (node (lf 1450033) (lf 8855274910680699322396) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 9150621013826612281444) (lf 122609976631495) (lf 122609976631495)) (node (lf 111225898279995991999184944) (lf 1153006175592972314) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87421711769747) (lf 1080971123154092056) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023591) (lf 1134999473395957800) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 1112519960850972708) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284664) (lf 129749620686916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 1026927929504596020) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 1008922871206674476) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 6051252709085342334988) (lf 59930162274341) (lf 59930162274341)) (lf 70926889590897))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 8265105198911463276568) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241755149) (lf 8486466154184659615816) (lf 6241755149) (lf 6241755149)) (node (lf 132507057873125) (lf 720657308803399700) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834161) (lf 8412670146501176623132) (lf 7583834161) (lf 7583834161)) (node (lf 5839069209) (lf 135799081828364) (lf 5839069209) (lf 5839069209)) (node (lf 2007267) (lf 120957017227296) (lf 2007267) (lf 2007267))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 8412616109902717845544) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 12013338692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 129757271130206) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830105) (lf 1026927930309902400) (lf 2214830105) (lf 2214830105)) (node (lf 17248559295) (lf 1080989262411497516) (lf 17248559295) (lf 17248559295)) (node (lf 57731273252903) (lf 96766418878476) (lf 57731273252903) (lf 57731273252903)) (lf 141304358904033))) (node (node (node (lf 11342651527) (lf 3375425) (lf 11342651527) (lf 11342651527)) (node (lf 15704899746) (lf 6420223628153316507676) (lf 15704899746) (lf 15704899746)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 120956211920916) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954862087519273109) (lf 3391859) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 417811) (lf 8855473069064303984668) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 1112477078823108628) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 120957285662756) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813397) (lf 963877533915988008) (lf 10805813397) (lf 10805813397)) (node (lf 12819325083) (lf 9150593959243499175976) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 15839158380) (lf 1843297) (lf 1843297)) (lf 17249050845)) (node (node (lf 1008894837821505688) (lf 1008922877850550356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 811075) (lf 9298113871936450363438) (lf 811075) (lf 811075)) (node (lf 62129454243881) (lf 990868890815528972) (lf 62129454243881) (lf 62129454243881)) (lf 3162371))) (node (node (node (lf 13691486349) (lf 3293511) (lf 13691486349) (lf 13691486349)) (node (lf 12819243183) (lf 1008892084880769052) (lf 12819243183) (lf 12819243183)) (node (lf 6241820693) (lf 9298167937122211463254) (lf 6241820693) (lf 6241820693)) (node (lf 9372026984762366017710) (lf 792718201376342042) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 8265096195010743402526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 10737836064) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 11812012080) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882882575) (lf 138551552344108) (lf 52228882882575) (lf 52228882882575)) (node (lf 138550948823196) (lf 1116988373152940076) (lf 138550948823196) (lf 138550948823196)) (node (lf 123709958095008) (lf 5903624713299868942348) (lf 123709958095008) (lf 123709958095008)) (lf 9445881521099734106334)) (node (node (lf 29140078338083) (lf 1080987068958376032) (lf 29140078338083) (lf 29140078338083)) (node (lf 7896134315035445444742) (lf 8412670162993851039802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 90169483231246) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375377)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 1695939) (lf 9298239982621621616704) (lf 1695939) (lf 1695939)) (node (lf 59930565189677) (lf 1062927584633618446) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 7822284264148849655836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 9298240003512342544486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347121) (lf 8117306070738196004896) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 837756402579759250) (lf 878288799225069596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 8412499016312405999656) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 12013928496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523849851) (lf 122059079008326) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191075032088930599054) (lf 1135014320561684532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 1135023662652096556) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 8117288045344570212364) (lf 134706081079461) (lf 134706081079461)) (lf 70926889525313))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440740) (lf 9150593950447406153752) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906480269) (lf 9150593976835685220424) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 6493992585651732906004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840614172431630340) (lf 3539307) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607919) (lf 8265105201110486532124) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120868937) (lf 9396215820) (lf 8120868937) (lf 8120868937)) (node (lf 2023635) (lf 130852622024736) (lf 2023635) (lf 2023635))) (node (node (lf 10477894764999764770828) (lf 878307491057238046) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711622825) (lf 7896161319033439420456) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 13288128563) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 15972810856) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346521) (lf 1135014321366990912) (lf 4362346521) (lf 4362346521)) (node (lf 12953526433) (lf 1144046255204073516) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 8707655913298387664908) (lf 131407143297191) (lf 131407143297191)) (lf 141304224751841))) (node (node (node (lf 11275534470) (lf 3522881) (lf 11275534470) (lf 11275534470)) (node (lf 26941055082509) (lf 7822176177757792567324) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 8855464092651374805076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110621361578709332299202606) (lf 130851816718356) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838725143) (lf 3375481) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 9298239962830412316700) (lf 1466515) (lf 1466515)) (node (lf 6376087635) (lf 9932529684) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 130852890460196) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832378013) (lf 1080971124227833896) (lf 14832378013) (lf 14832378013)) (node (lf 16980123835) (lf 9150611973642008690728) (lf 16980123835) (lf 16980123835)) (node (lf 8657838175) (lf 16577839214) (lf 8657838175) (lf 8657838175)) (lf 16980484317)) (node (node (lf 1008911880453062808) (lf 1117009268907638868) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55531042054213) (lf 9298194936729743179822) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 1062926485121990668) (lf 66528037642341) (lf 66528037642341)) (lf 3326211))) (node (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 1116978477548273692) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785941) (lf 9372081014206750490710) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372022478413690945710) (lf 990876586591420442) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 3408255) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 8412724190796216795166) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 1112510064977739808) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 8707854091473201627184) (lf 974951) (lf 974951))) (node (node (lf 88521357615255) (lf 900827139535339566) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 954868679756480556) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 81373255860236) (lf 6913040483) (lf 6913040483)) (lf 9408965512754617893054)) (node (node (lf 55528894341157) (lf 1144037463741677664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9298194943326812946490) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 96766553096206) (lf 7449976939) (lf 7449976939)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 8265006119719660945432) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 68727060930605) (lf 5903651739295679725588) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 7583703087) (lf 7822320292945868685340) (lf 7583703087) (lf 7583703087)) (node (lf 6510272597) (lf 9372081028500401651824) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011731837104) (lf 96767761055776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 7822257249148155150376) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1112511165563125808) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 140750776959046) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 963877535123947578) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238511067168) (lf 1144031961552699436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 134155788370084) (lf 6493992581253686394892) (lf 134155788370084) (lf 134155788370084)) (lf 70926620958785))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 7822131141761518780444) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 8855473093253559795784) (lf 7449731143) (lf 7449731143)) (node (lf 1080994218402152652) (lf 96766955749396) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283283) (lf 3260781) (lf 117110136283283) (lf 117110136283283)) (node (lf 131953275027624) (lf 8855446047466539712540) (lf 131953275027624) (lf 131953275027624)) (node (lf 8120967193) (lf 98415686778892) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 1062937480238268448) (lf 1859795) (lf 1859795))) (node (node (lf 10805813403) (lf 1080971123556745246) (lf 10805813403) (lf 10805813403)) (node (lf 1414197357364863026) (lf 8855392010868080934952) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 122610245099679) (lf 14765416540) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249050875) (lf 140753461313646) (lf 17249050875) (lf 17249050875))) (node (node (lf 106113677910169) (lf 1008916280780783688) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559265) (lf 9150422825756193669166) (lf 17248559265) (lf 17248559265)) (node (lf 1108016365720617126) (lf 1062926485121695756) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 141303956119745))) (node (node (node (lf 13423149208) (lf 3227973) (lf 13423149208) (lf 13423149208)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 9298194957620464107604) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 9445723839029763080212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 3473785) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530132) (lf 9372080982320913285148) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967087323) (lf 98416626008090) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 11811717168) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117288054694580748428) (lf 107214463729708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953493661) (lf 9150666016837537234984) (lf 12953493661) (lf 12953493661)) (node (lf 6510321697) (lf 1112518865097424988) (lf 6510321697) (lf 6510321697)) (lf 115457138711704186634747966)) (node (node (lf 10699552943005363372067) (lf 1026938375871692886) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 97926681115941660810297348) (lf 9298276001523035996206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 8117234003248553295886) (lf 66527500738601) (lf 66527500738601)) (lf 3178765))) (node (node (node (lf 81605370723245044522893318) (lf 3408215) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 8264925057125391384604) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364884) (lf 9150621011627589025888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946225) (lf 122056126218266) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828750302635278484) (lf 878287699444989976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023609) (lf 9298194927933650157598) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715726983244) (lf 1112485875990003748) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023655) (lf 14898937924) (lf 2023655) (lf 2023655))) (node (node (lf 88521357582479) (lf 1026927929101942830) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 1116998268757737516) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 9445399575458545303564) (lf 15369789603) (lf 15369789603)) (lf 70927023841377)) (node (node (lf 99517145063587) (lf 1135032463510175844) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 7822320312737077985344) (lf 7047028805) (lf 7047028805)) (node (lf 13355992209000642732130) (lf 990869989521653774) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 7896161310237346398232) (lf 15503581351) (lf 15503581351)) (node (lf 6241755205) (lf 9150539933640156676168) (lf 6241755205) (lf 6241755205)) (node (lf 110016382146554406048989228) (lf 693635713455046676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 8855337961075482624028) (lf 4362477613) (lf 4362477613)) (node (lf 6510272585) (lf 1112473779751305228) (lf 6510272585) (lf 6510272585)) (node (lf 1007715) (lf 10737975328) (lf 1007715) (lf 1007715))) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 8265006128515753967656) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 135802974158916) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 129757136912476) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 900827140743299136) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 1117015860944044076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029942616163) (lf 738667311682322444) (lf 61029942616163) (lf 61029942616163)) (lf 116061638510494949099438144))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 8855148809891132719132) (lf 12416524453) (lf 12416524453)) (node (lf 7449731087) (lf 8265105231896812109908) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 990873288056537108) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035423890) (lf 3285391) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 12691900401952093700120) (lf 9529876494) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2007157) (lf 11006410788) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 878300894658461736) (lf 10537361549) (lf 10537361549)) (node (lf 16845889723) (lf 8265105207707556298792) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161194654) (lf 852019) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224719069)) (node (node (lf 123705863938201) (lf 1117002671837872200) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 8412616113201252728878) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498697) (lf 9396092940) (lf 57731273498697) (lf 57731273498697)) (lf 9482770506747171569856))) (node (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 783712100156801052) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 87971265249306) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1026907583170314270) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 1112511164086730778) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 1153018270220582960) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 125357412614188) (lf 52229017165839) (lf 52229017165839)) (node (lf 105565599989916) (lf 864786790262095916) (lf 105565599989916) (lf 105565599989916)) (node (lf 123710025212065) (lf 78074720927756) (lf 123710025212065) (lf 123710025212065)) (lf 141304358887615)) (node (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 7822320309438543102010) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 8117288046444081840142) (lf 62129453998121) (lf 62129453998121)) (lf 3326221))) (node (node (node (lf 927837191354310790) (lf 3227993) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452239) (lf 9297942725255005323292) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 9298276029010826690656) (lf 1761367) (lf 1761367)) (node (lf 70926084186217) (lf 140747824168986) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85232590831888008332066826) (lf 954870333587488792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 954855485616783400) (lf 1564839) (lf 1564839)) (node (lf 105181121531399715324264476) (lf 12013830180) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8658034793) (lf 17180917828) (lf 8658034793) (lf 8658034793))) (node (node (lf 122608365609119) (lf 878307492533633076) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 1008916274136809516) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069)) (lf 70927023808577)) (node (node (lf 98967322140834) (lf 1135033563021803622) (lf 98967322140834) (lf 98967322140834)) (node (lf 876623) (lf 8855392024062220468288) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 120955809267726) (lf 1941739) (lf 1941739)) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 1679555) (lf 8855464081656258527296) (lf 1679555) (lf 1679555)) (node (lf 2056427) (lf 140747018862606) (lf 2056427) (lf 2056427))) (node (node (lf 149536802865166) (lf 3277149) (lf 149536802865166) (lf 149536802865166)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 6493992592248802672672) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102815008792731) (lf 1116999920173121560) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 6862972514117985091624) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 98418102403120) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 140746079141956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 1035935128759353396) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1026937269984591916) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 6493974566855176880140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889590881))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 9150548914451132366872) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315496973) (lf 8855401035659521736776) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 87970862596116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191848) (lf 8855392004271011168284) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885273) (lf 891811141905858572) (lf 8120885273) (lf 8120885273)) (node (lf 2007251) (lf 122056528871456) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521685) (lf 1135014318951071772) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526425) (lf 8486403086197690269736) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 16576741444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 130856782774366) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 1117018059967332396) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 8117360102938608271372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358904001))) (node (node (node (lf 13490135175) (lf 3408193) (lf 13490135175) (lf 13490135175)) (node (lf 15704998062) (lf 6862945485923151052828) (lf 15704998062) (lf 15704998062)) (node (lf 14966972559) (lf 8855446078252865290324) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 122055723565076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 9150620974244193681436) (lf 1482931) (lf 1482931)) (node (lf 6241869907) (lf 1112485874916261908) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 122056797306916) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682645) (lf 1008913530189774888) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845856923) (lf 9298167911833444024360) (lf 16845856923) (lf 16845856923)) (node (lf 6510338141) (lf 16577822828) (lf 6510338141) (lf 6510338141)) (lf 139104664527069)) (node (node (lf 8265006124671624773784) (lf 1026937276360065108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 8707854071681992327180) (lf 66527500755017) (lf 66527500755017)) (lf 3195139))) (node (node (node (lf 1671309) (lf 3342663) (lf 1671309) (lf 1671309)) (node (lf 11879702671) (lf 1026906483658686492) (lf 11879702671) (lf 11879702671)) (node (lf 5704818709) (lf 9150611998930776129622) (lf 5704818709) (lf 5704818709)) (node (lf 8855513644349823500462) (lf 96767358402586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214797333) (lf 3539325) (lf 2214797333) (lf 2214797333)) (node (lf 516153) (lf 8412670147600688250910) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 12013797408) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 129754184122416) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030431759) (lf 139651063988268) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551351476380) (lf 1135002771930857516) (lf 138551351476380) (lf 138551351476380)) (node (lf 1153045214564941984) (lf 6051198665889813790732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881521099734106302)) (node (node (lf 29140078370853) (lf 1117015865977405536) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 8855392020763685584954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 8117306060842591354894) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440913)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 7822122132363240767512) (lf 11342766243) (lf 11342766243)) (node (lf 1794255) (lf 9372026958916594040896) (lf 1794255) (lf 1794255)) (node (lf 68726792478765) (lf 1071934784022577166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 8265006121918684200988) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 9298276032309361573990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753663541484) (lf 738678306798600224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 981871590655615122) (lf 878297595318222876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639465) (lf 9150368779262130241576) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 11812134960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615707) (lf 13288407110) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140627843104918) (lf 1144021519816441908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 1144030862041055276) (lf 17114325151) (lf 17114325151)) (node (lf 134156258156770) (lf 720652913172807692) (lf 134156258156770) (lf 134156258156770)) (lf 70926889394241))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 10920940896786848227366) (lf 8855464059666025971736) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 129757137707148) (lf 8486529204579442917448) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 738671707312914452) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607913) (lf 8855401011470265925660) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120868889) (lf 16577036300) (lf 8120868889) (lf 8120868889)) (node (lf 2023603) (lf 140748226822176) (lf 2023603) (lf 2023603))) (node (node (lf 10478164982626875818004) (lf 900827138461597726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711622809) (lf 8265096200508301541416) (lf 16711622809) (lf 16711622809)) (node (lf 123710025097375) (lf 13289021510) (lf 123710025097375) (lf 123710025097375)) (node (lf 14020102025499227619436) (lf 17180917864) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6509830169) (lf 1144021520621748288) (lf 6509830169) (lf 6509830169)) (node (lf 17248559289) (lf 1135043453861691436) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846534) (lf 9395798028) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 141304224751809))) (node (node (node (lf 13423018118) (lf 3547567) (lf 13423018118) (lf 13423018118)) (node (lf 59926672416805) (lf 8264898035527627112476) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 9298185950421209350228) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 140747421515796) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 8255168603) (lf 12013699092) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 140748495257636) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537312397) (lf 1116999921246863400) (lf 10537312397) (lf 10537312397)) (node (lf 12550840477) (lf 8855473075661373751336) (lf 12550840477) (lf 12550840477)) (node (lf 6510338081) (lf 17180917811) (lf 6510338081) (lf 6510338081)) (lf 9445872513900345131228)) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 9150666020136072118318) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 62129454227529) (lf 1152998479011577868) (lf 62129454227529) (lf 62129454227529)) (lf 3514795))) (node (node (node (lf 2080497671) (lf 3260747) (lf 2080497671) (lf 2080497671)) (node (lf 105015240155279) (lf 1134992876326191132) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206549) (lf 8855464099248444571744) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 84669375217690) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (node (lf 1564857) (lf 8855446048566051340318) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 1112511164489383968) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 1071953475720249392) (lf 974935) (lf 974935))) (node (node (lf 88521357615247) (lf 954870335063883822) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 1008911876090232876) (lf 4362592287) (lf 4362592287)) (node (lf 106993846205060452603936802) (lf 8117234002149041668108) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 2105473)) (node (node (lf 88255274378863047984037892) (lf 1035953271707844708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 9298239979323086733370) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 8117360104038119899150) (lf 8255283307) (lf 8255283307)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 7896107267041817853976) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 8412670170690432434248) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 693635711039127572) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8265042150715703230492) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167561) (lf 9372081032898448162936) (lf 5839167561) (lf 5839167561)) (node (lf 140753663541424) (lf 8117360113933724549152) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 8264979106917989695528) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701915) (lf 135801498042416) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114833147) (lf 990900776652734534) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 1080971125435793466) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568816) (lf 1026943867054456876) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1099008066820260004) (lf 738667309266403340) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926084087873))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 7895918118056491204636) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 9150620998433449492552) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416012) (lf 8117360107336654782484) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (node (lf 131954281685166) (lf 9150593952646429409308) (lf 131954281685166) (lf 131954281685166)) (node (lf 8120770585) (lf 135799082123276) (lf 8120770585) (lf 8120770585)) (node (lf 1859763) (lf 792723698934480932) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 1116999920575774750) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751532957909018) (lf 9150539916047970631720) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579551) (lf 16577691740) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 1153042459476688988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863954585) (lf 1026930679290298440) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9297996778346138517550) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 108861046964236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141303419248833))) (node (node (node (lf 106507) (lf 3260741) (lf 106507) (lf 106507)) (node (lf 26941189316623) (lf 9150341751067296202780) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 9445732846229017837588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 6420223629252828135454) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 10335182874) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 990888681219326000) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 107215269134380) (lf 1302559) (lf 1302559)) (node (lf 16980123829) (lf 9298239969427482083368) (lf 16980123829) (lf 16980123829)) (node (lf 70925010313249) (lf 1112519964609069148) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634616894)) (node (node (lf 11208532131) (lf 1035945575126450262) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943859833552900) (lf 9372062977818008420398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139051561) (lf 693632412504244238) (lf 57731139051561) (lf 57731139051561)) (lf 3244301))) (node (node (node (lf 95668115988614) (lf 3424599) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040452263) (lf 8412499009715336232988) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497172) (lf 9150666047623862812768) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084202601) (lf 10335617050) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 9298239963929923944478) (lf 1564851) (lf 1564851)) (node (lf 105180088500219139439820828) (lf 135800692441124) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023639) (lf 852036) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326807) (lf 1116999921649516590) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 1135012667535654956) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 5903651734897633214476) (lf 15772475619) (lf 15772475619)) (lf 70927023841345)) (node (node (lf 125905424130211) (lf 1144039662764933220) (lf 125905424130211) (lf 125905424130211)) (node (lf 1646790) (lf 8855337980866691924032) (lf 1646790) (lf 1646790)) (node (lf 16040960235) (lf 78072305451022) (lf 16040960235) (lf 16040960235)) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 8265096191712208519192) (lf 15503515783) (lf 15503515783)) (node (lf 7315497029) (lf 9371900862525073948744) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630434348) (lf 9445426601454356086804) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 9150485866255372320796) (lf 7583703085) (lf 7583703085)) (node (lf 8120967255) (lf 1112477078286237708) (lf 8120967255) (lf 8120967255)) (node (lf 111830139851395718072385586) (lf 87967910101024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 9150449844055423057960) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 1466436) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816731) (lf 130856648556636) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 954870336271843392) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664302850080) (lf 1135030259721961516) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 57731273482311) (lf 8707601870102859120652) (lf 57731273482311) (lf 57731273482311)) (lf 141304359002353))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 9150296715071022415900) (lf 12416589993) (lf 12416589993)) (node (lf 14966972615) (lf 8855401042256591503444) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574823) (lf 81370840334356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954848893111279762) (lf 3309935) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 434227) (lf 8855464061865049227292) (lf 434227) (lf 434227)) (node (lf 12691900407449786056728) (lf 12013649934) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8389599349) (lf 990882084149559332) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1532059) (lf 9150548923247225389096) (lf 1532059) (lf 1532059)) (node (lf 9371954918371161129118) (lf 1466472) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17249050869)) (node (node (lf 123708011454621) (lf 1135017070347386952) (lf 123708011454621) (lf 123708011454621)) (node (lf 565315) (lf 8265096203806836424750) (lf 565315) (lf 565315)) (node (lf 57731273498665) (lf 129751768203276) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506746634698944))) (node (node (node (lf 3020136461) (lf 3211591) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943850287122137102) (lf 837755296490553372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933445) (lf 9372062998708729348180) (lf 5704933445) (lf 5704933445)) (node (lf 140203773452463) (lf 8117288053041151606810) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 12148056213) (lf 1144001175226777630) (lf 12148056213) (lf 12148056213)) (node (lf 16846151899) (lf 1112479278651703328) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870927) (lf 126456924258348) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551351525556) (lf 1008901980485435436) (lf 138551351525556) (lf 138551351525556)) (node (lf 141302345490593) (lf 8117206980551277395980) (lf 141302345490593) (lf 141302345490593)) (lf 141304358756543)) (node (node (lf 15235080355) (lf 1144031966183538774) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 9298059835337991585850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 720654012684435470) (lf 66527500509225) (lf 66527500509225)) (lf 3162383))) (node (node (node (lf 2214715405) (lf 3277145) (lf 2214715405) (lf 2214715405)) (node (lf 131403384938639) (lf 7822230220953321111580) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054867) (lf 9372063005305799114848) (lf 6376054867) (lf 6376054867)) (node (lf 62129722695729) (lf 990876587396923418) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85232590957989897477251082) (lf 1008913529116033048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 1008898681950535720) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 16577232932) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121032761) (lf 120953259130948) (lf 8121032761) (lf 8121032761))) (node (node (lf 87421577519247) (lf 900827139937992756) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 1026930672914726956) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971973) (lf 8117261023746805940236) (lf 59930430971973) (lf 59930430971973)) (lf 70927023743073)) (node (node (lf 125355601207458) (lf 1144040762276560998) (lf 125355601207458) (lf 125355601207458)) (node (lf 876611) (lf 8855446067257749012544) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 122055320911886) (lf 16040943843) (lf 16040943843)) (lf 3293467))))) (node (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 1794253) (lf 9150611986836148224064) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 8707854072781503954958) (lf 1941613) (lf 1941613))) (node (node (lf 149536802865164) (lf 3293533) (lf 149536802865164) (lf 149536802865164)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976533143) (lf 9372063007504822370404) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107185) (lf 738678304382681120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102814874558611) (lf 1135014318682636312) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361316282518) (lf 7822203205952626606120) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 135801497747504) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905708437688) (lf 1153051255569743940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122608365592719) (lf 1080971125033140276) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 1035944469373550636) (lf 17114325179) (lf 17114325179)) (node (lf 107598678058756990325784612) (lf 720652910756888588) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70926889590849))) (node (node (node (lf 2483200005) (lf 3506485) (lf 2483200005) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 8412724187497681911832) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906611405) (lf 9150548940839411433544) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 8117288049742616723476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980732527781374738436) (lf 3228009) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 9150539909450900865052) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967253) (lf 9395658764) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 10738270240) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 1144021518205829148) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 8855337967672552390696) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 129754385449028) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889607277) (lf 140752387571806) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4362346525) (lf 1080971125838446656) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744801) (lf 1135033558256893996) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563297027211302) (lf 8191147079233580695564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304358772929))) (node (node (node (lf 13490266247) (lf 3440961) (lf 13490266247) (lf 13490266247)) (node (lf 15704998050) (lf 7084306414808068325404) (lf 15704998050) (lf 15704998050)) (node (lf 16040714383) (lf 9150593983432754987092) (lf 16040714383) (lf 16040714383)) (node (lf 110620845065368920025317422) (lf 9932963860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 3539315) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 9298194926834138529820) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 98416223354900) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 11006705700) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805813389) (lf 1026927928699289640) (lf 10805813389) (lf 10805813389)) (node (lf 12953542837) (lf 8486529186987256873000) (lf 12953542837) (lf 12953542837)) (node (lf 70925010329693) (lf 15972810803) (lf 70925010329693) (lf 70925010329693)) (lf 16980549869)) (node (node (lf 1008911880453079196) (lf 1035944475614822484) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 9445723834631716569100) (lf 66527500754985) (lf 66527500754985)) (lf 3227907))) (node (node (node (lf 13691486349) (lf 3162443) (lf 13691486349) (lf 13691486349)) (node (lf 16040468655) (lf 1035913683047645212) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 9150621006130030886998) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 8117360110635189665818) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466983) (lf 8855392005370522796062) (lf 466983) (lf 466983)) (node (lf 68725718605909) (lf 10738393120) (lf 68725718605909) (lf 68725718605909)) (node (lf 991351) (lf 130853695766576) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550798358) (lf 878300895061114926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 954865381221548076) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 6493920523659648335884) (lf 140752589668512) (lf 140752589668512)) (lf 9445881521099733975230)) (node (node (lf 55528357437477) (lf 1135030264486920288) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 9150539925943575281722) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 738668411193950222) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490065)))) (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 8855139800492854706200) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 9298276011418640646208) (lf 1925327) (lf 1925327)) (node (lf 68727060930661) (lf 1152999578523205646) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 8412580074508629049372) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553853078) (lf 9298276037806919712880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153054011731837104) (lf 8707601881097975398432) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 9297942731852075089960) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 16577331248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615675) (lf 129755660517446) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 878307492936286266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 1008923970718318636) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 8707583855704349605900) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926621089889))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786848227364) (lf 9150611964845915668504) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1695823) (lf 8855464086054305038408) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 90169885884436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 9371909845535072895004) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120967241) (lf 1112510063635562508) (lf 8120967241) (lf 8120967241)) (node (lf 2056419) (lf 990879885931806752) (lf 2056419) (lf 2056419))) (node (node (lf 10478164982626875817996) (lf 954870333990141982) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9150449853405299277976) (lf 8412670153098246389800) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 16577511494) (lf 140202833862815) (lf 140202833862815)) (node (lf 14020088513050675347548) (lf 130857722298476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092321) (lf 954873085252239432) (lf 6510092321) (lf 6510092321)) (node (lf 12953460897) (lf 1144050653250650156) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720846502) (lf 990868890010025996) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141304224686305))) (node (node (node (lf 13423149190) (lf 3178821) (lf 13423149190) (lf 13423149190)) (node (lf 59926672416781) (lf 8412471988117571960860) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 8855473099850629562452) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 990873288862040084) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 9298275991627431346204) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087579) (lf 16577101844) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 8707854084876131860516) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572181645) (lf 1135014319756378152) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980074677) (lf 9150620980841263448104) (lf 16980074677) (lf 16980074677)) (node (lf 70925010329633) (lf 17181335680) (lf 70925010329633) (lf 70925010329633)) (lf 2089087)) (node (node (lf 2617548835) (lf 1144030866671910996) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 9298239972726016966702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227497) (lf 666610814739972110) (lf 62129454227497) (lf 62129454227497)) (lf 3547567))) (node (node (node (lf 3154239495) (lf 3342667) (lf 3154239495) (lf 3154239495)) (node (lf 131404458762415) (lf 1144000075715149852) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283858) (lf 9150612004428334268512) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946281) (lf 108861986488346) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 1515687) (lf 9150593953745941037086) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 135800424300576) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 13288128580) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282395) (lf 963877534318641198) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 1026926274868150316) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 666609717644263436) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 88255274414891845003001860) (lf 1080989267981631588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 9298276008120105762874) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960547) (lf 792711606722494478) (lf 7449960547) (lf 7449960547)) (lf 3326229)))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 8265042148516679974936) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173398220994) (lf 8486457146985404858440) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110016824881924623630630988) (lf 84672327663636) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 8412616103305648078876) (lf 3288703017) (lf 3288703017)) (node (lf 8120885333) (lf 2023475) (lf 8120885333) (lf 8120885333)) (node (lf 140753663525040) (lf 792721502327144480) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143888236565) (lf 954870333855924252) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639529) (lf 9297996775047603634216) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 1112518862144634928) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 122060555403356) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022470681) (lf 1116999922454822970) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 1035951066443415596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134156258156708) (lf 90169349013516) (lf 134156258156708) (lf 134156258156708)) (lf 116061638510497148659695712))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 8264852999531353325596) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 9150666034429723279432) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598604) (lf 891794094777991188) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 9298167905236374257692) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12691900407449786155080) (lf 1112518859728715788) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1728691) (lf 96768029491236) (lf 1728691) (lf 1728691))) (node (node (lf 10537361557) (lf 1144021518340046878) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 9298113868637915480104) (lf 1564859) (lf 1564859)) (node (lf 9371954918371161194702) (lf 14898937907) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980599021)) (node (node (lf 123708011454623) (lf 1035937878545055816) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 7822284274044454305838) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243941) (lf 120955675049996) (lf 62129454243941) (lf 62129454243941)) (lf 9482770506747171700960))) (node (node (node (lf 122891) (lf 3293509) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 9297915703657241051164) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569875) (lf 9298239993616737894484) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735727) (lf 1153002877058088980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 12416622757) (lf 963857187447603230) (lf 12416622757) (lf 12416622757)) (node (lf 16846135515) (lf 12013748250) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 96764003123248) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 109964249595948) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123805) (lf 9298275998224501112872) (lf 16980123805) (lf 16980123805)) (node (lf 8657838113) (lf 135804585050206) (lf 8657838113) (lf 8657838113)) (lf 141304358985967)) (node (node (lf 1351843) (lf 1080981571400237142) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 84671925010446) (lf 66528037642313) (lf 66528037642313)) (lf 3260685))) (node (node (node (lf 113260302033030) (lf 3178841) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819226767) (lf 8855220867485170778140) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364884) (lf 9298240000213807661152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913457) (lf 129752707727386) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437673631771) (lf 878304192119652376) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 9372026940224896368670) (lf 1466535) (lf 1466535)) (node (lf 105181121531399715726917660) (lf 1112497970618089508) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2039929) (lf 15838576708) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 1135014320159031342) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 1144019866924613676) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 6493947545257412608012) (lf 15504007331) (lf 15504007331)) (lf 70927023808625)) (node (node (lf 125906229436579) (lf 1080990367493259366) (lf 125906229436579) (lf 125906229436579)) (node (lf 745549) (lf 8265096213702441074752) (lf 745549) (lf 745549)) (node (lf 15906726115) (lf 1062927584633323534) (lf 15906726115) (lf 15906726115)) (lf 3195163)))) (node (node (node (node (lf 106663500726406) (lf 3375413) (lf 106663500726406) (lf 106663500726406)) (node (lf 8486285992611741450374) (lf 8412670144302153367576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167947789) (lf 8265105225299742343240) (lf 5167947789) (lf 5167947789)) (node (lf 110016824868412175078228012) (lf 6051252713483388846100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477609) (lf 9298059818845317169180) (lf 4362477609) (lf 4362477609)) (node (lf 6510272537) (lf 1112479277309526028) (lf 6510272537) (lf 6510272537)) (node (lf 2023669) (lf 1062937480237973536) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 1035935127148740636) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 9371810772940340330536) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 2023492) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 140752253354076) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793625) (lf 963877535526600768) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575601) (lf 1144037459110920236) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 792710504794947596) (lf 61029942616135) (lf 61029942616135)) (lf 141304359002337))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173604) (lf 9371657643955939688476) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714439) (lf 9150548947436481200212) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 108861583835156) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 483379) (lf 9150611967044938924060) (lf 483379) (lf 483379)) (node (lf 12691900407449651839000) (lf 16577052686) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 8121131109) (lf 1062939679261229092) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 900827139132686376) (lf 14832345243) (lf 14832345243)) (node (lf 2056379) (lf 8412724196293774934056) (lf 2056379) (lf 2056379)) (node (lf 9371954918370892693662) (lf 974952) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 1144024269602144328) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8855392014166615818286) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 130851279847436) (lf 66528037642343) (lf 66528037642343)) (lf 9482770504547611443392))) (node (node (node (lf 81000834017453136196747268) (lf 3227975) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328850567594819598) (lf 900805692213264412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 9372081013107238862932) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773255855) (lf 720660609754202138) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154597) (lf 9297942726354516951070) (lf 16443154597) (lf 16443154597)) (node (lf 14967070875) (lf 1112485875721568288) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 120958090969136) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 131954482479148) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671697354908) (lf 1026916379263352876) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 141302345474209) (lf 639588119879991308) (lf 141302345474209) (lf 141302345474209)) (lf 140204578824415)) (node (node (lf 1859747) (lf 1026943873429831776) (lf 1859747) (lf 1859747)) (node (lf 98531217785703672605851654) (lf 7896161328929044070458) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 6493992582353198022670) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211535))) (node (node (node (lf 3288457229) (lf 3178845) (lf 3288457229) (lf 3288457229)) (node (lf 131404458745999) (lf 7379535384781250838556) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054855) (lf 9372081019704308629600) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186161) (lf 8707854079378573721626) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590957988797898440714) (lf 1026927927625547800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 1026913080728453160) (lf 2023615) (lf 2023615)) (node (lf 123709890928845) (lf 1112510065246175268) (lf 123709890928845) (lf 123709890928845)) (node (lf 113643749955258445950943288) (lf 1062970465587003460) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606218076311) (lf 954870335466537012) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 1117002666804314156) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971941) (lf 693631315408535564) (lf 59930430971941) (lf 59930430971941)) (lf 70927023743041)) (node (node (lf 1026919682362613922) (lf 1117024662070427760) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 9530310670) (lf 16846282987) (lf 16846282987)) (lf 3326235))))))
set_option maxRecDepth 524288 in
private def p31006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224645d88909fb3015408e808d1fb2017a846c5ab043d422e16d80baa11310fc20b506989ae41a2843c1d7003d42162b9801ea10703c411e804aa10311fc20083dd10d2236442e507f84d20c1a45ec893117941f63a8864884e3111c1385079806641e283dc2391ff541e601a8306a0ef17ac32450758b3e177a839c3d120e322c430d506f8c023d761338242905b0ba434e8f5d105941b601d827d00f141ae0be8306a0d3135435c503da07a10c42198f24a0cf0554808483585d2213441a47f791b21fda832c019017d418e1e38416a0c326844d687791351221644288bb10a9417e0b6901496b31c743b34b5796ae2d143bc8b58a0bb09dc183505b8062012a59ec6ef167941660eb8246891b1bd42465057864a012a82ac23b01de012a461c8c30d39414e3008666a0a300540fe504f802a07ea826c01300ed201e44b8806a097020c6df50499ab6020c6ec50478aa613d27f7c0cf1fdd403e0c1900ea08b03840e447eb91921faa3fac7f511ae213a43ac8d110e9410e30290418c061ae27f2c4d31fc940fe018804e9fab17f420b45ff8dea3f522fec5ff0bfa1ae281ecf11086e3c2a81dcdb500fe37e281cc01b082d40de26f810e9ffb15747fe50358ec214f2819c0f10476014a818c7590ccd40be1e486b8a05b180420b502b806201e2814c54709ed409e0778306a04b03b4026502383ae07ea3edc8410fb54086018901f84f601e2440c8d911014076269853ca037134c3ac85590a79406613d90178c023e8280ac0911f31404e3008248a02300c403b500f8122137c0864f8f88523e3a806c6f50de21502805c4070806402637a86f10a6d401e204827303b6090a802c2f70d6a16ba454c8a907a1400e0a581ca84e309c403c5001811202f23fdc8bb0ff53ffe34486669ffb1d6429e47338e661cf435c4ffb83ae07f21dbc14301790e9e1d383b7060d3fe62028ff785960b2400f4f4f9e9e18727fac7c10cae1eea40ec89310393fce3ac87b69fe33fc478f85451e4d3fc62a585511e2d3dbe2138f6e9fdf013c026832901e53fb60b98177060d22d6212802100be3d3c30d453f912622d229dc53f081a14ea7f5c0d7091520ae378838710551d9e37887669fd31c2c37487710c821d4a74acd8502423a527f3c2f105da064a7f2c55b0a1921be437840090f31bbc43c47098dde1c22457c8d9115d3ed67da82d28e0b0cb43824fe387021e941dd4335857e03dc19a4fe1857e0cd2473c8e911cd1c0e377832b0e053f7e267815f01f53f7617e83ba90a323644284fdb90b622b27ecc0fb1faf3d443e94fd5889a12327e9c7db10822162425c84b109a2392411c8d110453f4605182d2906f23a441b4e1582423852109c2130b613f3e7118d69023238527e6c6ef0e053f2e37787049f931b64313874c9f8f1bbc195870490530dac1c947cf8f9e20a2169c2bd05a53f1637887150ec53ede3798fb69f873ef41164811918220427e0c847119f23444674fbf80e209727dec8111182234a0c7c8211199062e0c582fd031d3eee08f8d749d5f1f3c4254dc39cfa370c08c8eae8fe323443f8489f9182227a7dcc6ef0dae0c843814fb78ade16c27dac8451043237c410482b8e3e1d9a3e8c7d110560ba245fc8c1117d384e0938e129f671c5435c4fb18dc20b8a7d7c0df060d1fce09081191c4d1f363e687f29f5b0b1c378871f0d710b8e16282e29f570dc47d4c70f06653e9e38a87649f4b17ec7d04fa3828a072a7d0c1d704853e7e0538f9d90aa1fb645d87ec9f37113423a4f9989b204327cbc6f501a611342454f958dde1b4c7c04b3b8dde3e5258fc6ef1675165e37982170aee16ba2c8c5910d46165a58ecb1f16361de458e4f9586561b543834f93980631e43c88c7c99233024647877519213e46048810c9f1f05240314f8d8dbe1632454c8570bc21f263e488a89f1710ac03248b19162214e4648852829f10a40a7806290f30c9c384481990a2236443c425d84ba0ba440c88d1105d0f961e283e48c9f1bbc19587088a6315f433d8c8488f31bd4327841708a614c438e848b05fa1d9a238c4710d4a11e27c4c6a10d6211ba40dc8c110353e1e16580d51e953e1610985b29f030cac3834a219f022884512849314553e0e05b8474967b0cb43844b3b865a1c1a595cb2b167a2d0c2498b3496572cac59d849716592cae24e84a716553e0650d8a23092e287250dc49d094e286a7bfc6d30e013df603b8079009e013406d838906523d2a7bdc3bd0fa6213c1e7845b00be0454287466584ce19927bcc41d0afa186a7bbc4f71eeb1f5c7b9c8bb11093dc61de841d0b0600ac1e84f6f8bf6105a7b6c0ed01753dae42b880b9126202a7b4c4db0d713d9e19c816f02153d9626f84168e0b1b443824f638056088c2c081ec9ec3099403c4f5f865208fa7aec8df1185216e46b885a9eb700540274f598ce6186a7abc2e9103e23a44154f558472013a7a6c38d0e2a3d323eec8d70fb93d4e07583069ea3235c3fa47df8fee23643ef4f4f916a224c3ec4333857e0cca7a6c6f10a5e1e7c3b34f4b8de6084c1834f4983ea007a32ec6f10cba3d1e10d85b49e8b3d1464485cf169d3d162db85bd16a53d0e2db85bb186d3d0610985ae9e7f0c2c15e81eb05a13cf6069848a9e771bac3768c6697670da41b58bb29e7300fc1f44f3786160e522d2c56b0b49) (ReplayFast.packedGroup 6 0x109c319517f8fb6017a8bec30722f703bc82d4f598bd63d627b0c0311ec120661e78819097142a626491670a923d448545179886e20ba447c119099e0564291888d111e1fdc42f80fb000a0f7283fc07720fe01e28bbc46522b23e741e7512da25a017a8bac7ef111109f613e827f060d45ce23585f8a0bb09cc82e507f871241fa8b8c0311ea945be0aa8076a1c31524870516d82720244088516b890611628b4c1f7003d459e0ac9165899e03ea8b1c59707d141ae01c803b060d3f662198fd883030604835516181de41e28afc1db060d457604480a6a2a7118c8a9515b890a11628a6c3c5229945662329152a2af01041835155811a029a8a9c0e5014d1d16213874508da143a7b2c5f51ec945461218247041e453e1c18280a29b17d4844514b8856019a8a4c037009d451e3f587f8a28b00c4026514382be23028a0c47f07b544fe1f8847f0b3e308a89ec323047d44ee1308242a27302ec37180bca26f05e42229010a26b11fc859911f07b544ce22390051fda4042898c8c707e944be2af850c87b710cc2cf83daa25b3f4c1e845f98bf217dc35c5115884e4452895c1e5149544a6046811d114d449e0ef8592a24b286c07088c52247006404481fb22430b34055511f90be220a88ec7c90bcd446e23f83dca233174452a511784f6092288ac6330c6e1cfc34a51138b5e1acc24550d78866435a888c01903f9443e2fd8242a21b138435c510b84f63e92831c7450e6a41a483186b8a21305b485050bd823a42f287dc41b21f519561f2865507c5441e2208078a20b11941e7510387de43f280fc447203d4406464804aa1ff1cfc31750fd8b020f4287dc467079d43e63e087bf0e2a1daa87bc38721eb1c7c3b550f38ade16ba878c403081e18ca877c07700720c1a876c44d091543ae2fa86870c6510063fd8400a1d315ec31950e7811203fa872c2651f49438e26480fea1c3130c27a4f5381e23d4a86fc48701bd42ce26190b2a1bb02b40f187c2a1b743641e750d78b020fbc86b50d990b6213a86bc3d10b3e213c42d83dea1ab1bec62350d3839a091a868c2531f49433e29190cd91222182865c1df0d7143262f281e70bbd431e269843d1edd42e685c90c2a18b1d6429b5021888e4082861c08d023e03ea860c307217f035406c801ea17b023407d50bb88ea143a306c4210e5619fc31046098c1213e2305c46700521084306860b09f2221484950b98fea424a85bc013009942d642784c9105d3d962218f64a167151427a47df8fbe01ca858c037003d42be19882468f8f090c12281cd06621f1c3fc80fe90d721ac44150ad839242ae07080a6a15321fc27a50a7a0f2012a852c0ad03c61f2a851c3b9038142860988f90a13f098c183509d87d6013a84dc3971072211284cc461079d425e26480fc907f20fc47750958252008402f48d18262234245dc4df1175424e23383d4a0e7002c0f6505f8eb21ef281ac0eb1191406e45e8646801b3d4426480fb001a20ba7fec4c91fbf023407f4fd98b3e0f7a7c1c3df0c8e22f44314f7d806e286a7bdc68d1e8708e415c4f3781da286e11c804a8d3b1a74478c83f066523a6076804a91bf133c46048dd887e0f8a46cc40f0485235e220803d00f5234604880bc83a7074c40446498bd6095c32448c9846a08f418348c7888200f403b48c5806e0f1484348c3883e3dea454c3bd115119560188f7c88f3195423c48b580aa22d2460c0211fb122ee2218ffc9157110c81a48a780b23f7a3f9c11d0fe5226e3718f828eab12cc50d45a58dd616922d3c6eb0b4d0f3e1de83ce87a70ef41e943d5877a0f521e6c3bd07990f461de83d089031bb424046ff8dce1bfa374c6e90ea91d4e37487528203016408040f980b203e207fc05901fd03f602c80fc87b70efc1ed43df877e0f7a44cc5b91e8503ee02c80fa85a30af416842d5857a0b52039c05700e50f761df83dc912f0da479b405f80aa017a433c13120bd2136221901a907f213441f4813909a204a420c8d110cd1f1646887c48f9721043e5480d908220323ffc8410ffd1fbe42087ee8fc321043f0483191b220c2008c8d90021200644b88008fcf225c3f341d39182074a449c8c11135222e46f88c290fb237c46e483991be20e240ac8e91029200e474880290f7224c4784871917621f23e3c8c90f8d21b646488a690d7232443d485f9192217a2b6c8d70ad9112e46b844a905f235c41747c391ae1f0a434c8d711151a76463869c90cf231434e45f3915617ca2b6c8990ad9112e438844a880321b4200483390d61002418c869080120be433840085d320cc174480990620ba23e2c82f05d1074e40481d280231f1400847cb8f9600423e3c7c700211f0e3e18010a0db107483947058dde1c127f4c3791fd1084e37982129fd711547f54fa78de23e9a7bfc6ef1efd3e063778f809f0b1bcc7c243e9878a0fa279cc3c51e711d8e37887628ed71bc43b547658de21d9222cc3c708b11c1e37787068e031bbc38047698de21da204dc2cb013516c637985b09e8f1bcc7a345b58de616d22d6c6f30b593cfe3668f3e9e831bcc7a045af8de616ba2d9c6f30b650f9e1e283e687c70f141f14579879215e279ec6f51e79122637a848889231bd4248448b8dea122a247c6f5091d4016223906c8d5b1ab480250918f523f1a79dc6e71e75423e01e84411ec1)) (q (ReplayFast.packedGroup 6 0x1a2c961c7410c694b063a58634a57f109402f52bd90a620ca95dc3c5078e490a06cc389009a013c06c8fef01de083c18352b98daa2c7a95bc21b05011d763ae817b0a794ad659e864f00a522563f08894a567193c59e804aa5630fd402652af85ae08ec0fd52ad89b2476a955c7490d714a8e26c813f25454aa6183905d066e0902953c4db0a6d477609b91dca54b2c7c0e552a3867a043a033c13b23ca019a2fec6b90bfa0f248de52a1882619aa873c33121cd4a7e0aa847b0a454a7622680bea53700bc7ec52998812091a94bc26b1ea54a56209801ea5270e1418350a1812242842708f99252344e423780bca51f00542cb83e4a51b00dc1f2528b8ade16b26fbc07d1bed4a2662381bb154d4a1e120801902214a16070854303914a0e07081c0a50300c411e82351fda01d2801c3af200549fe04a816b021949f616e81faa01f04dc807527b82860ecc1b25279846607540fd5277811e03a405f52758bf64992939c58b0b121ae22f2c6f71f7217942ef82210af6080a938c1b1118d49be1d983af0d2946de20391b6a4db0cf4122503989c60d0481c519f80ca100c8cf526b83fa080c0ec82df0d7149a6264811b01f5499e20f8025079d486e23d921aa4cb075c19e82468c4b109c20a86250a1d498e0eb8240a4c30f3c44284f2a4bf215c29f8616a4bb036c245525b82da231a92cc0e10395495e26f84830132116290bd21700bd4956441925390a60f32928c7410c61493e2698f6ea2af00fc8ab524d819e14e2925c4d3087a14da924c43307b9491e0eb8200a1130f148445245807a11041f1524381a6123281cd0390221490623280aea40710d49015221819a026a705c151018537a628086db0e99379e297838d0ed137867058de11bce15f46f44e0ba44216042c18e0aa44337dc2bf8df49faf1b9c18c80c70f892ca69108b290b7e2c926d3c41d1b7903fe046802101fe3f5c02f4da19b4e368291fc14b06c148f60678192984f02dc613523ba38a3d4a12ec20b04b9188606880cd003d186630c83f90c4148e683c801ea46f32b403f8cbea46b09d413c8306a467052c3a1850aa463088c5a4522fa452342a916c2791ea548ae34291c0a45332a403f8cbc9ed70f446e5cf6b03e1366e06b801e98c30b240ef9068985716a41f44c278dc60b8a60fcdbd1dca28ae03f8e00944b035400f4a239b36160c6e54a198e761b7c2854a1787120e148094a15944628545128a17093a2862512c4a5093e30aa50aca23183e28542598c26944728ac6308a23095e2892630c4b509623182515c49b0942128c5155227805e10d40394f398b523ce290fc07f1be12c8e90f8b22a31f1b0c8c752258b8e2b0a911c83711b548862ec85c31869176e2e085d70bb62d3a61fc415081a288637986f10cc11d565108755187e127c24c8c46987f30fc2548c608eab12b43aa84a51875487e90f92210bb617345a55221a43e2d4c2ea8c84a43f175c2ee85d116912c8e591921f185e174c61b521f8b9e17646184b23964e2ca42e58b229b4f11fc6d34fff8eb23ffa90ec13323c9486e0aa8538a2bb03848ae52198242132407d52179eea13d290ac24704860e0c13a83068a2300bc1ef450b8a16101c28840d981b2033c0265213809a013c1078f5ea4233dcc27d520f8ea21492906c42900c93d3e2128f4f00bd482e1d782b4a41305ec0ba88c8a40f04d47cc520588fe480e01783dca403137c0b88538a3ff0aa412150c38992430a8fec5fb048d47ee23190b2a3f3051c03151f7910a13e28fac14700c147ce0a080608fff1ffc44451f18fa6017a8f7c3cf110a13d28f6c16b23ce41e488051eb82da40428f4c3f500a5479e07782d901754796204840723c70cf408891e18032091a304c60907a9477e026804f019e23228eec09123b70cf408851d9806209c231ccfb903f518c631884090c71475e329821b0b5d4756107823e842b007c7fb8215060d474e1bc8752a3a316e42d251cf8f7e1ef43688f80a39b1c543cf874ca3971c447f05107807a441a7d3c70b0ea51e763ce838b0cae3e9a8e4c6a10d4a14a424582fd0ecd471e3288768a38b1a7c3558474a387470c5948b250b722c8a8e1d1c30ba6171c61651c3986a16f461851c18bea18d28dfc7150ecd40a62619028a37b134c22184168bc3167c2f087c910c546ee38c8246a37311642fc461d905e22b430e518ba3163e428dbc4150c6543162ac90c4829305248a550c5888643128dacf7309e546ce09881711f2146c61dc82b8916f1d640aa853c901b203445b51af899220c28d6d1390d7146ae2ac850c9fab0f147ea4f63805616047b18f6b07a141b61de857d0cfa41b28d4c4df0321445e3009116a34f3dac0f651a5a08e22141e751a3a1b20f428d0c18500ed467e132806500f2102400a8242a33b111403b519b8056160c1ea5199a0220e248155197888a061c8084fd5887e3f528c9c41b23260f3a32ac441006e195209ec429027a018a8cac41b08ce43ec8c9c88521c14646395855509f5463e18886fe87ef0234014915922ee1fa41fb8f5101f51c5e28685090db61c5c35c5167811a459a8c6c71f070f0e1c3b2518b870a044287dc02921f546264348522a30f11140c190109fdf3fbc0264c258d2211fc612485f90be1fe28c2c0ef0179411e2309046a307160c7ac517b806241fc464917aa303) (ReplayFast.packedGroup 6 0x1fee16282c706c515b616582c70221111e06a80cf01750aee74581211cb105f603b817d20fd004600882bb197510be09a816d209a3e62161c23b00950aee2b68ce31a121d2c213814b1fca107c0128d3719aa133c15d88c7202234ac217840d088e4d6c287850d1a8e15ec22d85430abe0f546a6884f0ea211fc43485208577338c2b6874b084e052c7f293731a6e342466a84cf0062325c16182bb057e107c012815502e604043fd87d71186017c1258cf9263e3e92461c7f910a63d44213841f004a015402e811d199640941f588c307a2105499c4d0982961d2c21384d902da219c98d810d202202649ad86df08e915b62b68ce31a124ddc698531f83ae4abc82e4d318576107c0128d31192e335499281210ff21fec3f587d7263e017c665824b01da33e482d823b04664d040eb833726b14dde6719375826605b499a4ce3a6e6020c67153738ada34229b8c091026e0b74060510d89c644329b7c03120494cd62fd9334a6db0b74923536b880e4da620a8636a6cf1bec25f53658ac2071a9b1c48d0a814d86222807aa6bf1d2c1b0535d85ae080a9adc403081e18da9acc30721de00e4047840b003d1abe35086af0b254d5e9aa83e8a1df3fb487753558dea036c183410586ba04141b253538e8246fa9a8c5fb048e4d04893534f8696091a2b6c0110ada32ea9a6c4270e96052c7f2534b9ea6012a872c68704ce482a07cc11d01f141f621b907c8adb00c416182bf083e17ec7b0826521ca423c222807524da055469d8d2b1a6e33e466a856d099e1fd40804a258062289446453498db2164a997c0e920b54c461d782aea60b033c07952eb85ba080a971c0d7265d469e01591a6a14304c485050b9805242e28bbc02922ed223e218888e801b0164006465f9f8a197a902c6c525d5212e3c3884aa287133c8a140ff823a03fa86bc02b21ad45660149158a153046c85443f7822e0fda305c3ff0c1519263398648a3071074988510388364c120c7c311031d1d762ae875ca1bf1e0c9714b29886a48122edc5db165115b60159102807f00fc86f444b883a460a1e1c3c30ad90f061e0844aa12700a484952df86224b7a288c4350a211ba61ba86e8985710fc6154f39887e3ce26d3c41f1b4d48ce2af9232a33710748cd51cb86ea472a84ac423212922ee0b888ba9ffb047c7fe5347883a41c41e853418bf6416299ec7ab0e09309e18f8c268bff034c2ff4feb8dea3faa98ec6d30e05004600893409703103c31a401180fa4c7499e841f004a34c49a3857b0e960b0c15f85fb0c6a1a1c1608ce31a8e33540a580111fca34ac69b8b81099e057c1f581010fea0f429a3c74b0bf618da99ec4271a612e0601b902517010b0609f833d24da0aac1b04011877a015c16182c1005e004442e933d1a754d1613082631ea54b0621392c0a6870ebc15c534180fe342299fc4d921114cf61f78fd8a677033c0c850c7878a431a99cc57b0c6d4cde26c81350a1943d60da92069703332c98e8d31084e01fc684807d19c64cdc08a811d00ba335426c874b075e45347f2850d0a1e48fc1b28d471a6e157c371833921ea3ee46a68f9b0ea22e4c5c084a1175d4cde012841f05860af423280ad0fda215499b83cea6670df414053238e964c6a98ed33310aa1fb498f8ccb2666213c7a8932519aa4ccc42783bd004a015c16182c10f8600b403f807d2672139415d8091264634246718c97022a03b44689139263a13842375339a04a338a999d333199643ec99bc3f31a754cd619e91e102154cce03e8ce308c24cb49338d2b07d600dc812533181223d9c1d7813123ba0cf420a92f5048e0d6c122816b002a0b6410a531f88ce4c7a992c12126494cbe069848525214cb623083ed24cd4cae370858ca653099c15a532784ce49b2991c07d2645234607688d0a64b0b0c15f90e2a6470fac012841f077a015c16182bf0582338c23083cf109e21547a887c30fda3dcc036931f260a03e46658d3723663352990c16f074a071a98fc2c3057a008409480aca63b02440888f91070a03b493f9100a02b04e480a5183849a460a98dc4d9027e143a8cac12523293d9e0998f66a06b4c6c0269035009d4c6e01a80331ea62324029531782e24c5a98cc33704c6090298bc4df0266043298ac5fb066e0912989c54d08fe10c429150bda17a11943fc885324cd4c46232919aa61f0cb47e6530d8b3e22a2985d27f060d4c2626490478836411a983c40d00ed4c1623090b2a607109c28453018162007a97fc0d707d146062fd9180897b11ec25e502f878e40ba8b3c11722cd4bf63008244a2ab045c8aa52fb8daa1c0297cc52f0ecd46ce26f91b2a34f469c1e85179898645e297bc5eb0cde186a334c3750e220ccc41f87528cc719a42078662831f4b7c0c7918ea5eb0244085511b8862446a979c0d301e5197e3b4882b07020d8232dc65b0cbe105a978c267202d4bbe36682d2a5db047408f8dc4a5d7185439652e98d7e174c973c3170dfd4b9606d8192a5c71af42ec86fea5c31b24169484b862a1af4387839710961cb296fc6c305a11eb63d683271f954b760a592cca5b708e40fe52d991ce3e9a96bc70f1fc14b561c58768a5a70e0c33352d19f72193c0ff52cf9086239c3a95209a412012a966c7430a191ba638886e8a5971a1c8e052c9863a1b840fc82e2a58f1b5c1908706a58b))) (q (q (ReplayFast.packedGroup 6 0x35aa882c02922094f5e049846ea0373b0c78e901b1dbd4f560188074a7a7499419e8133082a043a9e8d3cb0ffe430a9e7d0fb110a4f2a9e6c155118d4f2e2648467023e13d29e4c6f50de214ea9e2c59f13ed4efe0b692a2a77b05b490353b38a020d925e4c59101e244cc3488c2f17920fd40d988c6a73b1d0c3e04b4196820a7c5fe538d878a110488388c702ee3fb410a821b26e73fac1f450ef80620b0c958804b078a110483f88c70466384c0bb90ee858703c41614bc9980a2f2414f91d516914c7e355809aa4d300c469b80ed046608ec9588fed118d484600c80baa35717ac219882ea34b11948aa519987021da28cbc4611d7117f6398873b0bf9401e23f8b3e9cbb43ec233812524222152696c159099e149246bc5ab07d11e6682e82428adf07642bc418789a646aa0c2c3910ea21e62081c75f0e45035669680d5195a3514687810319fa3dc49c6885682071aac182803103ae01840328403080a404400f8103029a026a06acd2d077a06146d18ee5083a408477385eb01aa3adc7b8884f030e3b8421b8ccb0973019c7324187888a461c8088e6502aa3dc44278f51241a3b7c8618061029a38ca0c2cd2d097206148108691030e03542c891a50afa19f42b78eab278a3a222b7c06100ca2e8c214824d26e6053471740d58062075c0329007080610148cc90112056007c06a856e830f40840188445232e00e481581871d5617ac33993b91d1209cc2b74187888a40440aa902b0072465c8c390210d2200c4139856f24261644906818711ae08fc02483231cba46967958ec7203717ac33993b89cbb15f433e8e5c91af111481580390062012c67180ef078a3fdc82e4187888a00e401881870afa19f44f78ff720ba235c02483231cbb28b40d58c0491af11c446b4187830e391a46bc57d0cfa312c5a482231cb921de1e283f48adf21dc9df93bd0095061e73a8d471e31061625c80311a5a06146cb8f7110ae14fc225901f1b7d061665484b9006234b48108dbf2036110446281851fd636e41f484370b3236ec46b80291ad6023c2b74185995236248d28d6b118e231404781872752441c1398184a34b10745138d7b2313060c463501b897240846df86731a5a406a845c0ef2115406e6da8dbf1b760fd4348857d27392cfe07293b4944f023408b917691af15f433985eb083a0f449a388a910ae0a1480d481980063d4493444b99a5a36f47548d430972195479488191d92164401582230b024694791854d27663c6c2b1846123262cfc0d18049144d206625c84412332231c46b8d43263d12e67548f0f09723b2401590211e5e10cc8d28f230a9a11fc9d98f1b083611842619193079e20640cb9189109d4ece0a7813d1c9239dc0ac83f6a34b11148c390111cee05541fb8e49029e3c6c20d84610992046c8d244b99e1e3aa401892b101c24ecc791854d08fe483478d841b09714ece6a1844500724ecc81593bd20b94f1e7978ec91e1e164479486910446160433b859f19023e145a453c58bd64ee29e1c8570a7e18629e0c583234d3a362c1857d1d192f265e4829118094efe107823b10ed4ef618f902290ef21dc183531f888a4c7c81553bb812a007a7decfbd0dfd4ee60158583049a4d1a9dbc2c5059207fa43bcff900c912e623088190972000443b885b22354ed6014846510314ece222919700724ea287ec02b21f94ec60a68060a75f101403253ad81d2023c05e53ab81de0b6470553a9847608cc1835395826e044282ac31f03f506160c2905527290a1e14a828716114e9e0678306a74b075c93e53a390b63f629d0c01f011e41729cfc0e9011e037a9cecc2f0b3e4a2c619539b80f2102c2078445003e092403a810981aa04229ccc5eb268d4e5e015822311514e56997818c91af231403080d5020606320c2c031030a235a82ac03120aa06029c9c3c51c2619529c1c23b27054c7e01c931ea723075c957538f85ba382a46bd055060d09fe13f88d6a0ff110483f4d2d9a5a1bcc37a83eb00620f9c1f68d2ea71b14fc22590211a954e26763844b1e554de626493889a5b4de40188ff7078a0fb4696538b80620f147fb461d8bd619cc30e5389823613d27ccc0cf012a3e629c2c1d727094e1e26c850ea70b0cf4120538385b607ea9c0c4cf0a45438609290e0a6ff024409b80baa1c3119c8704ccb80b2332a9bec33d06c14dee2c1824d0c354de69bc8403088201949bb456f83ae40642b781fd046608ec954456f8ade43cc2c686e124f14de61f580d882130e14084818ca6ef36ec1f78db481b300c480880d920554cfe214933ea2db13648b64e5d88ca38ba709c0311fed1fce3f98e13024604a472e4e138fe6384c70c5359858a0b2410051a1883e009409093591eea017a01cc03923414dce76191951d894d66264812109ed4ce60a19325875e0d928bdc407082a18d283fc6f30dea00f41f44625884e18c43128636889b1134237504d80be3f4c1e74e5984da05dc03a4d4d944a014a6a3d0fb0fea430a69bc0ed20b534c687d8fd3212934ae2fd86329a132894883826d04d2231c22083c500624cbc82d8ff701de45ec9aa8cf98de60fa2512c23d220e09b413488c708820f148ec80311fee4d541f486f30b2e2892671c03119ab0fd40274b8188062e02665c4cf105d32ee26484c31ce5325e2fd82650489230e2fd826524d9) (ReplayFast.packedGroup 6 0x4f8c94b529d984e4c9294bc0250c0e47b46f08c4b0d1219b49a385eb1c0547b61dc860704720abc8f681d704c609847fd81fb058a1b847a986a90b1947b611c8a1b27e2014a851cf191a62391a625c3b9004a107c9fa91ed1896094415c82b50442094c9f68ec707a2099c42b8ecb0a7e22f43e485eb087619bc83b86170bce1d3c39286f70f71312e3038591004a107c9f683d110b21f6c02f93f9189615742af90a302424a5c238846117094a5e1dc8ba312b60ad433782671a964cc473c50a3804a107c1e8884f10b63b0c78b843916523c2401b90a308e2390c2328b84a147009420f83d110b21f6c02f8115109e1f741dc80ed2146012c0aa82212782001c03982530569312e012841f27da0f4442c87db00be045430385910772072c0e380ed252e11c46258d310242385c2308171188615147225297804a107c9f683d110b21f6c02f81152701312e012841f07a221643ed805f022a072c0768d331a6a390c238811d08ca30546258e71009219bc99082b7252e4a729fcc025083e0f4442c87db00be213c42d83b91a824fe42ae855f1e423c645948d3102423c347238e75078a4cc29fcc115039603b47238d3127023c628f6d3f527c6009420f860727ea37841e888590fb60ee402f8115197a32fc9fc855f1bf634c40908dd11bae03b40488f6723da428a9fcc115039603b46e88d311bf64e063a19380a7eb0ee47a153f1806e0fd29f7c17102660cf481b5397a72e072a9c0d3810a154fa673a91291e414f8e1288de2a78f0cc47fe8dd6a72f033c0e353898abe4e1e28581cb27034ae43e0537fa33611848c18e42a53b3c746988e4aa4d31c943a787bc89d3015442b884f10b214fc41787db0c3e13a402f51f1a21a044a889c3ed1bf13e8e0768fa2a0333d4c8534bc984de1d6c331460987fe1f5c7b987d510a61074304486789b204fc286465585ba4dfa225c139270d02ae22580ab1dc910be01880d587ea4092055c44b01aa107c01280ab1d6e09442178e33230621643ed805f212a048c08e8edf1d264efc732442f889602ac685865508963adc01880d5083e01541de8f71109e407c77385eb085e3a4c89b88671dc110be75b8251004a107c7b888590fb6017c08c81271cca4fe476f40ab889603545e48e330156406477385eb085e3d661f98ee2885f40647738031083e0ef4882884f00ba10bc749913727c63b849ed8e64885f075c51391771cca022494a9264815738cc685865508ca078420f802500d64414698885510b23b7c3f688710fb6017c091811d1d26021473290ef085e1f949de80e10a86208c04484bf25be02aa5e4c44b179119561f583ed0caa3b725e4cd0f1a1649a401881d727364e0c82e80e9011e23149584a2d9fd64a7424544bb8ab64fd2225d3e901aa107c89b844b1a86351479184bb1d92164479483f30b02088c87e902110ae213c79793c70d221f2443484370cee231c2f38bc9145a05540b684b3094a4e0473b44bba26e3c8c6a28d43083e00940f090ef27de4fec93480e101d63cbc724938d086e11948828f0f109e215423f885b0fda21c41ed84bb07b9309608e93db23e1112e9f4803101aa309480f93fd049e44dc018841f08960fac1f690251eb2110488388c707ca0f8c80dc27302e6444a7accec11e2238fc7ac88b12305112e9fe824f083e00941e8885710b214fc3ed8f5900be04542258e4b1a62047480d93bf1cf1112e1e888570a7e3d6476591370896213c42d880b006234dc0768221278207c400382cd223602ec7888feb08820fa49c493f10b324e5a9fec03121de03b49f7901f27f94fbe1f683f327dd4ff6127841f004a0f4442b88590a7e1f6c7ac805f1c9604749f18e78984b4fa42be8583184a0fb49f78ec6984b4fb49f4803121de03ac9c6901f18494e3601882c3226e0f1483f8e13271930969f4857d27de4fa489b90ef01da03842c1857d01aa107c01293fd24ce213c42a885b0fda21c46128e4b1e4a11fc88d84bba76a12ec002854b031e02aa612c57d27d244dc87780eb091e19cc1fa8c251e414ff69f490ef01da15f42328e46a7df44dc01882c321de03ac6a08d3d271a3c329f4c0d520424fa49f78083049e00946728eab0bd619cc9a383eb07da195475053efa7d215f49f78ea6a03b156c80e53fb80620b0c89953f9867a45b2433d17927b63b7c4338e649ef317ac3378f78885f34c476f8115085e0474201840d1cca14340b6810f0696071a217cd31023a3b7c2178e64a7ef15f420f80250cde0fbc98653f5828a142a7a7c1290e563d3a9f5d3eb1e554fce20f80251e56392c73c857d023a44b29eececb27ba39829f8c6730cfa3caa9f7c08301a94fb62c1857d1d8d112e792844b1d894fae1f78f10a7d303540418ea8899b17c4266882ea7cf086c2d953e58db216529f1c16d27a54f8618d8306a34f16048d353b987da3b7206ac0d523ea4ee285cc4c921714f7e8a380aca7b30b6406153b9a77232a41f583ed0caa36d29dcc0d523ea40849ec80d51b7a368c6bd8dbf02da17ac33993b927a6365a9ecc0d523ea4f629eec5eb27b710dc66553d99b4636f46d380d5204236fc2f586732772365c9ed88c71b6a4f6489b8db8a7b310cc2f58cad19520ef49ec53db9b7a368c8108dbf0bd619cc9dc8d97195a32a46d380d5077a05e46dc843727b3332c427910524d2)) (q (ReplayFast.packedGroup 6 0xadc427522184724e94910531984c60e7c15746658c021992910c23920f6075c98c92af03f60b1416f858d0d521acc1e48571214e41e400f9265244149069e193e327e608e420f802500ba01f465f8cbd248237429f9d3e3278608e4037841f004a01746748ce51c4a490683d81d70af64abc98c81fb07a2429c166885501c21fb492053e3a7864f8611c93a4a7bb09bc18353c384a24f0c03e8de2a78709440378e88a55b04fc95653319f963f3436a850ea3cb0b149f0501384ce404a829c26720a5413e16e92eb24fa00640ec8f8d018140ae1cf8e590c0241bc0c482450032033c1a38349017539668ee841524d9340e3d58fb899ef0ec415a406f80de33dc8279107253933de0378031209e441c67b823919a933de681806f0062413c03a81732056103c8838e5923b2107c87c91cf044233dc12181cd2781473e018910719a9340e0378031209e01d40b9902b081e441c72c91d90c0e094487c8cf71e2a340615783b90d1933de11088c91a0633dc9fb8d00a29304cc0e050f9858e0b241244f81a1f2473c7c086a10ed543be2f5857d0cde4d1a827c26500dd35360188e5923b2110483f91071a9a0f9413486ad1ea519c63b686710cf63caa7e9d17121de0fd4075938c9e2b09941594a75883e42547e9909283e30fcc1f68f1481c710e4417406f83e201bc07186070b224fb49e18a7507e63cb253ac06f07d64a7401b9025266210fc1e2904f004a107c53a867b1c8e460c42c87db00be425408a811d1e3239d426c91e5205929d6998904f004a107c8a4822114ea017c3ec880b03da07348374a7580de0fcc08a806f07d64a7401b9025209e038c7239183075e215c29f8a750c314526037929d07d645229e1c3f31d8d4cc60f89330a73321543f680aea663413c07186070d1a16449f68ba30ce23cac33d8f328ce319bc3388f2ca16b0054026504f80de0fcc128904f25e23b1a827c3af04a2038c303868d1e863b1a801cf7309f1100602a84cf080244a27bdd3c307a101be03781f181c64bc41d781f09da3094c9134e83a16a43ea708d157090e0fa2707c0e1015d378613082ae96df0b740768239209e286a547c5eb0ce2185a30fc5eb0cde185a0f8c6071ef501be0718de1151e0ebc03793ed03e2187c012841f07a221643ed805f1a7e4cc253ac72516de4c943c38fb91749187e012841f07a2215c29f8f790c0e16443038ed11e6507c61d7806f27da3b1c20f8d3f004a107c1e888590fb6017c08a88570a7e3cac2f581f10c3e395c392811d06c20cf4741406f875e383c12886070b223b1c8018ecd00ba009420f83d110ae14fc427825100aa0ef433d806f029638bc7088ec280df38bc133860120de29d499381cd00de398404687c2a007107c303859104a2383c01283d110ae14fc3e48ec70c0e3b343468ecb0cf60ae460285eb0442400c30b53319c5e180408e93271cc12a3e0718a8f1bc1400e3c385e6951f2a3c1d793312006107c69f8ecca0074cc4012841f27da0f44427886910ae14fc54786070b224e6433d861b0c320fec1ff872b075e34fc1d78ec304ce03b4801855b16de2d7c2a18ec50eea01c42925399883e0ebc7638d3f84ce41bc15781cd1a7d4cc6012841f151e4fb41e888570a7e4cc47968f791e654cc601286070b2207c47958ed18cf63b42994c6fb17493b463468ba2951f09443038591004a107c0a18e0f07a2215c3e4805d1d8e3b4476683af02862a3c33d82670c0241bc07682af048a006405d8221069e179c3c38ac09da3181c3468abd0cf619bc7684e0f8afa09447634e0da3ba10449984de18c0e038c012841f1bc20f4442b88590a7e1f6c1d78e0f27c6017c9cc8e050cda181c6f093291c194e6608a83af0c321c941b0833d2703375c08e8dd09c231cac30586169c1f181c6f0859127c60ebc012841f07a2215c29f80e3270219b415a82671c1a383c3378e109c1b19ec0f88e0ca7030ebc5b786190e4a4ce47dc8ba50f0e38129bfc601264d34ee16e8d3aa68b0064060529782e20702838c2c5058e0d6a69fc221278134ee908927c8c13160c9e18f7089d3479c83c42b7a7ba3b1212cc55b01c2400a0f8c6712731038e0f880e304a20fcc1f5929d006e3d5476340e383e24a5c1f982b70d120ee43b6866d07d6107c07180ed253a00dc7aa93ed1d8e3cac72385eb20e2460a071c3eb032a0a0c303805304720aa42c893ed16be2dbc508836b06260e6c4238d3b1a7e3cac94e8259006e1f1481280e31c8d0ade1f99381004a107c1de860901da4fb427483b92702182407680eb004a107c6258ec71a7a391c8c188590fb6017c15b88c9022a04749908e74856f34f41dc8c4b268a0ada304d29d07d64e049f68025083e0ef401b902527e613a62ae855f1d8e391c7908f1926fe119421c90950252182427453f387d600dc81283b9004a107c0e5811500be1f544298ec72306391a9c0c3eb0472013c01b929d87e60fb4786529783e247b61f98dfe98971bbc37887be83e3009420f8055077a312c336868923da4a5c0f8825127da3b2c1e885eb0876215c427882f0a7e185c392929d1d8645e42648ec527de398294ec55f2006052c94e923283e30ee4012841f27da0f449a3885710b217ac29f880b0fb63b2c6a58d490c32017c3928115264a0d841668337067a07c49f9822101da0b648535297a3da) (ReplayFast.packedGroup 6 0x401c15b8d96a1f3099487c5007a33e401a787cf2907de3c3a01cc445007143e6018910722f9401e15b91d91b7e28946d390f9200e4ff47b8884f0bd644dc15b83bd0062099403a816d1b724f6c6bd53fd944a0adc6de52218b3e19bc4545007a00e11147b05007a1f20adc8479006a1f30adc1f6908f1b69338e3548592944b326c51283f5056e3e2c13285fb21f232b49104c9b99c63d8264ccc9b19320c1a671c44119c54d261e48405082618d49a48632a61b1604986538d9a120adc9bb532f90a60f528d1c41b1b6d45f603a83f51fdd4526079804aa00f36246b58db51b722e862a6900695ff2e8457f85c71749372e31a86310bee164a67bd0fd0b02372a082c365020a054a15bccf7056d40fe0b9938c9a9b05b48a44cf7a11e0fd2614c3b90abe072a610d32f22f923663458cf681f3023407c42b784ca00c415b91a3207e01d40b98079081e353489b917111b243e424781df2502013434f86ef036a164c6148cfd0b023082614c2b727fa40fa46ccf6104ca2362610cc211852127461853fd9a8234f494042b784ca0ada9f1c68b27c54aae074804c856f47648d182b722e200c403c92ab006201e4222840f00ea325c87c9221070a0c14936818ca557103c88385911e5e3b247878f29048616042cf859718594a0e23f8c2290cf1d2c433448b8a56122a910c03100ea325c1c291de916b09442f5866f1169468e847929c8e731ce49554f99827e3e622aac5551e2d428e0938e42a0e3033c19280f295332a6c54c85bf153940a6235809301792c9e2ed8c371866171c593452d8d1614b42b34e498dbe11bc3598592846f488411b4e0d9f1a1acc23a4237856e40a411b940c9a8b46a40884237858208dc2c882b7083e00947648d4521fa21643ed805f20e23c6c69881211c1a3922838c025083e43f442c87db00be160415b8d451a86428c724811d20e239da851c3af27fa3e8c11e855f1e621c249945071875e4102707d1a325351dae3f68e0e846f0adc11b940d205109662a89366846f01743b582c1056e107c01283af282e08dc12c82391e3643ec23390dd10aa39dc3f68f732506440c7914259a82e0ebc15b8591083e00947648f1b0b02119c86e90a31ced08de91082c10ed601748149417075e052c83882b7083e0094764823721fa1194046884f10aa3d443f69129014e09647915417856e3922a01c2210bcd4fce01790d6a6fb07942f3528382664c5c0b892832245383e11c90510406286c1668e0ea14704cc2388aa2846f35148208e76846308dc11883068ed748843b59029056e50323b5c05d05820ebc0a180ed03820554a048543032a164415b841f1d924fcc85190fd0b02213c42a8f511ee61dac78d84c909ea4864800c45b20011dae2af864f0ed63cc2851cd451c1b383473b5029856e38023b5c6fb157d0b063b582c1214637fca059403058240a43b58e471e32017420f8025075e437473a93518bf648749a88632a50b04cc99a502985821dac851876b0582500c3458dff083e0094a05805d1e32391c79690290c4e391c1d790dd1cea04cc9be50dda1f621547b987ed08ce351c04693cb02aa4a140535029a1f621547b9846700ba502c20f90dd0bf618dc392902909f23c842648e7527d304cc0b89334a1bb0174a05802500aa43ec42a87ed109e119c1de907b1d8e487473a8d47011a01b486e42c19bfe502c3b59403230237fca0184270ed6107c012940b1c8e50542bd86270c460f444278f5102960b047f293e8a82b17ec9ee5413a2364364882541187a20f3c2bd845b0c4946060a583af0e960d948c092c92685503e04c8110a81b01f47545287867a4a1a820c4d902960cf491f81110e721d2400c80992082091a9a8c5fb26a13b460aa8ed0a81701f475347ad8e0a1eb40e5540982860ebc0e5540782b2375aa02c4150a1d500e15b8f28a80343645945351867a18d43a39350a7ff024409880baa673136c2a051ad83be033c8d6476b9bfe01f415b8f291a7a3504753814301da0ebc0e081cb27fa08e499c93ff056a098c13388c9275a05d459d8f890ac21dac3a087b8a7ff050c07683af0396070434582a9262a23240ba8560a67317ec3a592c127ba4ce415482e1224e443a9fec0ed27e3014c9f8804aa7f3098c98a53f789be47729fac0e9214d4fce7548d431a8a050c07683af055e012c0e08013006a00cc1c491e7060d4f763a584270c6d4c9e1988360a41f1aac237517f8bf64b028b0c43b099e057c907502b8e96189278ac04f22c2014a56dcfb91f9a1b4c0ff4a118702199a135c26b27b90ade3039221004a107c03782b715b640ac9f683d110b21f6c02f812303464fb4303859123b22df4508804927863c52815d1d91d4e43bc7554f159c9617ac9a3866d1e293a36196930495b72b6c30392209a7f04dc7c84b5f8d4e3f3256dc2b7083e009456d8b5f27da01f48bf83d096bf2b6c15b806f083e009474683d110b21f6c02f8ea71c4a43bc08e8eab26fe396a56dc2b7083e009456d93ed00fa0f446ff885921de1f6c701805f0c0204649938dd695b7181c2c882b700de107c0128e8d1bb23a2475390ef1d5634fc133902b16be01c456d517f9ba22164091917ea7c70ec415c42b78c0e488415b53c39a12338a920c2c5059207ea15bd24123b2094420f8025077a3d84132840f088a49b4763857d07a2)))) (q (q (q (ReplayFast.packedGroup 6 0x298c53684eb14c10846108943ea89720dc940481786e20a2412d83331072205a88fc3ed2206447c88d4c2387ae167c23f83f10b66123c611544981da42828c8c4212321511e20f83d0a88b106ca1a54438e023dfc368862ea883099c97e543f841a007aa1ed0590812019238dc71b0ec550ee0a8902aa87311fc2a584b69fbf160c7ef5437841e0a02a1ac11f21b950ce2fd8244a4ab160c2bf8efc95f32ca486c8f7089f7118492a84fa95bf2bd456f864115f11ace35986a308dd50c6067942f8a5e0632747c5c316952d26747942f169216e45a6542f8ba6171c6404e8f8bb216fc2e58b469d0f3a1c74785811d3d3a1e2be857f1d0d50b62ea942b83d23b1aa14c14d2295509e88f91faa84b0234014811d1f3e499a9e0c3ed16513f7e1288c9a8fff3f7c3ff93caa2ab03948aa52238032044a7e0c41d27810e76387872d24463f8218ec2c5063a0c1a1ccc39d05ca0e625c9c7a1282d2e3e0598fb095bb0e547e0918e95b3144c7f84ad795ae2e3c56c851f173d2b5e5c98ad70a2e2b725c9c5190a362e4a9cecc0b19224e7460653d188364f42605c74f181543863bd90e09937107c64d512f884e44ba000c3ef0001149e2118526a797106c9e553cf88364f3a425c369109542e620d90b88c9310ec32441d98b120762989c3272625462e048918a85ab1b3c16a528186ea4a029dbc68b24a14e7e019939ea1bf0c5c86f50938836424a418c0db10611f1e02c87c6a4d74edc9354717882a1c5a823c1571033154c230841b0992411c8f7881910fd4c1e048918b210d0fde0ab83f6a21300c40b6930722114a660708c28a3570fac1f14fff877e46aa2d4c4431ffd07660ec85a9253143b6345873f22f644ba457c331268120c629590ec89cf15f42f5841d077a22bc428883109ce187a86ec02921b9508e162831d1fd93dde076814303813c1e0948f7721293b6e76d8f031e0e1a0476c4edba8463b5c33d8edaa84719fc33e8f04a84301fc6e7541f9f7202ea90dc4070806489c90d9202a83b13242a2815f219d506e1a4824697e70a6c5f9513587e244d2a0cc24b1a61505e32b838b0ec9503603f8e34a7fb04a445a4ecf8496093c76753c3a73a32449d0d39d2741302e9e18c91273a302a9e1c7770efe1dc460753a387120a029d0c78b19294e763c8877b2739302e3bb876f18154e763c38c92a72b1dcc5ff50e18ede1de46004c9b804a326a511d0e11445326e64d805ea3ab09441278eb4a1c315f42c08d9ca00f0aa48ea465988364382271c6590436401a1a0c4e3068144be39f912ea71b17ec301858ea6c305c4903505f8aba417a915c74124554d7e01893608aef085c2bb85b0a6ab075c9d0532f84d20b02867c43908fe433c90153138f623f323d9c7b31f994bce0df832525e50b5618780a305a9421e23880912116483c9898f8920f2421c05b80e9060e4ea40ea81ff003e1b7c817508788e2024490793131f1244e48179086a41f1a7c90753138d6e1a9c23752aba5564c4c5ff877f18f94c4e3be879518214aae3c8878f0eee300a5aec2dd0401034606780d100ed2c265ae8afd05122c225aec28f052e2d7294cc5f70af14a1e03c838900ed4a063888332a44307f418e93a920f24eea8fec4270e7e48aa06bc45501ae026a8efc6d51f990f9601e844107c905060a781410d4e1adc16282cb08de0302847c4432061051e0a3914a826b04d484751d98bea109c8de51cf84d202aa88bc2c9058e445a8d4c4d30a1d0bd617b82f505920b1c12082470c020a028d1d29900c9404e16482c7202543be0a890ee8adb0bd417c82c70596042c8d4856ca33f0b2416391fca2e308e492050ef8e961fea866c427229942c61e282c9059642c2847c4d90ad941c6211841f1de10d060488341272912f62cc85c7097a0fa2803c5750b5d3de678f85491e4d236620e88d8800343bc7bc8001274622b27f7cf852516165c0fe4fdb881a143a7b0c41f23453c8e01683dc9a134e641e74c9ba65e1f52633c68b18cd31ce1d8939c90cf109c4334c678e7e18c2610c2b506962e02514c0912729186e7ec8fdb0c350ade26c813f250d09a61348239193509a613482b71a3d2036406861a911f11149274527825242547ba91fa84d3476415b8ef904d200c47fb840b1ec109b621987510a9611fc2934269911e00c413280751ec2103c1348385048909a6018826900ea342480342699a1200c4134826d184223241fa92aa911f223c1329281239d28961d7935e91b310946d6488fa33e223c15b8dac911f223c15b908f1ddd223e8ef8a2504ca00c403c844500ea167c1eb91d920e245c47f7823d046a01241f58181111e3aa475288d9262a11fc756864f26aa1bec633488f8b3e223c7228f2301ca2364639488f82aa167c86688d90ace153423f8a29111e039470b50cd9cee133c86651df856e3bd28bec00d10fd3a3646493e298e73c9c2b386fb0aae28a47468c72a2e33e142d9804b05de4c128a0c3f12281433623f9313219a0f6a838c04b20e20aba512c2b7144943e62bf8afe9fa7254c0f4895a916b15fc45a4a259dea36b474d8ebb1c7215fc09188b4891f034c24742b79fa60adc8b88d0907e90ade8cf82b689cf139c1e642b7a3b20adc6df8a251b4e3f4c9c68d09056e4f0c1108d971b7a36ec9f68db500564882803c3f523bd3f4e8cf90f91fa6) (ReplayFast.packedGroup 6 0xdfc55d8188841b08340df831f280a14aa55dc269077514ae18f820d037e2aec37a92bb25e60b7465892c700762d4c295848f0ace00dc3da83a3042a007c8f29107042e2abc740452b837e156429583bb0d2e0df49af8e8119b62abc1f083f496a70c7c55d86f5068e0b141cf91e520f2235a55dc35506a608340df8b4b18e20d1c5a986f119de101c55d82691a2630cc2a04abb863e08340df920d0dde0c0c17f86f3157533be18f8355041a06fc5a58353241a2d4c377830305fe1bcc28784d31a262aee55d80f305ba08fc5578cb59a2a33bc0418cb49a2706fc1d8856696a708340df8b5307020d4c18f87a707760b144648df706aa2d2c6388d129abf4a7477a4d13863e0b1483c80f31e2a0fd41e28a3707d12d4e10681bf063e2d4c17080f299db3a740918e3c99b70eec34b82fb047e2c8a5a9c35506a608340df8b4b169a0d1c18f82c516a60774660c37d048907761e482c523ca41e40ee801e996308448f2839f047d2d4e83491c2841b0d4c1aa850b184e083452ac23328a908361a983550a1602dc162820d074248ea106c35306aa2d2c28541a99b8629546bf81271cbd00ee162835506a600ec6fb81a90c6208343da8b4b205615a25a5c31f016e03ca57fc2dd01e5100621c840095e32bc403f80831bb9295652a8dc295e33a5c03e8dee841b0d4c162831f06aa00ec6fb81a9041a0df498a42bba0a2013a106c353229637dc1aa936b26b60d1c8f2869f201208340c68a2926820b8a106c6f5021e32b410685191a71083637a805d15ae336c08c8cec83534d6c0df83af03660e847a9814720222b040d48cb11a2601fc66041a98dea146456b805d246e328201dc03b16960d4c01d914b075e083417d8303063e0b1483c804f07d6357c01d826906a6309c815834706aa18c48a58b53075e0ec4106936b18c636340588a37145230cc2b48a4f15e2017457f939b03520aec2c08e9a95e32bc46c18db69b1b0c7c01d83af01e52bc66d78af11b0d35ce8518e2494ab046c0908d8c947b03dc1ce403b841a00eca2a8c2680770d543188b5306a6452c18f82fb157608341a3902b0076401434285f5077618dc0d980ed080e043ca278a3d14aa35cc59a846508c2386259acc4717122cd462d805d052e13bc6d24d739cfa35cc0948d810df635fa6b9ce1d0df6386a52aca551bda39f252aca55159e29ac5538ab5052e13ac7334a3d8c621a146b98da1156a3fc451e8657158136866b9944f1b4237b6a1f846115422aa45258785052e3ba26d0cf1f0df63c626b9cd731c8604746db4d738242047c6b54d5d9aba048408f8d729abb371c08e8e5280770bec18f8303058a0d54318820d24de00ec78a80f280770bec18f8303058a41e401d4c63880a104c31b403b87d60c7c1aa863124de0d4c815914b05f62aec181935b068e03cc1fa80b1078a00ec619821500f100ee9ad803b25ea513c6318da11ab9360e6268af10b02360a6aecd891af635746ad4da19b42020c03f8dd89b433a4c6f58e651abb2bc48234c639d462afc76f4c3b965a318c2788b8318760a5c02e8da0807700ec03b4ac1a6b651649b4853c957f020c0408d5c841b08341a3820f04812aee0df87b5077529465608aa309d62ac219ac3730669247648e801e947b2a9c5678a79147a2954275828f1bd9293e5278f45157d293e55d8a4f0b72294255dc5c70ba62aea8e9c40b2541446655086c115693f6e32091d2953f12ac52b8049153d29fe36086c7159d08ae18b8207045529262ec92e6948b12ac522804914fd17562ea8a48947b28f40388a788bab3f6c2ea91189fb72afc2ee8a4e9d033b8c54bcdff01023a9a524ca49152d30b655a8ab10ba6293244cc899185931c62018fda989b31c427684ef189931c662184f118e12bc60cc81a915c613c45784c63989231ec24b8c62965b2cb42788b449cfb39f437d8e80a8b3100c203853ca8af06cc1bf818ca8170df410c91e4a65f235c8f24c33836630ca6afcdf51abd3c060ed91e491af09840ed929504910106020843f11ad1ece21e83e88927245c95d8919092e124c49187b3123539561348c329beb502c6dd4d5f84d2357c9978df49b93372472a8d311e0151560ea81fca80b02c40794b538f623ee25a6c40928092c9e4648f14952b2a4c54f84eb1529176e5a98b270bb617142ee8b4ca8a7514c9128a510b7e294a912c5d92449514e52a8ac90b862b128dcc63522f646e2619c37f18655146201840d25b7143c2b451c388b21c8c35c4e8f8c4e16326fbc6f107024792644c37d0de6086c8f24b53964e176c64485c916a530ce6a2818891332264a068c350b9630ca5a4c57b1d1e2d22641c31f01e530c603e8e9a969f37dc74f4a499492174c54e4b47968e470a5a5c1d525b52d1e5a385bb0baa17445a74b47968e17142e48b4a968f2d1c2ee8c82985b30b46188c810bae320a618c5c50b823212616cc31185a16fc617540d8b9a1744644539b95fa174c5cd4f45958a16f452a4d459a8a042a51bc217146d3a3e2e985cb12952d264a689ff0b9e27c2557cb491e8a32147478c82947f13c427789c2946f08749804a3583b600ec9cd451ba53a347a28cca350a322aac28f8ab88a33146c28c8aae946b28dc51a8517147d374ea068dd2a89f3b4c90fd21f1b5951363398ef88b5710842128dae843f087c2d58cd4a87f)) (q (ReplayFast.packedGroup 6 0x175c54c4a3d94ba2a0c5438a8915022a14309870b14fe1cb447088cf21be291240ad28114b11c8e1b8833286f3479410e872301e5096e14c85d9062e256446588d3102a204412d8bb519122fac104822c84b70a64320820706f2096a51cc35506ea1c4419a91cb0dd21d4c07a851328ae2b7c57a8c890c7a2bca4acc355063e1b0452492e70bba171c61c8c8b01e61c7602287228d571c4441b88e7066a472c3748ae901ea144ca2b4219837e0c7c079835300c21aac05883a3076206fc1a3821916a64792355c2dd0f6a0e8c0df8b4b00761b841a98355169a4b0435586a90b291aae16e80b100761b8418f81dd0b1d11ce95d84728bab50a42ca44eb87021d9a10ac37d28160852239c3c9080a46e42ca43678052424c2339398841b1fcc2758d7d1ada045c6c5410b8e3a3da203acd791b5e047c6b4403b8076309c52a80b70dc60834085807523c909065578ce8821700ec05b831f074203ca03ac6ab08e500ee08582dd06ce00ec1a9806100ea288c6d6407586aa0d4c4ac8241037e042c030807505ba02c41b38347063e175461992f51472361c6ba846115462b9407b8be2947328f42308d791ab2046c0ab8a38947b2a8c0cc8ae482170c7c08580f289d713ac7dd8d6289d7049408d8d608217042c1b38353068e0d5418f81bf075e06cc1d089590d96090430a8061147a093414b828909d6293c6518d9523ca083c9314a4f8afa35bc1d0835306aa119c5548bc3023e083c8f28c9927a6327a51ecd9f1ace160c2338d9315524f4c51ac11f1aed25661b3820d06a601846db410b86ce083401d835306aa320c0df810b0d9647d46e2410b87420ebc1a9835500c232dc6e28db31ae236ac8f28467052e0a24275820f021629c2338c46714c10d9e1b381bf063e19c407946a586fe0df49ea467186ce06fc9638075041a0c7c16280b105ba17542b483b107461ed45788b231e9622622eac2690062013c909823f00f2102c108436786ce4b1c03a85d516fa2e142558ba48bab0d9c96380750baa2dec5bc84a716fd17561a9835506ce1b2c96385d50796083477845d5970612bc5c44367a58e01d401d8353068e0d5418f82c506ce090402e8a950ce20f2c352839f12b217542dd82ad1e9650324acc05d152a09047818615156e12bc56746a580ba19c41e586a51dee093c683905924c625647fd46a58d4a017433883cb23aa3afa352c05d0496094476c83cb0ce32a842578aa686cf01d4106803b06ce092c1288d531dd60ebc1cf8eb123ca01f41308a351c0d0d9e02d820d00760d1c18f82c50d4a235c338808306ce093c75882bb07424ea2338cd110ce2416493189598c020df4107905d0501235e51e8eb88d4b08341d782690d4a3a2c03e8de48d4b08e415d46939ca24bb473f4075868e0c7c03a86ef0dae3f341d983a301e64794249c0b104310d9e6a9824f195d042e0858bc709da2f0a085c4f109de2ef203ac075092608341a9835506ce042c365436786ce083476f83eb06ce0114349820d00760ebc1348237186237ca349c35300c208341a3831f195e36941d7839f01e6479405888d68ce31a94775407589260d9c3388075041a00ec1a9804900c21a4c7758da50d4b09447fd8eb88d270d4c106849306ce19c403a80611b6e00ec106849306ce19c403a826907d608dc7784671841a042e0df856880eb083401d8353068e0d5418f810b01e602c416e8049008a01842758075073e09a412081e7265e337464f807d197109066268a5080eb011477483bb06fe0e041be8075048a4bf420784150a7a307c7f886930e5619c463b410b83660d4c1a380491ff60904087810b082a4782120c0ed07420d1c18f82c505c61a7c3528f530136086667781db04320902365d43f0d9632c45ce46cb89e213bc5c1436780923fec1b391f501da011402483a1036606fc249820d00760d4c1a38355063e0b8c34f86a50d421b2c6448959147a0a5c275ca4f165a13bc2758a4a949f2cdc5a284ed14ad2566076804500920a0c1f58ad512b250fc04d810f206e103479e8b5915ae0fa46e48c3b149e32c256acdb7050601fc6fd8abf81563bc2365c07516062afc3b390370136256458486cb16021e1456a4b0196020a3c5b14b03947a0a2414b8b09148613bc5874abf957e2c243658a4f15ab2c0c1478b64949f1e143b98bae8d97382403f8dc686cf0a0c249820d06a60d1c1aa831f07760124022836706fe0e041be806100ea1b2c5274a3d9d9e33c2365c289052e2c445838ad514862c3c5858b05161a1b2c3b786151479293e5278569157f50fc65a8b08949f2afc6c5807f1bb5124e106803b063e0ecc07980b1009201142498a4e99e337141268d98949f0d4c03082dd07460ec41d9834706aa293c8f28cef83b6336e94a8246965b2cb45264959a87e256465ac4ef196313b45c549599612256410a4a4f949e32d25a9cceb1a22020c6574aaf8106343a527c6f3149e2abc6268b530afe33cc66e8083193d2d4e65b812719e12abe3798d11195e354c67f824b21f1124e1a9831f076603cc03080b107460ec41a387a70f6a1c8c5578493082210541228cb50429124e18f80f30e462abc1a9806105c202c41068347145206a42498cb51e01124e249801e8e470b84058834706aa0b1437991e5042e2d4c94a8723205e28da5a9c411003d2aee0408d588a57) (ReplayFast.packedGroup 6 0x7dc96381dd06f24b2459543798dea4aec83c801f1fd640dc06b4241808647d40ee835306aa0a5c3658db706a607741aa804307660a8414b86cb063e0ebc162807f1a6a37ec89b91331fe21a545cc4043863e2bfc02140b1848232b2021c043074600ec370831f058a0b940588ce320f10b961e48592816300ec18f8fb10162007c2b986e10b25010e18f8aff0085085610a8a410512290a10ac28f052e296a0d4c3c7080a143423b404584d21a941dd404380761b841a3831f00860a2c9c6824480870d1c1a9831f00763ec405886e1258e07740218c27042a09a461981a9008a449c1a38cda83530e7c7d882c503520c0c59341a98dc20d4c1a383551bee479437a86f3279206a428c85db1aad08561dd938d1981010e01d86e106aa0c7c0fc92c9042a02c40218dcb0b21010e0218405224e007a10ac2ad07760bec11f41dd863e06fc0ee80f305ba08540df8b4b00760d4c1aa82e50ad106a637986a90bb617540d4858e85cb2d34960859083bb0d541a981bf1696085401d81dd0d2e15a42b3862923510a6620286350b2906a68bd8a29035208665a692c083bb0c7c0df80f305ba02c410a8b4b00761b841a9834706aa0e7c10c94510ace15a4269900d03ba164a145c37d05560eea10cc1bf0a5615a48b680f2842b06fc5a592c7068e1db41d887b50f4e08641728683042a13c423983790de60a2c57d8b8d17122d9c5c390df06ea18f496c88ca851713c41a383550c260a2c66f8d17053204948bd8cd1145233121bcc47304320b9410a84f10d061e9c1d183b10eda06fc5a592c7068e479410284930c260a2c14c837916262f9c86f83170bb23f0a1bcc39d0d7a31741bc91cb18a220e464488eb1fd22f021cec70f0e5a0e744708375119e317486f8b388533046c090811f1b0a3a64a148e2085170a641458b3916262c1c64486690c7a2cc2249cafb171a2e245b390df062e176438586bd06ea232c46988cd11ce204443e8753045a19cc396447380764b24058831f07460b147a5821905ca08542788683076206fc5a5835300c211cc4e38b8704220a7402e8ca123c911ce1a9803b259202c402481f907460b1410c82e5042a1a0c3d387b50eda06fc5a592c70dc20d1c1aa849323ca11cc108449380c213c437a825b09260de45ef8bdb09422f9a249cc5d1882128460e437986ea18f48e5883f1f4d096e08d81211939085634187a707461db40df8b4b068e0d5418f82c5042a2fa462f825b166e3d2c629863d0cd1096e1aa81bf16961db41728215068e2fa43d38c5f0d56203c9638c5b17161a0c1d18299062e17641168205041247943798c52842b1a0c3d387b507461db40df92c7068e0d5410a8b6917de2fc41bc825b162d0de61aa8347042a4b1c5f7804909562f7210ac7a7074606fc9638355042a32541bc91e50dea125c6354379863e03cc1a38492842b1a0c17282190f4e1ed41d183b10eda06fc01d83750e221ba446586410ea623ac41c91cb0236048408f83790e3a08548f2471d8dc21aa46618c9d05ba175210ac1bf063e0c0c07982dd01621e9c3da83a3037e2d2c01d86e106aa0c7c16281dd08e6175410a86631b210de63d383a3037e0c7c37983788c834b1c1aa86410c7a1c744ac8bd31912323238ec35306aa0c7c38e8bcb16a2083c8f28ba7053a01740308ca08e3b0b146448f4b161d1ba641b88e714711a0e17282190f4e1ed43b681bf16964b1c1a383550e3a1a0c465883711ce1ba42788c9314722fb2374cc5917ca1c448e586e9066a03d4289945715cd1c7664784f118a91a0e17282190f4e1ed41d1876d037e2d2c1a38355063e0b14341871d0e4613c45998049041e30648f286f5094230f2391c7b518ae2d5402484ab18711c7639184f116aa2f3c6498bed1e961c74645472396662efc62c8be51e96313c38ec6450cd11a0e1aa81bf16961ed434182e504321e9c1d1876d063e03cc97385dd0b8e1c8c2788c190e3a313a391c7a70f6a0e8c3b681bf16960d544ac8c568d071b0435e8c5685cb1e9c3da83a30eda06fc5a592c706a60d1c1aa831f147a0b9456689210d0629dc334864515861bcc8f28a3701e51a0e1a9876d0f6a0d541a392c7037e2d2c3d38a3d05ca2b245668acb2896232c35e8aa519121a0c529804909562a6a341d22525cd0b961aa834706a64b1c0df8b4b0eda1ed43d38a3d05ca29ac5308a6d14de1af438783750d06232c47387531fd218f452d8c8914cd1a0e5358a49148201242558a5e85cb0b941aa834706a64b1c0df8b4b0eda1ed43d38a3d0d062b3c5548ad30e46232c5228a9e8e471c441ba883711ce1c8c3a98a7b0c7a322456346838e1e184c3968a7f0d7a2a9a172c355068e0d4c96381bf16961db43da87a7147a238446d88e3119e20dc45f82e504422054522870f21be1c8c53c8c8928a61a0a522c7a70f6a0e8c3b681bf16964b1c1a98355159e256455446838532437c3098ac515a218f4341481594d6437c53642e591b6239c162831f06aa0d1c1a992c7037e2d2c3b683a30f6a1e9c51e82e514ae2b4c7a583750e221d4c31e8ac685cb236c41b8355068e0d4c96381bf16961db43da87a7147a205446d88e7058a0c7c1aa834706a64b1c0df8b4b0eda0e8c3da87a7147a3d2c02482e5158a2b441ba863d1f4d0b9638788db106e238446786bd148a1bfc1728332948b))) (q (q (ReplayFast.packedGroup 6 0x36da586c4d921992c2e2ad8fa2960f17ec19e9223048d2c168a391588e6b109c358873521752c0e06193d701750266165809924e5296652c8e151c752c0620d926095ff106c72e4afb84363edc3304af587de383a579c41b23ee424a578c4dd24e52ba62328e4294f329e45748b9f0eee2e6a574c77d0f1e2eba53ccba917561de45cc4a35879242122bac5b10b6615d43b084430ccd234e0888019049110ce2198f82919b0ca453c487d94b228d46d246c581462a2234dc323055a3f8a2c2c1e70c2a1b142e992e911a62334449887d0b0a1a6c9024ae78da61632572c6df1c1925de4bb878712e92b7e9c1801921152b5e11d80531eb6415256acfbd045d2b4e01993ba9067494c419444f889e11ba567c32506fa1a9418380d30a812b1e3e680e6958b3ed41cc4ac3818e0db43e84aaf86fa0a9c1dd448b81b6122a555c1a707312aa61b48fa8954f401c1214a9f9f1237a254dd31d0c612a663699312825b4b5c096880110792a5670c811d1af904be096811d025d059e07b8166952341ac03d4a89861e4b82543c4f11c312a1605280a111e92a0e7e7811d1b0e045c6bc421b8cc2086c3334a818aee16c41e4801e94ff3bfc92a8ebc949f19147764a47949e291a53dc74114d929e610786a494e30fcc37483d494df15f41f98f7a84331d2c9608745043129b616e927a94cf1814939465b98ea31dc3c38bfc8c4b157c966411d823a299c52c81231cb604543128e7b07661d0c2af865b14da29bc3dd92c706c929be9a683b30e8643dc91f4a6d8d0a4e2232dc3b30e86157c66c8cd70cb629b43dd87590eb6072c0e380f1226648f2536d2330766157c535c6d52549196e1d987430abe1a449c34625823a299c73281231cb6189489b8a6a8c4b047473a811d1ce6299c52c81231cb6045473486fb0a96399420f846510260fcc42b885510f621c4a1c84bf096e39bc070847b006e29b432d874b0c49196e3408cd919ae0e3c1d5879b0ea239e48998a6a8c4b29b43b6865b25f63dfc3124a6d9cca02ac535465b884e0f1437d8e650d021db40e081cb14da302462a8c91052213f46f3865b179929b63b68e650d2a10fc61583e923ae01e4535c07f1bad299e52c8123023a396c04e81151cd201bc73b874b269a4604739868b0d0e39d4992865f1cf639e47dc86fb0ea2297e02e8bae94bb1d0c52dc3b320bd2966094811d1ce1295e111930c94a731f463f87871805294617882ed03210b4e05282d2949f293c5ba876f16e5293e3bd87751759291e5d88b770f0e2eba522c14d00d1290e33b93c49483104c2028634947b104c20289590c6928e600b804e946f25646314a298db611ba4acc7370e8e40ba139c1db04e6443a299c53324b9059e1b98fe102ce201e403883c91d70dfc0c848e389a64b72465c467077a13d443f8883105e214c2f490e9212522fe07284be9167098c887486f8e1e0cd23facffd0fea424a41fc0dd273d1fce12787f31d5120569d2808f27511816302833f20b11fce12587f31d12467c2fd805b05063e840eb93410b1602c403f8dd9255e0cfc018905d24e640bc40a48398126054416e846b0181205604b801e90270fcc88247f38fe6092c74447f383ae1fcc100480f901e2b443c08ab4901f1dec3c98ab88fe750549b692751cb64d042fd8fa107061fcc8cf82cd05ae0d3c63193410662075c7518e251d36203c010808d08ce4f7a407cffd21c6330c04492388e8b10543a29172831b4a1c0c6460d89861084306872b0a8e46d445947238c4203ca38ec5f50d0e4b0230dc5eb0cde0fc430d46e9a23a215a36bc41f21ad1b2e8bd91dc8d7b009409084c923dd1ade39b86b88d6b17d42b1856908861a1481840e380ae038a356c6ad05420a7c54846ad94a60a8c52346ab864e3f32354c38921811a961c493a68d071b2416846698daa4c3a171c6d706420b8a06ec0dd1b35176e36a8f9a8bab1c6c7e286348b1f1404237452b8bd610ec43742c985920b1c8d181dd233e34746a182690b1e01bc295458f9966176c0ee919f1a86347431d826902821ad4353866f0afa17542c986ad1902167c65e858f216232922c7cd4300de163a320c41f27e5176e0ee90131a9117568b881dc8b1f01f4672452b99ca01f465e449398164f0c6094473836e01da0eed19f1a0a02ac17a4141a33e05040ee86908283467c24991711a86050467d8251195105060a0826908e632a4249c2c9058e468a239ccbd233e350c0a0807d19ca01bc68e4379963a2d5c3ba87870f1a31f2115c6bd04561dbc40988d525cd090616282cb1ed905060a0919f0d21077688b82f4828307740a0831f0482404c917424184d2090218fc379245107760a0868703b905067c58d4302820c7a1cec5c513e105061ce8f8f1a6634f435a86a70d6e16340a08d1d199a11dc2be846717090e766728081197a0de68e78d1c863f404c34b86891a1509068e78d0483bb445c91740438a6a0e3406d87670d62124201dc1dd00760d4c1aa831f058a010c1d080ed1f6209042858379238a41e21bcc50b0dc211d41e3845122d1090602180ed08e20b1418f834706a6010c0d983a101da00ec7d881f7258e07741d783b323ea0de49648355073a090476f8ee90d9615441d1805d1ace118c59a86fb1b510e8e5508aab092e2ad21cec2c5063e0d1c1a9804303660e84076803b1f62) (ReplayFast.packedGroup 6 0x87c0be887901aa1a3c5888ef70282104400d827d23b62aea13ec24f04fa020c2c88e9d1d0e256a55dced71cc63a4408c86fb124509f600b840b00fe020c670827d1bb11fee0be93af043e361c3fd868f1576367a13ec079250e09f49d490569577005c80f8aba8ff7104c00e8bc082fb104c00e934f08260074a0d80d510f22d945ba93af0822006c3fd8b67177e044408681b7169a05f450089ff0ede28145a7c52f105505f69d7821f01aa005c2058edb075205f433d8b4f1b652efe06a887916ce2d949d7821f0792006c5e58b63068e03047c68bbf178e257a5a6cb4d1b612f2e9d78a83075e11cca274bc7940227bc00e8201082618546d98ebf175a092c0f58ed912762f0e153824297830aac1214b8d87920f145c64bbf9dee19ec77a494f929e26f44f9942d13152d264f786151401290e5a48a4294b30f2400e85910b1a0b7c0fd407594b201d25a6ce9d1a4634946768119024e39b477e8341169a11b48174bbd84422ed600b83c519a9279e5da8bbd13d61dbc4f34bbd8ef21e145054bb5940e28243b989e488e7005c205847297630d1c1234baf8502090a173c4ad139108be1e483c50ca63d1a114c22f05ce08a25d6cfd303ca079c4c14ba99752282c3c089e697531e343ba89ea8b6316c4503879313cd2e9e209801d069e091a5d2c49713a12e7e2c789c893ab3eb4123458f8db6163a4acca090eea281a31cc0d50b621e1c3ba8de71411177606a89ab13521dbc3c289ad1bce26822e9d31d0c71170e24b899c8b631e1c3c689e4869724143c388f885ef125c4cf421f843e3bd2142c413003a090a10fc34b0b860bdc4ea821f0c4e16c41e4801d078a27e44f889610b5a084c329894d03fa25d40f382851d6916c617b821f0282170c1a585dd0ba616c43788958971b19442d645b18c4e050406a8b890ef62a642d88949171a474c34a4b8d864600741aa8201200d2e261e483c513fa084c4a84a9987920f144d2821312791776313814113da16c63798958843f0bdc1e283c90b86275454c85dd0b5a194c2d88221003a005c10f45dd878a27e42ee83f5136d2a664ea82f70b86035454c86fb13f12a661e483c5153216b25bfc3c9078a27b4109894695330f241e282130ca225344a7876f12a127561e483c513aa16c41778708946f253c3ba895093ab1bbc17b814112b2170c06a89fb13aa27f43ba8879134927562e189fb0dde0bdc0a089d5134a2a6451b49d581aa0f1c1e2878d13c22cf497d8901138e12644ea8b538a52122251ec9f90b9627b217bc34b01aa2dfc06a8b750b860d2c1e48017078a27dc10985b105ee0bbc17d8a3d16922d4c4d383bb12b22d940df804a8b8703541a585c316ff1a0476945c381aa2e245c685c30df627fa5bac413081628845bf4b35966a2dd44ff45c3947a2e7c19389a70b8624f25c6cb8908261014a218b8916a616e42db89fe96a70e3c1a580d5171a2d4a5cfc32b14792d4e1e389ff16ae27c43408b591a0a341c5a94b8d8df603525c3c6f10e2a40ba341c30b0d050e765c3839d13692e1e2dd8b8697130d2c5c48413003a090c13d8f8b289d2e2e4dd89bd0ede26fa5c4c34b0d2925de4bb896896f72dec4a746398792007431c86d30b252e1e2dc89ba96ff0f141e485ad1a363494694859f0cea27da5bec01d1f724c740fd4b758b8e252a51ec413080a3f2c7e686d30c5d25f61fa89b886970354209840b12fa34941a58d290d0e28821a5c3c51a361bc437783050de61044205801b0b3e27e44fe876f0ef61d444fd89a51a420ebc1a583571caa40324bec413003a28f45ba91ff12f92dde5bb89fa92fb005c84e8413080a28f40a089590c6e0f242c986d30dc20f1434385ad07ea255c49f89bb12fa26dc2e381e51d8d2dee49e878712992dde4fc878713492dd61e283f5002e3d525b9c99b13761e1c4de4a3d85060b2451e4b6986962d8a5abcb57140227fc3c389a696cb2d944f289e70f06278a5b3c92512421e0c4914b6596ca28043c78a0696cb1e243c289fe96c7104c00e824696b32d643bf879114112d664d6877713512d5e5ab89ab0f0626a25abc7910f16281a5aac79113c92d4e9a4871524e52d465a884af093627625a8c9bb093a26c25a6c40507920f1c39c931a9697005c0264b398822102c95d8540966b16fc2e1894c95ab1b740ff40d5a75e03546e08ead010601f477482691c0902d628180b508e1290e4f789470bb227c206ac0d51df50c5e18b8ad48e6b1b8c23a40d58e6a39341e2801701a91cd65218ee9275e370403782c9166a027420f8b39023a052c7988d51078a3c4c20283c70e6a40bc3a48fe51e4e122423f891896730f14789801b277a4d847028f27166f00bc1f694128e6b10443508734966b02745218ee9275e37040378f311e3e04a42338b350266104c20283c7122e11dc36f86db0c6d2cd678f8e7b275e37040948a431dd2107c1e28f13075e43741f78f2c966701fc7024a43948610148fc8dc09487290c00b807f203e3812521c2830d2a0f141e485ad1e263cb45218f32966317ac9f69346965b3dd427c4b2b938612cc4e54b27802e4aca259c3c7078a12cc24e88fb2486270242fd12910be2ca2591c3c7003603b494845178a2e249a548d05d15212c766d388d91ded2c5e1628a35067e1ae2589c03700661232588c2f11fb92c3e6bd8d6b023e)) (q (ReplayFast.packedGroup 6 0x125c47c92bb133d141606a821f02fa079c4e886cd135a1de44d08501133a029428249d18282349c4d387498cfe0b22366c6f10d9908be06a83c70ef61e4411786db08e908be3a481e7022a101411781e7022a2506208801b23b524ce08a8405045d1d260f38411080a045428483c9078e006c3a48505124a1bc47a68fad0e7204340a08cd3126603dc4ca4925939e02944c6450587920f1c49241ff83ce04540be80d507920f1c00d89a903fe141428089cb174e262406080a5124b33245a64505878e28a410f80d503ce05f44d481ff022a1044202801b0a0a27fc5ac91cd1e9a1b7408680c1045d1416209801d2376272c10f81e7022a007400d874d1f921b744f8898901820294100896103d638b2117c06300e907fe08a8411080a006c44989e50de21c544e98141205e1b6c36e85090182272c4c484ed014a38ea0f3c50503fe079c0be821f01aa104c1e4822f0b1a1a8436c8b57124a2564a0b8fa0924b087c06a8505045e0f242c686d903ce1e1c5f2422f845e07fc486c01d04011e561e48ae68ad725043ca877f13d514165c981ff83fe08be492890c83ff087c0ff856b0a0a3bdc1178a070c2a2582117c56b03fe15ec282890d045e03540f385b10a061b940be83c9078e1e1c3bd8a0b1f5a0d72282c56b03ce08bc48680d50a0a27444eac9d316aa278a4e9c7950f2627fa4e8c0d503ce15ac486822f0a0a224c4a7c6f107920f1c5e7494393862794256849711fa4aec4e84893912627ac3bd89e491271e4c3c08a088ad7224c2b54941940a1e044f148938dde08bc1e483c70e720bac7e546cd87920f1c39c456b83fe15ec2b588770c9e253a2b5cbbd03ce03543c6822f121a193c4a28a370a0621dc52c8941127e12544a141ff83ce08bc486821f01aa0f2400d83c50ad607fc36689fb13e6260c4a3878d0eea277c4fa82130a0621dc52c89ed167a27144da89d311fe02fc5e546cd8b2227cc3c389f08ad70f24282856b27ca277c3c989f08ad70f241e386ef13f6277c3ca8bcf13dd07fe0ff8877136a088400b909c83ff087c2c841e7843e07fc2c8822f121a05f44d181e70d9a26ac2828507134226742b5893d21222a9a2b5c17d13461b344d5821f03ce3bdc0a081ff045e24341e483c70ad61ce45d68cf48d9b087c77b817d16a5161e1c58657286d079e0ff822f121a05f410f80d5134e161c4d58b570c1e3afc32781e68b0f104c1e4801d078e14144d0877d0f1e26b44d486d113a907fe486801d14fe07f40be89a3043e3bdc2b5897b0d9a07fc32789a88ad70d645a989aa83ff268c0f083c9003a0f144bd81ff25be084c41289a5112616e42b58586954f129c4d44a7f921a05f42098a7f154e0d3482c4aa793560354209801d03f64c744d48b570ede26b45ee8fa094ff104c1a89058845f2434117841302fa29fc5f389aa94ff05f410f80d5154e16444d18a7f0e563bda0f3c93d03ce25525beca59133d2d4e30a8954954f2a9c06a821f0e4a05f45ab8ef70e5626a43b789ad1dfa2e344d285c716f608e434b4aa79f72247600e8b7d040108be486891d045d29661e383c516a5247606a878b043e104c00e891d17be29641958aa717d327ec4af89ef0c2a3bda52cc21f13f6035477b872b1d7a29644928615175a251a52ccebd043e27ec49c8fb91759247610f801d123a29640fe491d882600745ef931d123a08025efc0d50f0e1c940be8413003a2d5c5ef8958845f104c117890d17cf00741a88246845f08bc5f2c0d5140e1dec505817d16ae104c00e8bdf84862f76209801d282e1c7c1234bdb802e102c03b80790cae379a5e5c0a307b238da5e3c6d508dd27ee1e489fa9727087c1e48ae7003a4b42117c01d045e2df4968422f921a087c1e48925045e27ee3698594924b104c00e891d869a091a117c91113e6258c0be821f01aa104c00e898b0d9a3cfc0f588251d7e224c308835d1402090c19f822f172627ec2b585870b7a193c51b4911843e104c00e86d123761d32486c17d043e03544898bc7121a248c488878d0f02249449386d10e2a1d32488c90d124624447dc890e9223246c4868923178e05f4489821f078e006c166830b123a23cc05d8bcb124a1b4423b874d239a245c38c89270d9e3f44488944b103d2f2e166890d12462f1c0be8913043e03541e483c70e4a1dd4493835f1dee3eb439586d51c76028c48b491d921a2cf4491490d978e05f4489821f01aa104400e80170816006c18a87870f261dec3c889251236249c49091cd0f3a3d3438a8ef71f921b6c36e807b121a0434485891d0182243c5e58bd3834201c46ec4bcb86d610140ca80630b560a4403883931ab237546f98dcf108e13244118f3f1e0d2f1e0be891301aa0f241e38bc71796248c3bd8791124e24843788bce979705f44898bc701aa0f241e386ef1796246c3ca8921179f050439c4bcb82fa244c5e3933d11e6140448b8411080a0f1c1e2933105e2123424c8918978f03542088405078e006c492850f0f0e248c3348fb90daa2f0605d8474977f27fc502876f14012dd64f189ff094e27220d4c4110daa06a25a6ccc70e712b5606a801b017603040df866916c92aee00e86d915a928461be8a1092b7183c4ad47fb92c21e0c4af427d8cae09220bec21f02fa09f41d786968d1f104c00e941a84fb104c00e941b02fa104c00e8bc10ff6) (q (ReplayFast.packedGroup 6 0x38ac70f8d6511ca049c127872e84930c2419182d103ca25320b3c33300f60354196876f13521d3c1a58bbf13ce104c00e831b02ce0a2c1a3824882cf03543b78195036e06fc0de8935120a248c0638167068e265a0b3c70b078e0f140b385130a3e12244ec436b878e226a196c0d506661d3c1e2836b139a281c00b887717160cb4026436b81aa0ccc3a783c507ea2e2c19984ab140d0d2e3bb8771140d0cce43c874f00f604ac06a877305d226742e9832190ee268c1e5899a80f70e3c593807b10ee281c06a8b73078a0c8425589cd065b17fc25089da8643281c06a8b73096a241a174c3c7003619a436a91df05d20c845e0419b937e27d41e589ce80f7066c03d864f033601ec194c877002e2cf402842e9878e140c5e3425592e60f2c4b6422f92620f2c49741a587920f144db8213127d01ee06a8787071e248c5ab873500f6265c0cec71f282e0a1203dc1a501aa0e3c3c3819d0696035403d80d50e6a0e3c5ee8b5680f716c40dd8935071e005c205897700f62f4a0cec70f057e0e3c06a87870b621cd412a81a5126a0db45ab8313033a031c11787c5051b0824328865716ee082c4bb4209840a03545ab83c9078a16d45bb820b041225dc5bd838b25aa0aa4289828100d605a4403833284ab03545ab83c9078a1bac3768b7713b219442da852905f61da2117c0d50f0e069449a836d10763ea20d2c0d50e6a16c41c78b570f0e0f141c681b10c722d3c2978043238e195c4cb89d916ee3cec4bb8bb3057e082c0d28905062603243e2883b25ae03d40f3cbdb0315069606a838f16ae16c439a852f071a033c5ed8190833703543c3838f003604540f3809d05d22d5c2d88735033602ec4829139017a25640d2899706d2095449a838d0a5e471c1174255878e03dc09684e508dd066e08a80d505d216c439a8779071e2d5c04e8787078a0a3449a819b065a0db405b85ff13120ca44ec82bd06164b844cb86ed0196207c410871f10561f444018845282e144c0b4839304aa25da196c19b013a045400d80c113962564278899706d203dc09642e9822a006c17486691f720302174c1150036507a117cb77045e1bac08a80d50b621cd43bc838f16ae02743c383c9078e13942368fad132e0afc1b48329016e241418981a5025a03dc49a86391062195c4ec89770192082c56382e88653027408a801b131202ec18592e1103e20dc4378935051b0e340da9430845f1bac06a87350b620e3c5ab8787078e11bc7c486e32392505c4c489d912ee0af418592e106d6082c40f87d1019624d40ffc38d25f1079e08a80d50f0e0e3c0958411080a0f140f3832d03fe143c4e584f11c82393c1f783f516e507fe06a878708e207fc117898883ff045406a85b10e6a1de41c78b570f0e0f241e383c5057a0c2c970881f070e0d2c2ff89d908ea1bb435086df282e27c44bb836b03fe2dec109832916ee0a3410587d0870f0c2c97088270f9a03543c385b10e6a0f1c0d284752392276406480e6865b3ee408a838f06c9079e0f38fb901aa1e1c095822f065a11944e5432d878e0bae3718476845f04542088405078e08ba0f3c11501aa1e1c1c7812b082210141e483c7078a079c272850d0a1e27b45ab873513121de415e830b0d92027c1a585ff13b211d437686a10dbe505c4f8897706d607fc5bd821306522ddc105828d0fa220d440f88db11421a0c2c185810e5e1694387863b070e265a146c0c5019603cc0da893483ff0dac376830b057a07a4103828d0d06207c41087d1108a03140658393126a06541c6942e83cf03540f3847103fd087e4c080a5138507fe59e817c83cf1e1c4c480a508e2272a0beca8512fe027c47d412b81aa087c0f3811503fe224c3668a2905d627b477b812b14161cac71d8471124904ae10f81ff01aa0bac0be879503ce045451489ed0d9a104400d877506de262c4f9830b065a241c0d2809f1c464bbc413882110022114499839301ea04340b6942102550cb610f81ff01aa224c175817d0f2a27cc366898b1452079c00e832d0cd227343278adb014a28dc0f48e2c82fb079c08a81ff05d628a44f686cd02fa087c06a89ab12f63bdc3958e3b013e029447c866913391dce5d489ad13561dcc4d0477d8ad626b43be89a685d724440ff86ef03ce0454208840507920f1c99882eb0e71244648881fe94531b340ff81e7022a006c06086690175224e44981ff03ce045410f8411080a1b4438a8b870e9a0bac99849ed882210141e3850f0daa11d2449c1e70d9a04540be83648d9b3ee40ff427d912641820ffc17d01aa104c00e81ff16ae1b344d489ab0ede26b413e87278e3e505c121427d83ce04540be86cd01aa07fc4d589a90f0a26843b789ad0ef2087c5ab8ef70e561c9c209801d13da24ac13e85dc93db263c08a8411080a0f1c07b83351cd620f41af850f100204bc0cb889b11f11b360f38115080a018c0f3811503fe05f41b281e7022a03540ff85b10e6a1de40be86cd06c225661e483c705c23eb23bcc411003604445a7810c8e6b25643c3877b14151b3608a8411080a0f1c03a822f8e6a143a0ffc1ff174e079c08a817d01aa006c1e2822f018202ec36d85ff0d9a14043bc87930f22224c4f189d18de21c540a0902e8ef3267c24e89a08d9b079c08a801b0182141636d83c708dd08be0be822f12f61414238899d095a) (ReplayFast.packedGroup 6 0xb4a124c55911c508b618f82c882171bc40854227885618da096c77f0259018e0728062843f0094a234209883a16aa103c4530a65010e3928042840b0aa42c341ff858a48820f3c5c9097906e620d8e8283530084612419d805234220ccc02b19ed065e20d91ee826b04d4820417d80423d3a0b4c2f11c21059e2048716825f109c876412d8cda4e82089c11b208d03de08d8818818f04948a9407b886e1332034c41d26f5018e01491a4808721dc03d8069008627fc4dd812b01aa104c20283c50ff618d43098f0e808701a400b804f0086018c06a87831372031c209801d155e090a063c325096a240a034c07b0086018c03480d508220f1c20583c514720c8c156869b16220eec5048b8b06fe4d8c24884a113b903165d68947127607ac49c407b90f2010e59380d500f6018c4d487851342010c2b3409f82be396a021c07b01aa26a43c289a1008625ec18882bd00d226b4294852f133e24ac062898f013e06e2062c0cb00f626a437380d516ae01a44d683c9078e1c7c7d6918d282e18ec328897716ee0ddc1058809113e474424b89a30dbe267204fc07b00d226b406a89a90f0a2684294899f0a5e027c05a85c2813f0cc403d892b1352031c489404380d201ec4d680d507920f1c7dc89a90f0a268404f8913018a3eb4021899f01ee14bc4958113032e23e41b585c281ef01ec03489ad00c63ee44d480d50f0a268404f877916ae03dc0f3892a81ef0f1c1e4806900f626b40628fad1f7226a406a87851342027c4898155018f06640894043878e0f24034807b135a03147d68fb9135203543c289a1013e244c1e2852900863cf44958113032e23e2062c07b00c63ee44d480d50f0a268404f8411080a1b8c96d409f80f601a44d6809f133a26a405cca5905ed027e1e380b90a060baa031c07b013e018c06289a1167a23e497d84a913390316031807b013e0ba403489ad14b2267c59e899d093223e2031c09f0822101400d8327018a0ba40de81bf08e6143c05e83af00c62d7c0634063880a018c17484110a1e01a47dc89cf124e263427880a502cd031e1d783a1037a006c17481bf036e11cc19386ef002e296406f8307040a04b407b8fb9018d03de17480f6825b104c00e9215231903de47b89910932264a063c01b017a104408680c7125223d4487897f01ee028454340c7857e006c05e840500c604bc0be816709e223ec49789c1061e031c54483730259059e6e98d6c825f0afc48b890b11e624641b9830f018e1b14096c6ed1ead0316062809f075e4ebc2e98c6300d2104c2088405003a091c1a38349033a2474286892713d625944c689f509de07ac46b40c588261044202801d048e0d24286809f1f72104c2028635275e035403480c5013e006c1b1891d15aa20ac4fd81a9262e04b43c4895f124227bc51f86150d2504b64f1891b043e277c51f860f1ca10316502878913d5027e04f83af013e035409687850dce01a403d83c9002e2d5c4d689a1025e23e418c8167131e0afc0b485dd03620e3429781ff0c76195c328868704e21de40c986a112ee2ddc2c680c506e2082c4d18809113e47420b4c07b025a03543c289a1025e23e40b3898f0e1e0afc18c8069135a027c14186e7032a24ac063837302d208241b980c7057e0c645ab82830dce3f5c404883b1022081c49e82a91f5625da103c3190df608b20b4cb570c76195c328897716ee01c412e416780d201ec4d6882b0a52059a097c0d5025a1e1403d89a100d226b404f8195082600740da81bb02263d748c6409f81aa04b43c2819500d201ec04f8b57135a2684097871f105646345a794170a2614a431d8651125625dc4cf8b7706ee032c105807102d2201440d825e825f0354096878500f6027c4d08069135a0f140978043036a267c0dcc4a511f104be03d809f01aa04b43c289a1032a044c0dd88f901aa1e1403d89a100d204bc4d64167894a267a097c4a516f9044e00d8411022601ec495898f0e1e244c19a80f7107620f44118801025e1394278899d02ce23e41b5897b08e20c4404e92e082cf0dcc15f806900f626b406a8b57018e0a347eb409f81aa04b43c28413003a027c123806901aa059c0de8927033a2d9a0b3c3491235027e06a812d00d22d8c04f89e7033a2d9204fc1bf068e06dc14280d50f06065404f81b9126d027e0df811500360d1c05d840500c603540b387fb130e240c02e809f1ad506e64848319018e2424103898c82cf0e0423981bf002e195c140820f009504b603d8413003a26a45d8807b135226241138167025a2414544809f0d1e248a096c0d516ca279403d89a900d228240ca8411080a006c0d981b9126a0434491850d00c613bc0ce899706e603dc54a809d0259059e06a807b135201a45048989044e2d94209801d103e20dc0b38905036606e449a892310de1c9c4cb416780d228241e28167018e032449a804313b1059e41387cd13120c3c0ca80e7013a028c04f89cb1246052c238406980f603543a7833313ce0d2c5df832d0ede26a40b3898900d2089e0ca81b7037e06f449a89051246031c1878207813e4b84563882680d303543b78989040e1c2c0348b62840f1b2414182ab055a25844ba894d040e0c340f282d1104a2044113406986f626243648405003a006c1dd834906460c944b08069124625340fd8905017609240f2809f0f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c4ce40a5803603044e987930f3a272c491898912ea13b405282911c6909761a5827d0086268448d89c313ca26040d383150f2209744f188210f3a21144b88291105101d61a5804300ea268448d81a7072e035438283d986962684021827d13ca2e1c3c8814113c50e5e1a589a100860f241e3876d0e8208b43998b870de61bbc4f589e113ca0dbc18a8397108e233c1ec858d13bd0f6635f85b90dfd01d602183c9078e0f6403a834b0086035423b827d13522e1c3c78141134d11de382804287b3010c1ec80d50e0a0d2c02189d313a209f2239c6ef0de209f21ecc04307920f1c03ac741045a1ccc5c38411081640241a580b1038e0cd40b682ff060a1bd459191cf00ea348428b891880eb064c8e78074876f02ac6d6439d8da22e1a1c9c04306fb0f1c2c742d58a0a010a062c3c7173d0076110801d03f60f2406286d90b2a189c4c381e512bd08a616a8825102208a214cc3c9078e0a6452186f3050a1b647d94377895a242424b92bb13b90a161e483c5050a16b21a5cb6900850cd691b8d0e864f12744cf431f9dc63b742cf8ee6863727fc24b89d6861b0e640d38922854300948964043878a010c00b8cd485332cd44a489f70bb227e2142c413002e102c00d83c504362a0433040a38146252c14f89a681470a84151893c80f3084c1934043850a0ddc1be834b03c20a6419a8607063e083c03c80a308260f2420583c5061a0c6c1c9804313fe16347c68afb0d3e1a9c4e493a9266612b406889028087010c3b6841308160f14309839d0cfa19bc57d8ee687270c340f0804307920f1432e87a700861db41c9839d0c26261c0c789fe873b254c0c789608727181c1e48f8d16ea184c4ae85bf12c10dde1a581e105320cd418f80430eda0a1403c83c9078a0c3418d87b90cba0ddc309898713fe27dc0c783878b8a25f21bbc0430eda254c4ae895f12c216fc0c7437186d2426c554436b80fe32a21a5c079066a181c2c8830c85330cd403c841307920c340fc86e105310cd60518335275e0cb219ac07914810cb660f80ab1ded0c9619289ff064f0c944fb85b913dd0c9651e85b70b7e27c218fc07914020c7c05183c510ee0c9c4de431f853a258a179c08100fe3622146cda300fa3a4a03cc87700f226f414689db0946128424a8907140e4ae44e6428d802e4aec02641b3965606cc25684a913c906ce47e828d1209069620883c708160f14244848d01b614f203cc3c507ea06cc03c874f00860f241e282130442028c2028017034a0bcc18186ef047e1eec0268d41064a07e403280b103760d920d2c0790366028c18f81a5078a357a0d2c14107920f141098221002e06944cd8335009a233419643358e9e104c205866b12d60a44527432d8e9e0f1c59c892d1e7a26c428f8f20863f050403c82210146005c205831f034a0cb431d86450d2225ac1078b4b119a3d7c03b828106670e0c9a0432d802e013403c81b301460f241e28213063e266c1b780430eda3e9c3a7841308160cb4199866b1dcd0cce4778eaf00861db40a088cd125a06841cc432d8536255a18fc3f1078a4a741e28eee836721dc00b80a3009a010c0a0840b050a4ebc18f8077036602c4466431f8146005c026837d275e0c8c803820f0f6a1ec41e483c5042605042098411080a0ecc82c833d1d0202c41a483070a1a0c7c074820c864b0e745bf89b70ba227e218fc923123e171448a4205841e4cca03cc043078a01e43d887b50f4a28244f583f5095e26fa03cc079078a08841028b8907ea005c1e289bf009a4aec94e89dd07b23bba102c3c507ea081402187a30f420f241e282130146005c0268325063e27e425789e0863f0c7c4d484af13410c7e1e2831f12ea0a44193d29d1da50c7e1e285c51dc60a4495d831f12dd0c961e289bb1366129c4d785ff16a101e60a08017081601e403b8877064a1bc4466804c864b102c00b807700f20f144df804d0a3623320d6c325035606b44d0432591f206bc47e431f8b8a0f6478642f7841e4e8a173ced30b063b92051c0a305cb2ed4209801d23fd028e5da822107920f1417b821305ce028c11c8325063e01241728a3d13f20cb448042e5882610142df85b713e218d42c840a3976a08e42098bb5003a2f0c5da82f706360b941738413080a18bc1868065078a0f241098221064a0c7c0248b3b0506006c1348237144627cc47f89a3014606ac17183b71b1d028e021876d11fe27144d189830d8e06ac18980a285cf0b941e283c9176a0bdc1098413080a27dc17389ff063618bc4f785bb0afa160411c8269046e01946ce431b882610141e486d306350b9e1e283c9176a0bdc10989f70b8a16e44dc89ef04720b9a172c3c507922ed417b821304720c9c4fb82e513fe17142dc89b913de0b9e024859312061b7c17342e5976a0c9c11c82e50665028e0518ac48667104c202862f17d22802196c5930dbe12b44e34327976a0bdc1e283c9042608e4110832510ee0c7a192c5c10bae17344fc82e516fd0c7e4db85bf0b6e26ec17289b4863718d42c643199d5e0e5217bc2f7082610143178f29061b0c344b1895b12bd0c365a486130c2227ca17ccdf51bfd0bde5da8413080a18d411c859085d7033c47542e58da60b92169c3ed174105a617c8168857f150c3be42ab8f462f6a146c4a7096509c62fd91e284bf052c312425d8d9e) (ReplayFast.packedGroup 6 0x24340d681eb12c106b6021807502560b245c386d113e20f2c205801700363d3403b81ad058206ba0f4c20b0c7e3efa0d7c9f100861c5403a840507161d94032896121d618446ce41ad8086006c7a6807502560b245c386d1126a102c00b80771bbe3a140388975071646fc2ad919683570f241e28212834f007403a80d50f22010c05080c5034a0a8c1648b870da227c44c48abb285625320d2c2a300ea03543bf801b0696010c5ac89f5131a0ba499e89cf1212193c0528950818b007403a80d500360d2c02180170db203141648b8716b24cf498e804a818b0d2c151829d12a900761a589a7003601d406a801d13fe1dec50280b51392296418d40b58726006a00ec0a1130e01d400d834b00860ba499e89c9120600744f7864f0146252c052c1e904510076021801b267a240c03a82e9139202844c3834b263a028c4a5801d0451028603a80d500360d2c02182c50dba2e1c05089a7140a1dec68189fe8143010c36e82c5170e01d406a801b0696340c5ac40758086006c3d787ab014202d436e81ab034e01d405283150eda06941b780c5072906ae2cc83c9166a0c940fc8592818b210c4738847119e01d41b780a5062a0284021801b0f5e1db437f86990d821d4c31e80c4834f01d4021801b0f5e06ca0d2c0b500ea029418a801b00861e7c3d7876d140a0a8c0d281ab11aa3abc1cd81a706b2249a0d5c0a50142006c021879f0f5e28142df8075062a1db437f86c106fa273a0d2c043016a01d400d879f069e097205ac0a5014201d400d80430f3e1ebc3b680b5140a26342df82a3231e2354757889713320d445558926816b010c00d87af00ea06cc03a836f034a02d403a836f014a0c54050801b00861ebc3b683c5035626540d6839b108e233c1c3918e835b069c1a889208357029403a836f062a02843b685bf15b902d603a80a5062a028400d80430f3e1ebc3b6898712f216fc05a82e50d321bfc46a8eaf0736069c1a8890e816b0c5447688ef119e3abc37f839b0d82069c0d5897f121e02d447a41a580ea0dbc05280a10b32006c02187ab0f5e1db438881ad130e069416a41ad862a0f2444b8add108e0c9441186d90b26078496f41a5862a0c6447740a5814201d400d80430f3e1eac3d7876d13fe2824151863d06de02944c481a5132e1c449678896834b01d400d80430f5602943cf8a0901421ebc4ff863d0546102c20985990cc21c64163898906160dbc3b68413080a0f241e38961072a211c421882311ce3cfc3a989f10d321b6416886b903c234649628594814b006c021879f0f56282405087af13fe18f403a82a30eda02941a78996814b0dbc388875311de3abc1ac830c8143006c021879f0f561ebc050828513f1028600d80430f3e1ebc050828513ed028605080a50de6010c1e483c7057d029615180748143028403a83150036010c3cf876d13fa0a8c1b780a5130a06941cd8847119e1bfc360837d138d06960d38359123d029618a8adc8143010c1e485cb0bb22dfc36c87410b1901d6021801b0f5e1e7c1a5876d134e26b43d589a900ea029416282c712f6263c18886c3014223b44678a490dfe16fc54c40a18e220dd41e483c51fb61d4c0d2896880eb0d2c00d80430f3e26b43d789a70826102c3798a21134a18f469480751aaa0d2c02184610a0a267203ac34b0036010c37a899f0f5626a428085c280370d2c02181ad00ea035400d87a9014226a200dc043003601d406a87310e7606bc1a583c9078e312c35c8d1d05920a0c11680ab1f1e32f40408ce481430d2c0d6807501aa010c00d87310e7626841e483c702821ae437a832680eb0d2c0d680430142050412d827d13522e1c36d807484b702843b6825a814306bc0d6834b134e02843a48d4284b7010c8488328835f006c3a58042835b0e5c1a5801b0086096c2838369035a0e440d782c9073a02821b4c25b072e0d2c239801b00860f241e387390036052c672425b872e1db41a5804306d20f640a08ce50f5a096a1ecc0430036104420285090db60d2c1cb876d002e2e1c050827d212219a402543978036010c3a180d486d3069c0d7891a80371014032801a85cb0da44c3401b872e0b9400d439d8086250c3d48704872f006c141834b00860f241e382c901420354625873286d3263416ac3c9078a3f6c3a989670c7618f47a3898481430d2c02180a1073a096a15fc2c90e6509761b783691331096e4ea89a113521e3c4d340a1857e15ac4d0401b8036028402141b385360a8c4af41a58c7618f47a389a48143104c5f3407583662cac95d84a71749006e021807500361b6c36881b2803702841a58075035a072c6728043170e006c47981a5093e246200dc01b069601d40d681cb19ca010c0528ceb04b6250472d40a587920f1c39940a180360d2c03a81ad072d006e1a58075035a072c672804308220f241e3801b01aa11cc05089a1123602941ec8b870d7215ac38c90910222251472d829f1d29029602186db0da21b7412e40a181aa0d2c03a81cb035a010c00d80a105aa02f423b86d10dba029413e44778f020d2c2398ce500862e1c2468927139e249423b448d882610141e483c708160b145c386b92072083449340a1869601d40e581ad0086141447c8913003602f44ce84ed0142389a23bc4ed1c4d01d61a5804300ea1b6c39e86d10dba035413e825d014a)) (q (ReplayFast.packedGroup 6 0x69e1d9856081fb1a143a08a5a81430284917833507ae17d4a278f6101fa368c6ad8db71b2e36ec9bb8581005643f442787dd10b6480c23d81a704220a2428392268423050c0768223005616041eb8f6b059a02ec1fa90b6834f1f740178057077e35ac0d38253244e05549428d7b0fea023419890d30f8503f631d80a11ec248bc19a85f5042e084407e8dff1bd6378c6fd8dd707de16041258121054103f6108807f1d6e3b7c07e8e648423050c07680911ece479c8538211047d03f603f8ee307de43f4427885b0a22168c901847b1ea21f742c0843500aa0efc31d812109920a8441780fd0a0f05547bb83c7273e0eac91a40fda44e03f43898816842f085c6ff8deb1bc637ec6e883ef2831085e7b083bf0c0e10d4277807f1d6e3b7c771858107de43f442787dd1ea2216c288859d042e39949428ed124d9085e094846700aa13243fa808d03724864579870f042d02861eb814b0a36141c9a6814b0d0a0f5c1fa92b506ea028228fc02f00fe446c77040a18a3e356c6dd83f10141147e28f8dff270212f41f88a9c8a3f01fc2778e651dc63b841f8885e8a3703b41fa902500a642dc01a91e7047d145e21184c90242485a289d0491bd5142611088e88a0f17d4960413181da234409890a102de421a282c07f1b2d140e75b80811d1113c66188dac85e70fb4160428d85e60a32050c0a100fe13c2050cee11cca028477444f19b7235ec6e080a1899e0282277cd6b00fe38ca276c4671ba1134601180211c5d13366548cad27f6356c6dc93c11b59128e2a984a284f717d480f801504f5027e0ad809e897b37fc37d8e04896b125c00c8b5c896746cc73244af8416378a255c17b115509c609982708953151c6e044a7a84e2ca2252ca47052a303c9ca8c10834f35ac6db926d1af62c3c26481a6894711840cb410b821614ea250c7390d720c1c19d8362893b08e4988449785ba050c05d449581da47a2248c14316ba0b740769210891b203c546447981da195223bc427264511ce2369172882f49f40a882dd2689104e16e81d70c0241649c88fa124f20cdc91a832120f2205418c80dd01bd1046230857d0799102e343840584724d0a1b7c4270d0a0dba159cd0105650ff67d2934114aa453a1ecc5f70add02d605a8a808797118c45f43c98dfa1be441643c78bf64c540a18243003200540ed91e7078d0dce2fd926c844b089437e85e6842f0dcc10b43b98d0a494215ac68704ce41bca2082b50aee0e941dc86650cc6110c38f8766878f3d4c7d743c5875e2c2a132c26524150e760a180ee87371344420427784ee05de0bb93d4872f18041684395812e4ea21c9c60104ce16a21c3c591185d0df620384030ec205ec2a0437783ae4e449c2801720b90bfe18282ff031240321bac4d9027e09c21b7c5f521fd0db6269844505550da62218c3f2011009e0139154869710ac69540efa75a0c1c07793d884f709ec121432980b246ba193c6870e6e470200bc01715a50c9600b90be8643005c35440dd802e037218dc0170e45084600b82108633005c3104317802e4c0218ac0171ec907fe00b81fe8623005c8ec430d802e384a174c017249d0b9600b902c85ab005c7fb42d1802e46f2162c0171edd0afe00b8478857b005c7a442ab802e105a00fc017003d0a663ac8562848b0cdc13b8244850b025c939427d802e00c40eb8fa527064d520cdc7590335097600c808f0f31096e0308239287a0d348114255a3ee0f32117c7610cd508a62bf861a843b4ea4853400f801e0ff440681ec842f23c42f9421388ce13d2105c0171f4a075c9c18275246a1aa441f41e980ce396a0d9c02b14ad06be22b9272835b1fac00141ab802e223a0d3c08d0f8d069626990c4830705540c190c31cb5066e22190528257005c048801e815f02bc76a84651c6902be23084631c6102a628193b2800702bc00180a881ab136498140c5818a035403f8e9b0156376206ace93018b01f40418deb0173473c76940b5802e085c10e801e814b008408e805e81470efc26190808143057c2a590ce80f3109497b4075972e2e542de8afc80d3090c7d0912680870ecc3e0401d8bb20c5a00dd19b116201a200bc01b003a010c43b8017267a013200ec0b5014201d409580d510ee01e400e819b0ef6028c4e5401d808602944a7801c80f301e402140a5816a21dc03a812b008602944e580a300f31b6403c40a5816a028403a80d50ef602941bb89ce814b02d443b801d028201d400d80430e2a3d343ce82ab170e47247e480a5016a01d409583c5045e02e40389112817302d403a8255025502964d784971361028e4dd83cb13e102861a5804301421b6c4ce807502561b6419040a190ee0d2c03c89a300ea04ac00d804313360f2c1be899c80f3007402183c91d1d00761a580a3134e010c00e80a1014627fc03c807501aa1dec5028b8703660b2203cc3c9078a1a9c36c80790531028e050801d00ea03541a5804307920f143408b5905922e1c14c86d904260c92050c075164d0076050807500360d2c02180c5034a25ec4d1801d05d24cf44ce88f90c9e028c052893c803b0d2c0d2801d00ea035400d8b59135202d405c899c834b031400e80a100ea035400d80430f220a8c16481a51e9a2e1c05a86d1139626244f88935057a0c2c0d0836d14b2276437680cb034e06ac4fc81e912ea) (ReplayFast.packedGroup 6 0x360408e8e1c894b2ac45268a63156a161455b4379948e16741bc8455094a0a5487087851825115676f85471dc10c563ab875b24e6455c00f809708aa0c522e1cff10b6917060a9834923e106be58f80371f2a012a06ec43f006e163c858801f035e4532028c43f006e163c02888dd03ea03749d445bf895e032a14cc7c105321ee217cc43f006e163c85882f881bf121406f45bd8ede31e2257c43f00ee4a1c25742bf806e10fc32882bf07d116ee1c48f868b7310fc2fa868514421ad42b183210eb209aa2dbc0d7003d16d632d85b518f61e4460045b58f161e243c18bfe8b631dc43c48c028b5b395c7828dcd1a623cd22d5c43f0b1e05040e08541068e040c35c45a9973a2e6c3c38b6c8b4b2c5458d8b4310962d12115ca4d156e2ad455c8c2d045629ca2a0c43f0906136c1f486510a81168e012904c89bb3d8473d8f1f0d7a3702081c4dd0205167652990e118f61dd45ff4595918e032a2c7c6f519f1161e94380ca895f050421f9107200a194c9ab42939dc612bc6dd429185220a7414d828917710a461498b6105222dc2149c2a305262d6a2bbd38b27f515be21f83890ec209aa1c4c38d0712199a254cdb7095236e22b5d10d0219113622680de87c31d642ae87be85b74aac7c98c750ef62ff2135c43f0cc20f842a0423180260064047823103f60b6c183826b2119124e18392e3273d04b66058493273a04b43c18c108a474bc40cd451fa0ca49dc813451381224c1c06044f18b020dba187c7470d710be6886914c85430554822418d831a01da0cdd0211f16066a0e9cdbb0df637020cdc1d3033610fc17482a103a6066c21f80cb23fa0c3a0cdcf8b0336144c15082f90a3e13c40cd8523024e009403e8dd70992128a291c51f09e2066c6cb8d7b0056132408d84a28a3f0a849bf80ca8a2737ec03e8db689470fcc25144f19f160a842788df083373e2c0cd436f88360dba0cdc2a11b123a8c74d841b1d4e3764146868726fe396c2898ea507e6118435e855103363ab2289ce5b0a13106c1f984610a8a1af225ad3e31f2a1ee20e9cf8b03a60a867c582a0894f01fc6f1436fa126221410942b59bf629d46e842a1856a00dc1508427161a4d343a5871d06de513c28984a70e3a2c3421f84b5083e16042848e05097a37ac1f9868104461ba487e450980fe160420f934d006e3ba47328ee10df60fcc21c854b099e057c87e90bd10ae213c71987c910d2148c23d83e90b3214242f14513829600dc6548d5b195a365c6dd8da31b8235ec6dc802b0b02088c1f986fb0d0210e42a584cf02be179c45288a310a221a41e9852308b6119423d850f1ad630ac83480ed05c2382a253c4a71bc512d677184af80fe37fa1bec025083e017c3ea8853102638bc188c3f3042d0a8615a8311197a356c6f18dff1bf637c4872907107e616046f5824b054234c40908dd106fa375a188c2b5096a3d8418890e50a3e12bc28983f300fe3ba476f855108c21af429ed3ef1cc9147e7b08d971b76368c6db8dc10b02088c34083f308c21bec37483cc86233d8407e90e50622144e257802507e601fc0ee8edf1dc211842618545032e1af40948e65099b0df471943118e820ecc07e8f611b2e36ec6d18db71b7200ac11183f308c2130c2a290fd032e213c08a8f5106220d840f78d7b0662002c0af8100896b4394a2744af80fe3b8a253c07f1d6d0dbe3a5814b269a2c341b786850abe0ecc50c87bd0f82164c58f875b18564b940e244978252129a1bec13301da42849ff88d1012244e40b7816b05b2483c226831580820c1a0f7d0fd10ae202c2c0802b03de0b341b24311a43a48aa187c687288220ac82942b581420ad410ed03b1db9028681080a107ae3e2c0e9c0cb20de15dc343826728823084332415d9f16032e14685128143028488580a11f1617d406584270e3a0cd4a27922f02ba107c01281d31bfe0fbc9a693dd0e96052c8fe8dfd0b12162ca088e0520d22154287887108b612f4a1c41d39f16032c38e944f02ba009420f807f1dc60fbc9a6874b02965044427885b0a3d05760508f8b01961c74917944f066a109c1eb85f51ab614ec0ae8d6b00524d349ee874b029636e42bd85890b1641a4287845b28020f4a0aec0a11f16356c065871d21a200bc21a922f066a08746bd83111b7213340af88650fc201ca065c0a11f1617d42058335289e48bc0658dff1bf60fbc0ae8dd121f6213c7a8934124ca4f1a0aec1e1095d032e0508f8b0816513c1be922f066a01fc76f84971dd2032c20984ee819701fc77183ef1a1a00bc008802500aa02840f083bf0252119c87d884f10aa216442d87ed2406144423d859d0b46129c77083151cca351c0469425019605743e580ad061e074a18ac0a107ae0c52253c547098609ea24bc0a11f16102ca27837d00fe3b8c1f78edf1ec229ec07e84ef1dc204a4253437d81423e2c205922f289e0cd46ad8db706fa13bc237c0ed05ba050c24b84b50186024c2c5846e86fb02847c583d70a7643ec4278f5110b60df46bd88af1ff90df61eb80a11f1614ec901847b165236e418ac315262e0df400980950a7908760a280ed09b2024493f918b2116087229ed3a919a909ee2338029032d028613d83d7056a028229dd3771b5914ce8d98dd68a5f1a7c671451b864a0c1a283c4c901fd085e2c08211883e0a82050cf8b0141))) (q (q (ReplayFast.packedGroup 6 0xd64935856b08b208342038c2d21d63a02028c6310d0e032a020c19b003a0ee4027403f833600749ac8a55077210fc01b858f03b217d4248804108e2013c07e8075015e3d4c183805102ea00fc00c80970402174c1aa83530b5502be21f876102f6024c35c84832671024e2fa87370676040a028d35914aa10fc01b858f03b217d47a9830702ea00fc00c809704021ae40e087370bad013e7dc864f040501060cd801d26b229541dc843f006e163c020804f07423d4c9d4856100a207cc1a983250385013e00e83b90ac2013a03ac2df0e8e1b92027c19b03b210fc01b858f003a010403a8491009d01d69ac813300ea0b7c0f9910d03fe0ce40b7810e80eb04cc9ac820106ca0d6c00c8747067215ac0b593a8809f013c020819b087e00dc02881f3003e035c1f18049057101460cd801d248d013e020801d0772193a020c19b087e00dc2c7801d26b2295402083a1269501060cd801d25d60ee47f8856104063ee416f843f006e163c20591f526b207642fa80410c6618dc17c914d057e1cdc1ac86b908a60fa4329804f042a3ba2027c48d161221f4719404183360074888935d26b2295421f80370b1e101c02081330b3901060cd801d07721584101843f0bea0104027862b06b20e240e3404f808210640cd801d25d60ee47f8856104063ee421f80370b1e15dc20591f5032a181c3188075105619441c5928d07d20fac23d8051009e0384a278b09276a38ca03acff10ac23ee48fa819506f23ba42c284a5069a169414b829f16d9010600e804080a316a403a85ac809f11c40278287015e3124623884b17c1013e5ff8bf7095a284a020c037033610fc2c78a5526b24d2a00ec04100a2013c0cd80412456024c00e823904760eec1bf827f02b900760278093003a0bf4176839f06fe09fc0868037229103762e685cb0aaa3a9204fc09f280e376200ec0412456024c0278037003a415c1dd401d8336010491592411fe2162c04986ab009e15940ec82f9087e00dc2c781e10bea0a0c3438f8b04d20ea419392cb031613ac1ab821b092611c41068a4d1566446455c8ab50eee0072049c0410126066c0fa80dd020a066a086d4290195013e020804f00a3066c8cf843f006e163c2fa805081bb1cdc06e405189b64222027c041009e04340cd81f500a104361d0819b087e00dc2c792410076012a027c04124561584086919f009d04360cd80410c4e024c082c1f903ea0d748a6872101b9024e0cd8041204607dc028c60501b9013e0cd8041087e00dc2c785f50c6a1cdc939804f03ea0372027c0410bea066c31a87370e4a48ac7f8858b087e013c7e680370b1e15dc20591f50af6014416d914d01ba46fc415845303ee0e2c1ad83e3022a0faca2782911ec213ec76f40518bba3ba2027cf7f01f901060cd858b087e00dc2c785f5080e18a43168ff9021a024c02086b50ad21d6410d804f0e0e0a645088acf00a2075c2dc404f821a024c0cd84070c5218b401b8ff9008215a42c583ad035e0a62020c58b087e00dc2c781d90bea0104508803b036e0134025826b057a4ea43af8284808310fc01b858f008207e415e835d06ca06ec0d8804d04d615bc1ca8fac808310fc01b858f009e012c2b781b51ea609ac294804081fb08ec16b83ab01e20cba049c10d0c5a18a40cd858b087e17d407e85d90e0e024c50881051fe60eea082c5f50c5204340cd80fd0bb200dc7fc84070472063a049c19b006e3fe431686290856101c2c5843f0b1e07642fa818f03f20af41ae81050126023c939833b2751063e21f80370b1e013c025856f02a603cc18381d524f9054e243924c820b0d941ae8471020a054ca2c92571f5903f601b8ff9080e10fc2c780fd095614dc7bf875f24e6120c02085391ea6146c0ba93a9060e0eac197410d831e04340d38562821b066c2c582a30e0e17d421f8629031e284401b8ff90c5a101c2c785bb021a0eec3db83150eae00640ea81f524e60c1c242845927ea11c2086c5bb054617d421f8629031e28440cd80371ff2162c2c782690472043416e823124fa49e4183851f01d2113432a818a821b066c151818f07623fc413485bb0b161c1c01b8ff90856101c21f858f03b211c42de82eb063603cc00c80d30b82043410683a28b7b3df40cd45bb8336162c15187070bea10fc314818f142200dc7fc858f0076012c15e93a91fd6023c15cc4710ea900ee075803b24f23d4a151c18f033600dc11d9056841731d42de8c76831f066c01b8ff90c5a18a4203858b087e163c2ec8707031e15842b187b914f60c543ab875b08e200640ea927322b60c1a0c7c19b006e3fe4316842b087e163c2dd818f03f20af41ae8365020e082c0a9418f8b76066c2c585d90e0e18a431687c11fe216d401b8ff9087e163c2fa82b91dd22d042f1818f05ba03a493c835d060e20ac969418f9dd2078418d81f70546063a2f1c03700950ae631482b88b77066c2c585d90e0e18a431687c11fe216d401b843f0bea102c77485dd057a3fac1f183e9009216ec0e445dd96820a741518b6c8bb34e440cd418f97fe2f5c58d8bfd0bb2063a2ebc34d0205174e2fa8a210c621d1c35b44db89b62bc22e8c32326b9146e16b81f70a3514de8058407087e14dc2418a66842b161410a45cd9ef23ab22e5c54f0a8e3a8a2e4d31d0571171626e8efa8b3b3d9c98545859aba) (ReplayFast.packedGroup 6 0x36dc9fc88c3192e1da46bd811b034107fe2a7876d003a07fc9fc88c3192e1da47388119034107fe2a7876d003a049c9fc8c970ed206860d08ab883f336ec03e8dfe837300740dc41bd8ea206e66df81af80fa09a470141a186920d440d78c7e81bb00fc8bf876d0aca037400e8eab0ea206841068c788343007475586751d4d051e3a282aa81fb31e41098769071a068457640a1824a07e201fd17f007e4dd4050803f1de63c5c7398cbb1e2e0074792876d04ca3b8433c8ff1028e36e409082651dc203f4762824b14d206e40a18e4481fb051c6dc81211a724d0419887ff02f23912050d17f01fa02840ff803f028e1db425486790ea2081207ec1ff014200fc33c87510eda007411385fb048a1da45d5824b1d864d041158acd037a03f463c42278cf21d443b6801d0a8e17ec122876918f22eac07e8226837b0d241a88c0d0f1a324a07ec1bd05363032050d17f01fa115405081ff0ea200fc3b68205803a17ec12287690409028601f801d04ca0282118d3cd27a108ae02e8baa82ef1da496a8176844f017456641ff803a45fc0ff801d007e051c6df822704563b2c1258ef91e3a130c0dc8e4b26de3cac1f5821702424d4473c41b9825242547ba81b8845745fc00e803f028e36fc77c8f1d0456125c2378e4a84570fac9c993ea844f00fc00e82651dcd03f6134803f81fa00fc0a38db8807f03f401f8ee100fe37f207ecf8b22fe08c4113822b0cf21d443b6801d01fa356c1258bab041b1da496a931481fb08341158227007e1db400e807f1b6e12a407e93511af503f612b86790ea21db40af80fd27a200b46b581430cbe2f4457b82f711d108c6115876d046232f401d8de2846314141b5803a845745fc01f8da31da6107c6f5822708aa3b7c26193511cca04848b0815f111a4f4444087f709de13d4453814301da4002113c03f003a076477342198af60d2a109cc7923322ff2106c03f289d08162b08c7883f3130c0b5403f803a00fc3b6874b2582052c1d793250e363ee4096403f8eda0a0c164801d075e482c96a803e81fb10ec0af9161112a01ca01fc1f9007e3f1c9a1403f828e00fa050c0fd040a3b8a01fc03b003a00fc05082132332158400e820d0416115453c84a9042b092c25342138ac2170a050c03b007e007431886d30b263f342b9857105de0bb45d7403f803a0ebc31886af0ec604b4369803e807700ec00e80a126823e941c19437069e408a106c0fd0525081633c8f2a840304cca0740a180761d2c01d81d726823e9413183af24ea0d44050936483ff3c742a38f2483f33fc42b082da83ef41c47b08dac83e717ec31a41d99b7e01fc70140fd8cea1a04773409b866650da01dc03b028e101419a403b81360e840ec83ab20f200ec958409b880a18c42c5801d01361c0c0fc823306ba4634096914f03e5026e0a381d9080a007481e86310b1615ec07e82fd05da0ccc7e681f503e604b487b87630baa197c1ae86b1083204cc0fb809b003e00b410e944f052238cc94e802907a2213c42d831f07bd07d60a180ed1a7503f60ec81f501fa01d20fac6310b163f34957801519a907660ec8b81006e163a0ecd17b17020b140ec41f385223ba20ecc6310b122e0400e81d907560e848ab803b00963d0415e92ff2751076620286310b1616245c0801d0e023fc42b085b51dd200dc2ee8f4126e60af20dcc41b042506c621084108307154c1e54179861a09f2087c1790305042e877810e80b301640854045858e0112027cf7f009d06be3c585b0834f107c2d14169887a05a20cdc30d27f5063e3448bc882eb0a9c102416f8b120f620b5c41b119505763708b1682a718ec611411180563daa087c1510431043620e8a6e82170ef40dc4105803a4452081c2fb0ae9037e1898ac281a7015c29540d188461af2057c5271c7d02861928192803b3e2c00e40938836095200ec19b221600740508523043901d683c8cd480a30ec414c40458e42115c35c4041a53a3bba01fc6ab0b910076858801c80732ccc6e0401d803a109c2fa843f006e163c0cd81d920c6422426b84d524e6007421385f50c6d00760cd81d9087e17d401b858f003a0ee49ac803f008215a401c85d1008a08e41dd838106fe28440498ac10a820c3a022c5f504064bac8888355068e11c49b5810322d649aa01cc19b077215a49ac843f006e163c0ec80390ec2024c02286b909064a9a022c2df0e8e0d741c28ac080733e2c0cd83b90ad2011411d823926b2295421f80370b1e0c1c01c80ca808b066c9ac843f006e07649ae820325d60b7c02580f3260a121c0858152808300fc0cd801d077217d42b280dd0082174403a804500a208e406540518ba20ee4101805106aa0a2c3184075a2960d5c11340518ba20ee40f085f504064bac8888fb906aa0d1c1a9822726d618c408886871fc608341154041833600fc21f80370082014411c8f8b0b0d014602082ed05fa00fc00e803703364bac8a440418082066c00e83b9007e03742b29359087e00dc2c781d90bea014411c823b27523e2c03a83e307d6012405787470e6e4d4c35c809701be034484484590c56116c23882db0caa1712068c4e1236e12bc0c540af8b7e18c203ac0db0b290146020819b003a0ee401f80dd0aca4d6452a843f006e163c0ec935d04064bac888830705be11c47c5804b019e034c06880510e6e)) (q (ReplayFast.packedGroup 6 0xfd41328ec480ef01dc8bf809e80ef027c01c8131003a07dc03b8ef51df63bc433b82b10a8a38e4238812908c62a9489a8c4524e23bba03bc1f7013e00e40988025015e3cb47f88f1f00ee0fcc230844123d61372057c031003a05b4158821904ca33541fa929d04664514057829b053a0ecc5fa42198432092c7638ec30a12398210cc21907e60df408e8e431c2e11842a280d0856300c4076936f20b60b541fa907f0882441c4639287041e05cc18e83a71f0249c406180c10d663d041f4416da3d6100c20792c2815f08640a980ae826300747998f251df23cac1f9813104563c72098cef9004a130c230854501a2065c73c812902da51247254039813e04c401c8ee8826304c477082b122fe3b7a158ced308c215147ac82a7898600940cb80d1160204a473287250d9638ca098c2a70abe109c39f933702610a9e03f8dfb1be237fc6fe846107e6151406893511bad0a6664d811d1c650a2e2bd858107fa3ada03bcd4f1aa23bec789801d1e663cb41f786770b3e06cc766803b00620b0c66a8221046622a47f6857b21e201da09ed3771b7e36d46ad8db71b7635ac87d80dda1b24a6a05cc4ed1bf5027e04f8ee505320a2c04f80dd01723a4c7698edf029e04f47198e6522ce451c03140b9813e02e404f828b05323a4c7698deb05473b8c1f9811309710a668fa828a85270fcc0d8428b813e0a2c0628da28523050c0e5428b813e368c77480dd1da602ac6f5822b050f10e476980251dbe130c2a281a11dba3b8c7698edf08c200941de842500aa0b242be83f31066065c06885eb025239942668ee6850b100c206825e84ff1cf458141b98de60f9a04fc1b9013e3bda098c14b0abe1d0c1d981c7272e1ef41c681928147477419e82e306bd027e04f920d0372037404f8efb014637c409880c51b5904c67c788d91b5a093c7c78dad0abe052c1d98fa3038e38e40aa816d11be39a2051c1b9026201ac051427d893e2ab2113d38f08da4e940eb8413044d06e60dc809f01564834065424d8bd6006a116cf9123164eb40c841b98156028e04f8f8f007208ac04fc09f1dee02ac04f8e010146020475440a3a3ea028a0d0c41b08c24f041f690da814702ac60f809f8146037404f81a123ea04c46f8803100ca0184201813b202206340eb832483433aec8fa8ef11d36152412681311be2158c810944d173104c60408e9a813f028c055809f1bf60204083d1f51d45027e05580a301ba06e40d0822d02622a5c2be8081118a50f40308107013d08b60dc841d0156028c06e822d1bf237649d882d31ba108b60408ea1005e018408a911e834306e406e80ab014608b40d08e80845b0204281824d0b063a9c2c8827c813f027c72d80612172053471241b9a3ea028a098c1310cfa37fa0d0c67d0261066e52293a5082610248a841319bb2152403381b90316375c08d93d1147605346e840a38342236406e819b015604c46ad8db71b6a015c21c802f045a0fb4051941d0bd249946bd422d8156356c6da8d97037b0fb457c4131833602ac0d080dd043a031403f8dfb005a08b403f843110b606f48898f23026108ee209823a805b02ac03f8dfb043a093c135802d045b213c996402d805a10c4055885b037a444c1ee419b8342236406e8dad1de23bec7778055049e130ca2780c503363aec011822d0fa6425495f8e39024239a41d9816d1eed08b62618fff20423be20cdceef049e015468f819b1df23ffc3e99095085e38e20d0c0dd006e068407e822d0156032c1358d970b0616446dd827d8cfa2e8a135c07f1bc637ec2c182b5204a23a41f582211f8208440e681210256375a116c8d91b5a3bc4a278ebb018a1104463802323d60554734812111be4afc71c87d90fa634dc4058f5104423bd490c857f20e50686116803711b209ac05580cb066a04c46ad8db700ae10e46dd846109860ef42be83f3036220cc42a85e90bd63dcc6df9103082649945874131849e01fc6fd81a108c21514812813107d603446eb426b9b5a513c0628265a07e231a11dcdff0afa0ad2115c55f02960ecc0218a6b2465089e821915083ff43dc1af40c19fd607fc06040af9b6a02bc78440438abe1d0c02142199e32149c72342138afe48c2106c2ab09c60fa2102c5e12281036605880d883ff3e5c05d41f994a24c120dec47f1bf106be03f8dfa834337442938dfa82d736dc2318d6a81fb09341278d9681bb03f48fa80dc81fb3bcc0558dfd1dc201fc6dc40dd9dc23bcc0558dfd01023a92050cf8b01ba028401f8ea51b72020c77040dd9f16028406e8db900fa09a46fe40dd807e3a94050d17f007e1db42b280dd0a9e00740d081af037a1d4421b80fd085650a42ea8c7913d219e476f80a11c6503f606e803f0eda15940d0801d035e06f43a8854f01fa1db42b281bd086e1d442a786791dbe368c261812700fa37ac00e816b1c6607e444685210a4a11ec0aa81591cca04dc32f851883f32204881416b824e0154261865902d621fc2018869006245bc29241bd8a9e007478e8ee72096130c00e94291c96049410c836e835f153c3b68ed31df219e41c887510425068601f876d0aca03742a7801d034206f43a881af1f1636fa0d7c751035d06f63b6821318f20e3c7e292d50b6a2a6c15841a19f1606820dcc067013d068601f876d0aca03742a7801d037a06e433a81f903fe) (ReplayFast.packedGroup 6 0x6e8fa801a8087010c574401b865a000446c867f038a059412780af003637c471c91371de6149c778814b226e3bcc018876d203e4efc77c8177023a1d44566401b800219fc12791cf1ba2119405c814b197e32f400d8167270229a200dc14b08ca473c65f8cbd049e19fc6f1858323063f7c00d8857109e04741fd83ff0bd217ac29f886909b24fbc19e92a311a6380c30c927f1bfa055491a854b0a4a0eac2c88775180902e66e88dfb017211c40948133154902be0e28165049e015400088d9015e37c48848e69226e3bcc267854b26de1db4076905b0c9e00c433f8213203e1c940bb812d041606dc89840af8286090407680010cfe1db48e78cbf015e40a411391cf1bc6160c10c803711d2193c25e8591190908668e78de30b06444c100c3f5070d02be1278dfb015e1cac1004213a26e3bcc018867f0eda407c13b87691df21d4421b8a030c3908062a891a11bad0716000807f038a19fc1098d971b5a35ac232876d03a636ec027853115ca31520b3c14b09b24f4c19e820124ca04d430181b702cd084e0f08212838b01fc00080ed11b236b40e28143205232b4654806b044e084e6cb8dad0cfe1db40e98dbb0b2214c43278212838b03b46568ca90cfe1db46db872b08c215440d78d7b099213cc44388830a7e214c8cd8d9726da104c2bd8a8f1b7d06be0a191b301220d047f8856122721d3463b40b99be237ec6e88dd7270202e439584c9165a4252057d1b32212234423c8df11bf637f422d80af1bc505961db8d5a815f160c306403987c64a3c2db4001a3ea00e400080af1dd24d346d18edf0aba3b4c3a083b30f82059471993ef1cca3b8c0b5c42307e650d207dc01d1dce37ac1458af4815f00e4000934d007202bc6e080010e8215741d987c11b6e00746df81951b5a07dc0b28d6b08e24fbc6bd84611b764b1c33b881317f6315c5ec884f06163d4407d4165828603b496380c30daa2c0a098cec302423982057c00100724d3401c9137015e2cca07dc3711ff902be05780390aba0ecc89b81f700fe513c0e28dfb1ba2375c8f69434814f12c405340af82c600e2021c46308c238e2000c03900023ba46d1855d015e035c76f923300860a1436a81631c663e6c900811c81af04a409084b31c6502be01c80011dd215746d18ee5015e035c1d987432466010c142814b08b61b547698fdf1d6e29b47198f9b08ea48042288e6501f600dc1f48597003d03ee9dc92592849035e772855d0766059476f8e33226e37ac773843b0bd63b4c9f78e651eb20162057c131117639942648da31dca10942ae83b320be1c940b28e330042118c04684f910fe220c7a887eb01f60a840534001807244dc0008dbd1ab637042ae80af01ae36fc33985eb02d60ecc3a1923304921ef422d84190e9e36b4324801b1172365c4288a6d1ad6204c6dd416b8aba0ecc0b281c5161d035e0578a5d1176045458783b301da0f8482f92c704fd02be2ae91371ab636f40578037087a08646df867304ae0ecc06b84d30e8648cc0a580430eba1ef453b81af256e176c1f440d7876644dc21e855d02ca05ac6b58db71ab636fc21d85eb0ce600dc6d6847100362a946cb81331af6231402c80d7235508666de88bb1af636ec1d9905f0e4a1d0c6db8209099236b423083f30afa0952057c55d226e356c6de8db5015e36fc339825702c60ecc0e28d7b0432134c142814b0eba29dca1b86ac843317ac21a83bf00ae36dc104816b09920ca47ff88b910fe192493484f882c715741d98164815f36f489b8d5b1b6a10d41df855d00ae32b465484430eb222ec6bd83b320be059439287431ad605ac6db8209099213e443f8f51105e430c2f48155211e086c91681c8800300e489b8b33007244dc60f80af0072157489b824f000210f40b1807f1bf6380c33985eb07661d0c919814b00861ef422d86d51be2006c6f1821914da4e047cd92008433116c55981af034e126c7cd8aac82c744dc03f816307661094127855d226e07146eb84c902ca3744010909508c6023446087d502aa1fac85641c582e204cc0e341af81da050c0e28a0f156614d413e4001849e44dc03f8e031bf237c40008dfe82c704a409085331ba102be0b180af007105b61f9816c815f44dc1d9905f0e8602ba0b6c57d0421058e01c9137183e01fc127816282cb03b41484163917644dc6eb8121099232f41d9905f0e4a108c3ac855d06d2110c300908f043609e40b184f911121f6c84a80771ba2104c6f14163997a116c231839d1ba104f62309113034d02be6db81af1dbd00e604f8f8b007101de011824b00bd00e601c8da30072027c00e8dbb1b8236fc33b8077045636b46dd83f31b7236dc15884c308c215142388d6b04f63064587925b07e901de00e8db9045636b46dd83f31b6e130c2a280771ad609ec9a88b0e80ef01dc01b8db70a8a36b423084c303ee36fc6ad8dbb0cee329c65588e9044202bc53d8d96815f015c21b83bd07e6160487e802b106622a442b884f0bde17c42d086430f9221a429285e70a4205940b1847d079101de0fb8dad1b760fcc6df8677027a36d453d81b31b2d00e604f803900ee3ba47698ee1015e04c61158ede815f11842a282a707d64ee49b784411c6647ac1188e6480ef00e404f801d026201dc7938f210cee08ac7798f2107e63c5c15884611c8a11c46988c190496)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec3368077014632ac6538d971b7600ac11183f3021a43f47b1906d022222a4427800b039e07441ff85ed0d9216642d383e9113a11ec445845d0781028e0038f8f003a01dc9f680010036157c0a592330766116c7d1804d00fe4e0464d409b803a001c7c78c1f000e3e3c00e8b1d0c0201dc04d8d5b1b6a365c015858307da06f41e88db910ae213c2ad82d110161f7442d921b04a60a3c0f681cd0485026e00380011f1e052c00e807700364a749f6855f076601fc1088fa3009a4e0203bc0fd02ca36f2026c4d90c020cf4469874301463fd2023c8c702e600c4220910720fe44dc0768d37041e508c0238a2d07d1011e2d786a302862c0a022d139089e02f2003d1f50002001c3b6801b8d2e007434a4007800e36b477881f71dea006c01891371de600fc00e8ef9008e099477783f5008a3352023d1371de6130c2a28ef5000219b40ca8ebb0496088c2938e3926de34dc88483f51cd2441c463812104a6401c0aa807706121f643e987d7103a3d447b982a5212e0dc427b403f80024084348401ba43e001e0fb80010cda001c0558031226e007401f801b1b6e36ec6dc8dbf0a8a10dc26180471b2e00ac111858121fa01d4454884f1b6a16644348441118e4a7c1f44047a26e36e46dd803104ca0fd466a8db5008b01341198152803744dc01f80010156007434a8141003649bc022826514f60fd4238804317e5011612591371d8633f4762827704e611842a28f5301a23534730401ba26e00fc00d826507ea4dbc238804316f1006e89b803f000202ac00e869503ee006c238804324de1d040d3811506c22dac1b2833d053e0b34098811d0332391a01fc0ab003a0fac94e9107248a0f9480d88c680370004055801d0d2a4dbc69b83f520fe441c463820f200e508c89e832b003604543a08364803741fc69b9107041e231ca11936f07d603b489b81a708b602fc0618feb24e21d52003c1f70002050400d8dc11b6e36ec003803f0d2201146b58813109e3d449a09275066202e2022c0a7000100fe1f98cad003a36f40d8884f03ae18047a882470826499419880b91ad5001e00d8dbb07e636dc2308dc103ee00043368d970b02088c00380fd1b7a00742fd926f0e8236fc03a8db5006e00fc2388d6b053651145fc8b191af64b240998364807f088c0a181ef039a45444744007803636ec0fb83f31b2e43f442787dd10ae20741118db71ab6000433691a7000e00fc3488dbf0876095c1528073071e05547bb8d6b288a4a146bd403f803636ec1f981f71b2e088c2c08111059a469c0e680010cda43f442b87c90bce1bdc112802b115216646db8461195a37040ca801d0c0210b46de85910c1215e439283b3007e11c460a8bf9165e1b941fa8371008e42245f18045003d00fe0a18364803707dc000801b0d2200fc0b68471008605d4937829b05120a5c5db809b163105d60b6807f1bf637fc6e883f31a6105b60fb801b007e000434a80a794f61a4201fc215000200fc03f8dff1bc6160415a403f8cda0854076813d006e01fc02688e91bf637fc6f183eb04420c440cc8121059a4ffc6eb402d814e4f2a00dc01b003a00b200dc01d003600dc01f416581fa092c764401b80021a5c515824f27da01fc15a8163003504f6253807f1c0637e46ff807587de06ca01fcc1f239e03f4135402d8002050460f833500fe093c11d401b983e487c03f802d1bf9000603a801b000200fc21e82e900363e2c09e8da30036000409e8edf0aa23b8c769846107e603449a88e64827b01d400d8001007e10f4174801b1f16000409e867900ea006c01f9137006e00743b6816521a205d403f8df11bf6118402784bd02d905d600d8001007e44dc09e816521a219e403a8037003a1db46d68db708c2074c027816d979a315404d88e908e10596000813d003600fc89b81f70cf21db40b6807f1be237fc6fd8de3097a00942c0822302c905b60fb8dad1b76365c6db81d30b02088c015816588c229c209ec01b000200fc7c5801d226e076203ac01b000200fc0b2934d00ea3b4c00d8001007e368c76f93b908c21544068853c80eb006c000803f269a006c000803f226e04f47c5922f066a00747d281d701360ccc9578074827b006c000803f226e05940fb944f043a05b40ba8d5b1bc637ec6e8824b025204f20bac07f09de0fb46db8551279e4fa46bd416da26e08748d9816d1ab6378c6fd8dd70496048409e416d81da006c00e81d9066a48bc000807f07da00bc12b8d971b6e35ec01584610aa213241e78197109e04543ee885b244e49240aa847b03820f1c1d583a102ea429a0b3c55109e905967c5801a825b1bec2bf8c8481733ff46bd40afa80623a200dd1f500363b9400080b9003602bc7198ed308ca368c7728d0f03ba00043b6812d1dbe052c0b282511d6e059c9c8811d154a477c56486fb1dc5059600d80011dca3b4c6d180af1c6604b476f8ed31dca343c0ee8ee302da15f408e81670b222e8a096c12908ce1cac20e812d0c1605942be8ee282cb107492f9092825b04a4395909502fa1f5c1ff9002815f006c6d18ee5000202bc05cc67b1dc502be00d814301da3b4c8e78d0f03ba00040579029044e006c07680011d6e0b9c769876d1dc616441f986fb0402321401b864f009502be0a18ed31dca1db476f872b08c215440d78e6502422b2c5598a9f1549) (ReplayFast.packedGroup 6 0x17ac7b88857109e14fc41780d7075e187c6bd8725099e0d946dc855b097602dca0440d581aa0a0c0f7920d039d03560a480d5020e36da06ad20d02ca356c21d8dbb194e32ac6c48da31ad618ec01b80871b5a1f8c1f9802908ca04d48638db9029605f46bd84d9225e37040e987510a96035406f83d30af616046cb82391436444487a40df8a961d4433a8857109e215445e887b10d221c483e864b0f3612fc1ff85a101be149206ac4d9225e4c8406a876925f631f20bec029011a133c0af817d0ff21fac42983d30af616046cb82391436080c070912082fb02340808331144904d66d68037084e36ec31d82530262431c88794331f4a37040e98db903be43dc6cb8751210616043848c87026a31720b2cd5b1b7636246d182c9010e1f946d683f31b7a36ec6d6857d1ad611941de88d90cde17ac21d8057194e32ac882883310ae14fc3e4861f0e1a05942ad855f1b7237040e984cb0e52177c2cd884082cb36b46b58dbd11b2441442b88bd0bd610ec1de805708ca36ec2be88330982213c0a5866f195a18ec0b28db9199635ec93f932111920acc129907720fa147428a8dc125324ed20b2cd6b029636f46dd8dad0afa236488288570a7e187c392850b0bd610ec1de805708ca20cc260850d0812100c38688bd0cde329c655816520ee191c3a7859b249640747cd81710d760e6c6bd4165806e32b412982430032076c956908302fa05920a4c1c5029207bc141814f039d07160e28ea3038a07c40a4409b87e200bc7ec88611122218c45e859f087619d43a8809b04d907c68f98db6838b05240a7863b1b12368c6dd8db50b3e0fd40a78dbb1b6a0fc40a28495078a03b48128f85205236e45899282829307147c5814883df3a8c0e8c283000105260a48283039f00046c44149838a073c0e881ef03e2052475041f19b6a07be7c58da31b7607662cf93770c76356c6b583f525361194014885d10a20f4c2bd85811b2e319c0e9804f186a165c9f3910e83a33e2c6db41cf838a071e7c58dac838b071c78481c71e3207140e3863b0b3e11c40f88f1b07ea010c2be8c152516305a0e3c1c5241a037694e8d5b1ad6369c6dd8db501ba44120e2cef11b5a3e3c74d41c380023a4a0dcc24721ce007a0dbc1d7062e408a0d9c3af1f45064e0a280ed04d23e8c0e183a50325058e0b1940883631a2c8d841af884e04c20cdc2dd10720544250419980de000201fc137007d063e00080ca830308e456b80531eb64ec418d404d88ce01320bec235087a00dc2c78283059205f40248f53095600e20bec43d006e163c14182c92412072429c83a5090e2322081c26f0206063a079c23900964e44079417b85fa0c040b4859721e607f20bbc151209d05d67ad927c82e7432c00f4013875e3ddc0a180ed02f6004c904416d8d1208aa009c01309d105ae19b944082cb4c6480c4163817215820a3d391203105062cb913b21e504f627182aa826b1b7c2c940b981721d0434584b5276d0446269844305fe15640d2884d0d121d642438483031217f408841318e7e1a2c0f9411186fe1ef2086c42709b204e40a3844a820b17945a340fd863a0d9207dcffb2656408a06bc3af026902fe37a81b8817343dc32f874106c1029e31b935b0b1e17e2051c33d0bf609c49428247081a081c00a9162813701c432540998e9e414a023c2dd26e204dc02390870d66443419c874706c501de19e8091026e4bd48f3818080eb075c17a819a809b023401484c902360dbc84990b9033e3e7a023c2dd0a2500fe16e8adf1a7e462c93c8447060d005e1f69098800f075c9a08345002e02649d48ffa8003001c769803f1f1600fc00e8001000e368c02682650882231c75b80771dc647ac0aa85811dbe399485c80471c65013620f80071dba00fc00e8ee7000244dc77083f51dc64dbc8a08e3310ba2144409403f807e0006003800123ea368a000c05b289e001c02d8ee3066a000400d83b3009a0fcc03a801d017229ec76f8e33288a49d4732407587e6000400d83b30d2201d40538ede80eb00040a086010826499471994451cc901360038ee3004a107c000801b00ea013407d80a31db90136000801b2466116c1d9814b0abe3adc77185810d223b9402682511f460a6203ac0071d6e3b8c2c08deb0002006c76f83b300ea026c77093ef1cca05ac0b18e328137000434884c3013638cc094854506dd026e000801b0e820ecc771814306c211841f98545067a03447324075800e3adc76f801d1dca094418880d7050e3b82003c09b00ea00c480f80070002006c05c86908137001c03a80010136006c053c1d70282405c9c88657014d02e6213873f0abe05049a6926f04be48fc87b84d709aa4dac3dd86ef24e5029e13a814b0abe1d0c1d987bb0dde0c840e3409b8282006c34884270bf63e9408283330502162c2c4830320d2097a03bc00100361d0c1d992330296157c0a091371f46072c8e280f12572309c89981ff0f7501d603a8031203e001c000801b01361a4203ac0071f1e487c03b80071f1e0004336801b0d22029c6ad8d971b7636fc1f980750146087203ac25700ea00bc2cf83f90865029e20f813d014700dc04dc4270e7e157c0a5941504be48cc1d9852f143213541b2847518c202cc00f4077800e3e3c90f801d000e3e3c60f809b27da0004003801d087e00dc1eb8f8f163a)) (q (ReplayFast.packedGroup 6 0x2e206bc2830592029402080690c763bc40378f1b1a6a02fe07683af0286004c0b140b9841208a2052c00101ba01cc0208069195232b421d80570c7603b41d78143002650246dc8561098602e46de84210bd636b41de846101474af48cd4073808201a46cb800119f633f431d80ed075e050c00994090ac202e407840418082032c0208d8900d23a247538e251d46108c03987d510a6204c74d4073825222d475493f908c6108c0118ce519d210ec84a8e9b03b20ef44098037109e215442c87dd1ea21fb47b991fb1d4a01b472d837309be094c583815502fe01cc46480052156012a036c057011a01b4861409b8bf6443c89d909e8083000403482830592026c06b813100824fe46a08ef505820fac81a4041814a18ec0208ccf1c720fcc2309267109e216c0978e3f0146050470b8e4d0aa20342020c4d1014a11c405f804080db01b485240bf88c604a4211863b014602fc07c8d31212a347c73487d7028213247b981671df502fe9fc803707d602fc81a40f98c76028c01b84630252108c09a8e6919b243ec0a0885710aa39ec3e48871092e1bec2a880f9096e39cc2cc847b0f6504d61d784630c7650d4264808d1a3e050477d86750df6154427a88830fd602b4436813482834fe42fd83af0d1606c49db8741047a08d40a092c91f2a1ee41ae816521ed01061d7846302520fd40a48eef0082511454981331cdd05261fa863b005e04bc2cf83f10dae218c5bc8c170f9203e494593b71df504d60f5937c81f319d437d90c8814b3c6469a8e4309a2015c31d8ef120e20ef41f98465220a213c42a88591ea2216c3f687db025e3c242fd80a327f200dc08e8e71014a023445380ad1e2e078c3e1806d01f20cc4a19824704c2165c84181648263035c09881cf03aa3bdc9fe8e3882633c6c0378ef081af13447638ec31c5e118c21181291d760fcc87d88550fda3dcc8fd8ec5075e5114730813302e24c5c8ae81c0813701a406e8d6b08c6365c6dd8dad08e207dc1f9858121f6215c42788550f92216c438812f1b6a00dc04d8dbd01ae35ac6d683af26a204b6a228d7a81af36ec336868b1b82074c2a885df096e166423d83e9087a15846218f7f188d026e87d884f077a10ec02b85eb00b245e46bd93ef1b7101a606b84e5016e01a47448ea703b23a6c20f83f321fa01fc42b884f038621ec43481d5084e04c48638ead0ace3a9433a86fb0ea2152c8b087971cb61c9426c814880d3035c00084e5016e0a0c164809b028a03b461480c3025a4d3409a806903270fac8128037253a01041f88ef480d318ec0ef806905823bd2034c03711d205140768c29018618ec03488d1275a02f40c9801903ce1bec0508751055a07046f381c483cf3544459910080d300dc474814501da30a4061863b00d21bec0508751055a3e8c0e085011bce029e523805d15a101a6236803711d2109c0a280ed185240a46a881b308e614040f980a7055201a20efc14501da30a4061902907ea112424490b7142a02f427e82c4826b3c847798f27083e0fcc2c086750df643f409a88571e1602be3e48037015d04b631d81cf0b221a340ea8efb1dee19d409640c39f724bec061409b828a139405b863b1d8e03b40d983c5075e30a476281c11bce3b343a886fb01363b0401b88e90c9e071652f8ad081e33b240378eba81af063c078837509ca02dc06b8ea709ca02dc0dbc1d51d35035e0e781d51a3e035a078c1b709ca02dc0e280f11d4e389472d81d91d360fcc2c0821f109e3d4486391291d49076674d86411d4103c63a583af02964d3499281d9038203c46138fb1205507667f38fb12829071627280b7038a076474e8e291d66119408e8fde838b073c0ea8e39023a07120ecc1d51c462a0c45a8e9e83ab0fcc11b41cf9dea01bc79441c5916a3bda0dbc4e5016e3a240db8cfd01ad06de7638e2f1cc23aec20f83f3220a08dc4278f5110b644a494d8ec5218e3b020d1d20d01b905f68c18f9d00c505de0408ed282eb19bc01583f31661037606e8db6826b0fc409a812e82e7155c9b3416582d20c1a0a4c1390a1904d643187c920e904be1f8929a81bb037405b40df82aa055c06f40dd832a03740654007918a4d041a1800681bf40546bd40dd812a356c06e8037047236b450d81b701bd041e095901522da075494940df806e286c6dd83f3032a35ac1fb8d7b1f3203ca06ecdbb1b5a36d41fa80dd03b208e40ba40dd847236b40bb80dc812b06540658d5b012a365c6d68dbb0b02037c2138d5b032a04c41ba9415218e37040e98d7b1efe159c0c5855702ae2bba06fcdbb07e6356c6568db503b24a6c08588630cda1a2c3e481d320e902566cb8dad1b7616041f983bd195232b431d8dbd0b22369c2f5866f1ee2215c42788550a7e1f2442d87ed10e2185c94d87251b6a00dc04a8d7b00c64f6c6b58db902a210f406f8dc103a61a342ab85df0bce2af40d181e681bf05441d8855906c20d94285833f05c202cc2358172812b0cf409f92a3056e4ab41b1836106fe098404a91e481ab19cc12640b781aa052405b8db723e63a8a05bc14f039e36246ad80b71b2e00dc79b40b7829e36ec02b843b1b5a0fcc05b8145025e074c6e0863b01da06cc1e2803721060ebc0259029038236e405087090552122c6f3875118d22f545188499026902de2c083bd028a053c6568dbd1b4e) (ReplayFast.packedGroup 6 0x3a6c1f98003004a016c035800f0c763a841fa8fef0b3e04bc592885d10c621443e48017043e3a8c2bd85cf18ce0412003c0091d4e000c02d806b001e00bc14182c9001233a474d8e250472009420f84652046204c166884f10aa216c3f6812f1d4223140038089023a02b2017c015004f00247534015800601ac00481b6801b118c71c40038006096c00a8d6b0006009c03580dd0012362400684e5195a0a0c1648dbb07e6044c0238d7a802b000c11c800d0012362403580dd024a03942a9841b08c218ec6dd83f31026465459f819d109e36e423d82cd10b6080c93c81fb025e43cc00a87b31b69009e21d806b01ba00246c48553001a118420d8dbd0bd6004c6bd8003047232b414182c900ae18ec6dd83f30afa139c039885d0982130c0978db91b6a00dc0bd803f01e5000e00680032762000c013802f1f16018403281150806019c2728471083611842c8863b006600dc01c83eb022639dc7308e751c2e160c0ba80e5143e067402481e5165d00ce230859107ea4a740898c151cee39842bf8e74805f3e2c0048e251d5200b6014802d03d1009e0018f8b00d602dc0d18e431e363b0c0be800b80ce39c2001c06b001e03746cb809503ee36ec015846107e60f3c427885b025e36d401b80031ad6044c6bd812b012232b414182c903b6002c6de91dd026e39648f380450d4a4cd2005c02f0081000e6da802b08c20fcc1e788550fda213c2c08553194e32ac8ca80e5024a13c459f80c7000636e41ff84c7098a11ec005808b059e10f424083e910e616641e1888a8027046c0ab917d26f1003600693b11b590036006825b1b5900360098009087636b471c8e9b1d763e2c23181251dee17ac21080671cd2055c013800d0fd1004e03581a31de100260008009032a01ac019805b00f2003a004c63b0012004c019819500d6016c0078fa504c609849a084e508e201ac19e803508c20a0c164823900d24e4401b88c52032286c066931e806b0a0c1648d1f0472051a019c001002613940048033032a01ac01a84611f16003c6dc8545047206c40e9804f0ac2311c03c8470806b071c0044013819e065403580b700b6003c0048033000201e411c81b1009e034c0098f1915b2158478f804308e24352009c0d30002065403580b700b6003c31d80cf001208e40d8804f00f200cc00980371eaa286c1f580e10582434401a81bb037e06d415792d500761d4437d81c48077107c0128e4d08ca4414a1288551cf61fb48919206806b000411c81b10c7600d42a587510df631f496a8bc4806b000401b8a1b01c23d541f58239036245c47268d5108ca50940038e7a8027109c0009171047206c401d863b0892335400983f51fde00d4828805302de162c3118153055634bc83440d38002065403580b700b6003c11c80cf00f2107c01280331c8a3c8423283f31026213c42a885b0fda4a6c78580372249033e067819500d602dc02d800f001200cc31d8ef1000208e40d8804f1dea3bec3a886fb0e960ebc0a5865f014d033e0198ef2801347d40e880091b4e0ef40ca806b0066033c6dc80b71b7a130c2f580e3109e0a4c6dd40cf8002012e03781d51e510026769819500d63bdc2f58dad084a00cc779800f087608e424e825303ea38e40048e6900964992004c15f080244a400487de806701ac0ca91f5006501d612d807481870fc41024041883a010204dd19f013502f626487fe81730c341bb405d8a9e0172052cb3d0185005e20d801680e70ef4419405d8cf2061202cc2cb04b9012e30180fa8067012c03f82c9001e012c02c805d08c2108c0194069800208e400983f5253a33540ea8b21006a06c42d9804f182e171c60d40338002009431d907b0af60f54427885b00e6075c000823900260fd466a81d5025e40cc0198d2f01350176272863b0002347c03c82391c7211c4231805d00d1028e2a886fb251101a677a863b07ea3bbc66a83f10b3e00d42d98c1680b30b24025800f00b218ec034407996de0002034c00100d201ce21e80370b1e01ca034c00103ae08e400983f519aa0754819803301364d3469a4059859218ec0008d1f00b2017601b807280b3000411c8d1f0c760fd4819805d00a5012e0e88068805b17ac230841b077a10ec02b84c900b2047c046804b105e1fbc43f802c80d30b240078069087a00dc2c7863b000201ce50d908300bb03ac0eb809b00b901a6164800f01ba14ec272863b195a36b400083f51b6a36ec81a84610472167c17d80530b6603b42388c1680bb12749c883af0472075c6f083210472098413190191ea60ed40e48f430aba1a32025c42101a501061de843b00ae17ac051402f89824772007c00f0196003c6c480691d1201047538ea3036e108c31d8e9b03b211841f98581079a213c42a8f511ee64fe401781150242396c048833d23ba4cd46a280cf008900be230842321663a9401793f71cb500be9fc80370bf6339467484c901a206e42a885971d5a05a4746400f800201cc052804100d20a0c16480d7001e3bd40c982c080273c341798ef4801f00bc00781430026347c297920f08c216045c2805d1545004e31d80be801f108c01181d51dee347c2f582510afe19bc03c80ed006e004c456804b1de60884261800f01c500be1fa802f02860ebc07690b7017a072c9078e4900264edc2b0402f83aa3bdc7778251005e))) (q (q (ReplayFast.packedGroup 6 0x33a43f98e9b004a118400b85171cb6008609b80910256479c019401788c23394a148d890fe615147528445201e396c09081a707d6036200ac0ab1d350036021800c802700c484a85270fa63a947a8810f2339002e463939302aa3b4c1f580f7004a1184732919323123b82004c0831d35001e2c1804c8007000c004800b000e01ac0098e4b000235246a580bf000201e47658f8b1b7e3be420f80ed078a05146148f33014219b4795819321fa160437d81df015e215a009c0030012002c0038f8b1b7e008404e806b1df20ef420f8465002613940948471002a005c7658f2b07e6204c10b93ef109e215442c8e791ea21fb403640179df200047c58dbf04723cac03481b1006e3ccc02780a3143500567c58dbf02523be423280211e4a1514261803f032d004e00480031df2002c0038f1d002600549a68f24802b00240018e79011a002c00380011f1636fc08e8465083e008459b84cf02be450c8948f11217a1fe401b83eb0fd6214c7aa80ad07aa07ac765401386ea002e0058009000e000c7978ef9033236fa004c01d0012002e8fa80068013001c0008009000e073c03580070016012c77b92f11d7609441338d1f01da0a0c16480130afe064c2c8842d002a0fd481a8bbb216a285c0388ae0802b008c128860101da00dc84488e920de088400c81cd03da011440581150fb24afa009cef700f23aec2bf859101da05146148efb014a4ca2005c007039e001c03581d5002e38e446c92f11d761644128857f26fe002ca208e691de20cc4283400ba6fe052c08e8a64801300246dd8dbd085a36dc0058d6b000e00046d6802d195232b41498079109e365c42d802b0c02099c0098db507ea068428890351b721664221822e802718040768001211241bc00c81430089002e0038dad005a36b400083af26fe04b2004c007000236f46d6800901da05140d98c2920520ebc6e081c1091636ec076809d00020a0c0ca857d0df601e40528591145e301c6328087062603243f287f101cd00266dd8dad1b7a10740168d6b220a215c3e48007000215f4133816d075e37040e982af0cf6500a003c003000e3aac003801d1d523a9c004800b1d463a6c14983f30afa21547b980671cb61324230801d1d52108403280610806101c08a814d2206024c27a8e251d4a1cac2a190b9116e3ab2005d20d0006001c7558009800e01ac00e8e9b1d4e36240ea80ca800f001c7c5800b003a001e0408009000e000c77340078026001c214839700123b4c0098007029e0024772841d1dc2153400980071c663d640728b3708ca0fdc8828b3f1dba399442a847b087e00dc99f887107d23b8c0b9864d013d004e004807d1b450026004920d000d0026004800b80fa000c6df4009800e4834003807d00260024164806b002a002a01ac151082e0b7469d846d15be49e4074819a802b110c2698dbd195a36ec2be80150d1237040e9855725e216441338601048605ac17281db02a203bc05284ff18dd00566dd802d1b7a005401c8dc103a605440528531006a164201cc443034a213406d81890712040c2048110802b36ec6de8cad0272024480a817f072637040e980a50cf630dc29883f50b2200dc8458106801701f400480070026037c6de806b1b7215340058db51b7600542be86890ace074c01c818b15d63dfc577403989b204e480a822d231602940c8846d18de036c79c858c801736e40de800a802b01f46dc854d1b7a00246dd857d002a37042b381d30cf631d47bf8c6c802b01f46dd8013195a0b24003806b0072136409c9015045a005452884ff08da1c1c6394039801201f46dc84390a9a00b4003801301be35ec26790cf1b6a10fc01c888d013234b201ccdbd10a23dc49f08d96802b136409c8091202a45b4116918b14a211b4235933b20f21c1c7ea80bb016a0fd40ae88988027002403e8d6b005a0fdc01c400ba5e2365a004c007241a0022003c0071dbe01f400980070546368a003c01300fa001c6db93b100160fcc78c400b9c860fdc0054007802600ec0038003002a00fe1f98f2a802b000c08980671cf1001e9d88007002a0fcc79440158226019c73b4007800e0fac1f981811d8e019c00a40078aa6044c01f829310aa21c40338e1715fe001c0c187251cf61bdc3448050807f019c73a403b80fa000c6df801300fa00b40898039a6fe35ea01ac239209d00b61f98dba80273b4c7788ef700d600240098ef302b64ec42b185531c7211c40728463143a07e45714013a762000c77c8e3908e24bc477a84630aa63aec2c8857f18860e4c2b4400980fa36b2003c463024a039412c886b2321000e0048003002601ac0038039016d001e0038f8b000e00d400980091c4a3aa40168e9a807301fc7494035800e3e2c004801319d2001c01a806b1d523a6c23080d500ea3a2201ac0090026000c7494013800e3e2c0094033826e02448ee8373266a076c3528044802702040018ee5000e004c272805b00d6068a009c007006610742f5800308763b7c2a98461002612e2019c00302ed00be08d81271af5001e00180090519000e001807d000d009e09b856d0122477472c8341026e0cf420a84e104c6351497a8247060a46b200bc1d51ded00567948e7502fa391a007d3dd08e650ea003c027002a000c02d806b001e001c0048ce90472005c0eb88c52706023c04d40178012) (ReplayFast.packedGroup 6 0xac00a811502a204fc041800704d2000400987d31ea2473c008841f077a01546738eab0fe6389472d81ab282a0234752857b099e06a48b2807b193603fc2f7816108be11a434e4013804a107c009805e802b001c13480010011004e04187f2801b000c002802d000e09a46d6800d006635aa006c003000e09a408a800d0017001c8e78269000236240d583751b7235ec8b3808d16090016016800704d200040188005002a32a46d68d89195a35ac8e78273003200a40098d9703ae4e4405c860526823e9400f832125520c646bd8331012e28cc5069273033e505405e800a8053001c0168dad239e35ac13480011b12049401084771b6d006601680151b5a00142328d6a80270784003802d002a36b48e785fb048a09cc134803514c2004c00c8a8b1b7644f41118a4a8033001c1348295047e292a009ca61000e00b46d691cf195a09a40008d8905e200645458013052a1d0407e8a4a80330bc48f28323225629f200ac035000e09a40008009000a00d400382690002005400580290076006200ac007239e005401a8269000211dc0174015800a00d4016800704d2000407a8021002a473c20f80390016109c3a5850f0a161304041874b000e09a400087f31c4a45fc07f801b0f6a4c9a01cc08300331fcc3388e24802b001c1348001001200d2002c035005a001c1348001002a000c0038269001a001c8e7803904d200040028ce90081001600391cf04d2000401680350062001401c8089035600649d6803b1b7e36e46bd803f0ffa21ec0c68c710e4a1cfc02e8dc0808317ec9d58058807f056426785fb215e040201dc083006900e6003802d04d2000405880070072473c018801f03b6461416a93ad20ba4c541834039800e00d40168269006f000400a40058006001c01882d5275a04ac0489185000a13648c58477239e347c8af4035805a001c1348da31da6009420f91cf038609cc01a8e33006e3b840158477282a39942bd91670ff2214c1e88ee321e60fac1f783e51db900de001800704d23b4c8e781ab001900d6001800704d23b4c8e785fb048a09cc68782c901de00ce0a8800c805f020c72d402da41a005e0018016805304a46b94017802e001a011d021000d00860108d89023a3892010c0211af6045c6b54021823a046470b40139b460e446e04007800e00040658003002648346fd40138006004a003c0031bfe000c0108e01003a00140018df10046378c0038d5b004238040168003032a32fc65e874b0052048c08c8dd11bae042c43390150a5a0432014c003083e0fcc87e88570f92160400e8e03032a06bca0a837522fe38147bf84bd1bae19b42ab9075144e37e46e890c702a2159c55a4023800637c40108e01003a001400180071ab6107c0128dff07e641ec2bd83d110aa21c40108e010b1208e40168cbf197a00d49f18dd11c0a039423281728043000c00386071ab600846f840078006008c6f18f8b1c0200b49d8920d00ce37446f88dfb000e375a011c003047248340308df11bf6045401183eb05763d6c029857b03f603849d882cd06ce3742011c00300c204549068dfb1be200b49d8813b1ba2008c6eb90fb0052013442a857b0ed500b60018dd9005a38140178e01003a3e2c7018d5b004e0ebc3a5814b269a197c99284bd1bfa4b1c3a880a6805f000c017402d8006376401b8f8f1ab600b401940378006009c700802fa3ea00bc6ad40339c0200be0378df0805b06bc013402b80060012013c003003a0012011c0031ba2119c6f840178062407c002400b80163b7c00182691bf5002e001828300190016002800b1bf6004e6f893b11ba247d40338dd9005a375a002c00b1ab600346f880210016004c6e88d5b002e008c6ec80e51bf6154c6f88129004a11842118e030c0e37fc25183f31026130c26284c715fe45dc59f819d109e2154002808b0d92216c43882590e5a3f6447088750901008e0058dfb1ba204a42388df108c2108c0068283032a0ebc0998a8b1bfe02141f988130fce215442488711ee60e6488182591bfa038494b40138016356c6f8800d002600860ea8dfe8027005c005800d0026009a00bc00b1bf637c46ad800d1bae005c6e8802d1bb20ebc8f69444802f002c6eb8df1001a37ec00b8dd900de004c70040178242132401284a31bfd004e005800d197a32fc05f400d801a002c6fd8df10026374400b80671bad005e01680011bb1004e9d8800d831e002e1348001001600347c58abe801b3a8c76f80831b6d002e000800b01563b4c000800b0156004c74d8553002e008409d91870ac611c40068e39024a2a82010c001001602ac00ac0151d35005e00580ab00263a6c2a98ef7001a38e47348421011a4de4854887f1de63d4422290672185004e009800b01564ec400ac0831b59004e00a800b8026005c7498e331da600b47328f8b1b46108c09291871dc2002c1698edc802f004c74994291b46343c0ee8ed30062005c0108e64802f1184093855301a20fb40058edc8027008c0098017001a11c42a98f8b1ad607dc6d6812501ca00b46bd918724ea00ac6cb402d824a018c8ba93088057158c6dc8b83098647ec1b7888303d606b2011c0830027004c7c58d888027005c71287f30025005e00b9429010636b4a148cad00620b540bc82731b2e01dc0158d7b005e13242518dba802f00c4a148d8919ca)) (q (ReplayFast.packedGroup 4 0x340e14031801a0312017c273000d00b60d580068053473c003401b801a006a012c031000d008e2208006803f00f40034019800e110492283e5220e231c103813c802b231c0034013a20e001a007c4fd10620832000c001001b09a4003400b8046001c0ca802b0016000c1ba91ce8017002c041800b032a000c20f8007001a09a47328e331eb2289a005c0230056483400381950006473c011800d1ad600ac1ba8021001500360038195001a40840038031000a09a4015814f000632b48e7800f0e96054416e810b00220d943da8694801b06540068007006209a40028003239e007401581510e96109c00982dd15be0d8c1b2837b0776061c060801502161ed400840158de6352c83f80091a8234e41fa913e8027003c687824b19f9003e00e802b084e11ac23682d50bf2003c085836d0022159c3da80a90b260b645c78a348023109c235846d05aa17e41b6810b001e1d2c0a8850d081a41a451a801b0166023c1b1836506f604241d68a90801b001c1348195001a0074062400d800e09a40418195000a116c0158003018a00340d3811906ea3992006c00704d20fac1f693931db9002683f8d2e8007000c134800d001236b4906802a80130024769400da042000e0018df0800b001c1348005003a473c769802d006d001601a8005001a) (q (ReplayFast.packedGroup 3 0x347c58011000e1fcc00a80130046009400d80190e7e0fac0018465034e0014433800f263500767c5801122fe0074336802d282a00bc7db800700163aac3f9800b1d4a3a8423f857b1d4e167c0618b910442123c9f840118002002c6c4400f89fe003a002c005004100367128005800a002601480038002000a002c005004d001e0058032800b002c002800900023a82002c01f00464ec40048007002a004c00080051b1200c4213800f00190026000800b00060fb4002845b005200747558ce919ca00ac213814f08e6362400892671d4a213c23f885b07b63a9a003c009000d00461b68006801b003400880068067) (ReplayFast.packedGroup 0 0xb80090002109c8bf801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31006 : (runProg 6 (evenMask 217) (s31006,get4 s31006 0) p31006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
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
  intro h8 h40 h44 h66 h68 h85 h86 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z934 u66 66) u86 86),Z4716,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R u37 Z1888 37),Z5736,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7149 u40 40) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u8 Z361 8),Z3743,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1199,Z5129,Z1199,Z1199⟩,⟨Z2196,Z5853,Z2196,Z2196⟩,⟨Z2877,Z7387,Z2877,Z2877⟩⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,⟨(R u91 Z1390 91),(R Z5324 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z6388 u116 116),Z2367,Z2367⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7762 u98 98),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5472 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2557,Z6931,Z2557,Z2557⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5026,Z989,Z989⟩,⟨(R u37 Z1913 37),Z5762,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2779,Z7190,Z2779,Z2779⟩⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,⟨(R u8 Z1220 8),Z5158,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2231 44),Z6056,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2931 121),(R (R Z7453 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,Z4176,Z680,Z680⟩,⟨(R u91 Z1424 91),Z5373,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,(R Z6552 u98 98),Z2403,Z2403⟩,⟨(R u121 Z3150 121),(R (R (R Z7808 u40 40) u104 104) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4528,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1635 94),(R Z5494 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2601,Z6973,Z2601,Z2601⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z5073 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1997 101),Z5795,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2815,Z7259,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u66 66),Z3830,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5181,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,Z6152,Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R (R Z7531 u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z708,Z4280,Z708,Z708⟩,⟨(R u94 Z1483 94),Z5399,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2434,(R (R (R Z6616 u40 40) u104 104) u116 116),Z2434,Z2434⟩,(R u94 Z3199 94)⟩,⟨⟨(R Z824 u72 72),Z4592,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5556,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2653,(R (R Z7015 u40 40) u104 104),Z2653,Z2653⟩,Z3316⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3647,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1175 85),(R Z5093 u86 86),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2128 44),Z5820,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2853,(R (R Z7312 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R u94 Z1352 94),Z5271,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2320 101),(R Z6312 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),(R (R Z7662 u40 40) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z740,(R Z4360 u86 86),Z740,Z740⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5427 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6901,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1799,Z5673,Z1799,Z1799⟩,⟨Z2670,(R Z7085 u98 98),Z2670,Z2670⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3483,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1892 101),Z5747,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,Z7162,Z2758,Z2758⟩⟩,⟨⟨Z406,Z3749,Z406,Z406⟩,⟨(R u8 Z1204 8),Z5137,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2217 u108 108),Z5863,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2894,(R (R Z7403 u40 40) u104 104),Z2894,Z2894⟩⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,⟨Z1394,Z5333,Z1394,Z1394⟩,⟨Z2377,(R (R Z6461 u40 40) u104 104),Z2377,Z2377⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7770 u40 40) u104 104),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z771,Z4460,Z771,Z771⟩,⟨(R u91 Z1596 91),(R Z5478 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R (R Z6938 u40 40) u104 104),Z2574,Z2574⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1012 u4 4),Z5037,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1940 101),Z5768,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2791,(R Z7198 u116 116),Z2791,Z2791⟩⟩,⟨⟨Z482,Z3799,Z482,Z482⟩,⟨Z1234,Z5163,Z1234,Z1234⟩,⟨(R u44 Z2236 44),(R (R Z6070 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),(R (R Z7465 u40 40) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z4204,Z689,Z689⟩,⟨(R u91 Z1428 91),Z5379,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R Z6564 u98 98),Z2414,Z2414⟩,⟨Z3169,(R (R (R Z7812 u40 40) u104 104) u116 116),Z3169,Z3169⟩⟩,⟨⟨(R u8 Z792 8),Z4544,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1643 94),(R Z5503 u86 86),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2632,(R Z6978 u116 116),Z2632,Z2632⟩,Z3301⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3618,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5078,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2009 u104 104),Z5800,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2830,(R (R Z7269 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5187,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6196 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),(R (R Z7543 u40 40) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z712,Z4296,Z712,Z712⟩,⟨(R u94 Z1529 94),Z5404,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2439,(R (R Z6622 u40 40) u104 104),Z2439,Z2439⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z828 u72 72),Z4608,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5573,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2657,Z7030,Z2657,Z2657⟩,Z3326⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3663,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1180,(R Z5098 u86 86),Z1180,Z1180⟩,⟨Z2137,Z5836,Z2137,Z2137⟩,⟨Z2857,(R (R (R Z7354 u40 40) u98 98) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z593 68),Z3881,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1377 27),Z5283,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,(R (R Z6320 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7666 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z749,Z4380,Z749,Z749⟩,⟨(R u27 Z1554 27),(R Z5452 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6907 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3262⟩,⟨⟨Z898,Z4669,Z898,Z898⟩,⟨Z1817,Z5678,Z1817,Z1817⟩,⟨Z2700,Z7092,Z2700,Z2700⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),(R Z4960 u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,Z7172,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z437 65),Z3754,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1209 8),Z5144,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2222,Z5870,Z2222,Z2222⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7424 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5339,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z6472,Z2381,Z2381⟩,⟨(R u57 Z3118 57),(R (R Z7774 u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z775,Z4480,Z775,Z775⟩,⟨Z1626,(R Z5483 u86 86),Z1626,Z1626⟩,⟨(R (R Z2590 u98 98) u116 116),Z6944,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3282⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1016,Z5055,Z1016,Z1016⟩,⟨(R u37 Z1969 37),Z5776,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2801 u86 86),(R Z7228 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z488,Z3813,Z488,Z488⟩,⟨(R Z1249 u86 86),Z5172,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 Z2241 44),Z6084,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z698,Z4232,Z698,Z698⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨Z2420,(R (R Z6605 u40 40) u104 104),Z2420,Z2420⟩,⟨Z3187,(R (R Z7816 u40 40) u104 104),Z3187,Z3187⟩⟩,⟨⟨Z807,Z4560,Z807,Z807⟩,⟨(R u94 Z1647 94),(R Z5508 u86 86),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2644 u116 116),(R (R Z6997 u98 98) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3308⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3633,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1114,Z5083,Z1114,Z1114⟩,⟨(R u121 Z2100 121),Z5808,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2837,Z7280,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u30 30),Z5191,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u37 Z2294 37),Z6248,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z7566,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4312,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1536 94),Z5410,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u44 Z2447 44),(R (R Z6628 u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3219⟩,⟨⟨(R u1 Z840 1),Z4624,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨Z2661,(R (R Z7045 u40 40) u104 104),Z2661,Z2661⟩,Z3341⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3697,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1184,Z5106,Z1184,Z1184⟩,⟨(R (R Z2165 u98 98) u108 108),Z5841,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2861,(R (R Z7371 u40 40) u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u68 Z608 68),Z3891,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1381 91),Z5296,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7742 u40 40) u98 98) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,Z4396,Z754,Z754⟩,⟨(R u27 Z1564 27),(R Z5460 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),Z6914,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3266⟩,⟨⟨Z909,Z4684,Z909,Z909⟩,⟨(R u44 Z1826 44),Z5707,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u37 Z2714 37),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z5018,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1905,Z5757,Z1905,Z1905⟩,⟨Z2775,Z7182,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z450 65),Z3765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1214,Z5152,Z1214,Z1214⟩,⟨(R u44 Z2227 44),Z6038,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2915 57),Z7431,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u27 Z1404 27),Z5364,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6488,Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R (R (R Z7804 u40 40) u104 104) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4512,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1630 u30 30),(R Z5490 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2594,Z6953,Z2594,Z2594⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1027 68),Z5067,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1973 37),Z5784,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u86 86),(R (R (R Z7249 u40 40) u98 98) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,⟨(R (R Z1253 u72 72) u86 86),Z5177,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u44 Z2245 44),Z6116,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2945 121),Z7506,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,(R Z4256 u86 86),Z704,Z704⟩,⟨(R u94 Z1476 94),Z5389,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2430,(R (R Z6612 u40 40) u104 104),Z2430,Z2430⟩,(R u94 Z3194 94)⟩,⟨⟨Z815,Z4576,Z815,Z815⟩,⟨Z1652,Z5538,Z1652,Z1652⟩,⟨Z2649,(R (R Z7011 u40 40) u104 104),Z2649,Z2649⟩,Z3312⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3641,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨Z2112,Z5813,Z2112,Z2112⟩,⟨Z2845,Z7293,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1345 94),(R Z5215 u86 86),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2311 101),(R (R Z6264 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R Z7649 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,(R Z4344 u86 86),Z728,Z728⟩,⟨(R u94 Z1545 94),Z5417,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2464,(R Z6891 u98 98),Z2464,Z2464⟩,Z3245⟩,⟨⟨(R u65 Z866 65),Z4640,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z5621,Z1773,Z1773⟩,⟨Z2665,(R (R Z7074 u40 40) u104 104),Z2665,Z2665⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3726,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5112,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5849,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2868,(R (R Z7375 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z639,Z4080,Z639,Z639⟩,⟨(R u91 Z1385 91),Z5312,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2354,(R (R Z6369 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u44 Z3066 44),(R (R (R Z7746 u40 40) u98 98) u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z759,Z4424,Z759,Z759⟩,⟨(R u27 Z1571 27),(R Z5464 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R Z6922 u98 98),Z2537,Z2537⟩,Z3270⟩,⟨⟨Z924,Z4700,Z924,Z924⟩,⟨(R u37 Z1876 37),Z5719,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2734 101),(R (R Z7137 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z935 u66 66) u86 86),Z4719,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R u101 Z1889 101),Z5737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7150 u40 40) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u8 Z367 8),Z3745,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1201,Z5134,Z1201,Z1201⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨Z2881,(R Z7394 u116 116),Z2881,Z2881⟩⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,⟨(R u91 Z1391 91),(R Z5325 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z6396,Z2368,Z2368⟩,⟨(R Z3100 u116 116),(R (R Z7763 u98 98) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z765,Z4448,Z765,Z765⟩,⟨(R u91 Z1590 91),(R Z5474 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z6932,Z2560,Z2560⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z5029,Z1002,Z1002⟩,⟨(R u37 Z1914 37),Z5763,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2780,(R Z7192 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨(R u8 Z1221 8),Z5159,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2232 44),(R Z6064 u98 98),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2932 121),(R (R Z7462 u40 40) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z682,Z4180,Z682,Z682⟩,⟨(R u91 Z1425 91),Z5376,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,(R (R Z6554 u98 98) u116 116),Z2404,Z2404⟩,⟨Z3155,(R (R Z7809 u40 40) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z788 8),Z4532,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1636 94),(R Z5495 u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2604,(R (R Z6974 u40 40) u104 104),Z2604,Z2604⟩,Z3298⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3614,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5074,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1998 101),Z5796,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2817,(R (R Z7266 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z511 u66 66),Z3835,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5183,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),Z6176,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R (R Z7540 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4284,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u85 Z1487 85),Z5400,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2435,(R (R Z6618 u40 40) u104 104),Z2435,Z2435⟩,(R u94 Z3200 94)⟩,⟨⟨(R Z825 u72 72),Z4596,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5557,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2654,(R Z7023 u116 116),Z2654,Z2654⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3649,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1176 85),(R Z5095 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2130 44),Z5821,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2854,(R Z7333 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u44 Z569 44),Z3877,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1357,Z5278,Z1357,Z1357⟩,⟨(R u101 Z2322 101),(R (R Z6317 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),(R (R (R Z7663 u40 40) u104 104) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z742,(R Z4364 u86 86),Z742,Z742⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5428 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6902,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3258⟩,⟨⟨Z888,Z4660,Z888,Z888⟩,⟨Z1813,Z5674,Z1813,Z1813⟩,⟨Z2671,(R (R Z7087 u40 40) u104 104),Z2671,Z2671⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1894 101),Z5748,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2760,(R Z7167 u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z408 1),Z3750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1205,Z5139,Z1205,Z1205⟩,⟨(R Z2219 u108 108),Z5864,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2900,Z7405,Z2900,Z2900⟩⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),Z5334,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,(R (R Z6462 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u57 Z3106 57),(R (R Z7771 u40 40) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z772,Z4464,Z772,Z772⟩,⟨(R u91 Z1597 91),(R Z5479 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z6940,Z2585,Z2585⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u4 4),Z5039,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1941 101),Z5771,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2793,Z7203,Z2793,Z2793⟩⟩,⟨⟨Z483,Z3809,Z483,Z483⟩,⟨Z1236,Z5165,Z1236,Z1236⟩,⟨(R u44 Z2237 44),(R (R Z6071 u40 40) u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2937 121),(R (R Z7466 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z692 u30 30),Z4212,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1429 91),Z5382,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,(R (R Z6569 u40 40) u104 104),Z2415,Z2415⟩,⟨Z3172,(R (R (R Z7813 u40 40) u104 104) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z794 8),Z4548,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1644 94),(R Z5505 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2639,Z6979,Z2639,Z2639⟩,Z3302⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3619,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1107,Z5079,Z1107,Z1107⟩,⟨Z2086,Z5803,Z2086,Z2086⟩,⟨Z2831,(R (R Z7270 u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5188,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6201 u40 40) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),(R (R Z7544 u40 40) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4300,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1530 94),Z5405,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u44 Z2441 44),(R (R Z6624 u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z829 u72 72),Z4612,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1726,Z5579,Z1726,Z1726⟩,⟨Z2658,(R Z7031 u116 116),Z2658,Z2658⟩,Z3327⟩⟩,⟨⟨⟨Z300,Z3665,Z300,Z300⟩,⟨Z1181,(R Z5099 u86 86),Z1181,Z1181⟩,⟨Z2150,Z5837,Z2150,Z2150⟩,⟨Z2858,(R Z7356 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u68 Z596 68),Z3882,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1378 91),Z5292,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,Z6328,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7675,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z751,Z4384,Z751,Z751⟩,⟨(R u27 Z1558 27),(R Z5455 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R (R Z6909 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3263⟩,⟨⟨Z901,Z4672,Z901,Z901⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R (R Z7110 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5005,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2768,Z7173,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1211 8),Z5148,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2224 44),Z5871,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2909 u104 104),(R (R Z7426 u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z5354,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z6476,Z2382,Z2382⟩,⟨(R u57 Z3123 57),(R (R Z7775 u40 40) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z776,Z4484,Z776,Z776⟩,⟨(R Z1627 u30 30),(R Z5487 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6947,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3283⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3578,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1018 68),Z5064,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1970 37),Z5779,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2802 u86 86),(R (R Z7230 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z495,Z3814,Z495,Z495⟩,⟨(R (R Z1250 u72 72) u86 86),Z5174,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u44 Z2242 44),(R Z6086 u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),(R Z7483 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4240,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5386,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2421,(R (R Z6606 u40 40) u104 104),Z2421,Z2421⟩,⟨(R u94 Z3188 94),(R (R Z7817 u40 40) u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z809,Z4564,Z809,Z809⟩,⟨(R u94 Z1648 94),Z5529,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2645 u116 116),(R Z6998 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3309⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3635,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1148,Z5084,Z1148,Z1148⟩,⟨(R u121 Z2102 121),Z5809,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,Z7282,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u30 30),Z5192,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2304 101),(R Z6254 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7644 u40 40) u98 98) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z719,(R Z4320 u86 86),Z719,Z719⟩,⟨(R u94 Z1538 94),Z5412,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u44 Z2448 44),Z6664,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3233⟩,⟨⟨(R Z852 u21 21),Z4628,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1736,Z5584,Z1736,Z1736⟩,⟨Z2662,Z7047,Z2662,Z2662⟩,Z3372⟩⟩,⟨⟨⟨Z326,Z3718,Z326,Z326⟩,⟨(R u85 Z1186 85),Z5108,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2166 u108 108),Z5844,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2863,(R (R Z7372 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z614 u108 108),Z4052,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1382 91),Z5305,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2350,Z6356,Z2350,Z2350⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7743 u40 40) u98 98) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z755,Z4400,Z755,Z755⟩,⟨(R u27 Z1565 27),(R Z5461 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z6916,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3267⟩,⟨⟨Z911,Z4688,Z911,Z911⟩,⟨(R u44 Z1832 44),Z5708,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2722 u21 21),(R Z7131 u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z5021,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1910 37),Z5758,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2776,(R Z7184 u116 116),Z2776,Z2776⟩⟩,⟨⟨Z455,Z3780,Z455,Z455⟩,⟨(R u8 Z1215 8),Z5153,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2228 44),Z6040,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u57 Z2923 57),(R (R (R Z7445 u40 40) u98 98) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨(R u91 Z1421 91),Z5366,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R Z6536 u98 98),Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R (R Z7805 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4516,Z780,Z780⟩,⟨Z1631,(R Z5491 u86 86),Z1631,Z1631⟩,⟨Z2595,(R Z6955 u116 116),Z2595,Z2595⟩,Z3289⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1029 68),Z5069,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1974 37),Z5789,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,(R Z7251 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z506 u66 66),Z3823,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨(R u44 Z2247 44),(R (R Z6137 u40 40) u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2946,(R (R (R Z7523 u40 40) u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u94 Z705 94),Z4264,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1477 94),Z5390,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2431,(R (R (R Z6613 u40 40) u104 104) u116 116),Z2431,Z2431⟩,Z3196⟩,⟨⟨Z816,Z4580,Z816,Z816⟩,⟨Z1657,Z5545,Z1657,Z1657⟩,⟨Z2650,(R (R (R Z7012 u40 40) u104 104) u116 116),Z2650,Z2650⟩,Z3313⟩⟩,⟨⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R Z1170 u21 21),(R Z5088 u86 86),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,Z5814,Z2117,Z2117⟩,⟨Z2847,(R (R Z7299 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,(R Z5216 u86 86),Z1347,Z1347⟩,⟨(R u101 Z2313 101),Z6276,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),(R Z7651 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,(R Z4348 u86 86),Z733,Z733⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5420 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2465,(R (R Z6893 u40 40) u104 104),Z2465,Z2465⟩,Z3246⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4644,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1786,Z5663,Z1786,Z1786⟩,⟨Z2666,Z7076,Z2666,Z2666⟩,Z3380⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3727,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z5113,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2170,Z5850,Z2170,Z2170⟩,⟨Z2870,(R (R Z7376 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z640,Z4088,Z640,Z640⟩,⟨(R u91 Z1387 91),(R Z5318 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2355,(R (R Z6370 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u44 Z3069 44),(R (R (R Z7747 u40 40) u98 98) u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z760,Z4428,Z760,Z760⟩,⟨(R u91 Z1580 91),(R Z5466 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z6924 u40 40) u104 104),Z2541,Z2541⟩,Z3271⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z4704,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R u37 Z1880 37),Z5721,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7146 u40 40) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨(R u101 Z1890 101),Z5739,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7151 u40 40) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u40 40),Z3746,(R (R u8 (R Z378 u4 4) 8) u40 40),(R (R u8 (R Z378 u4 4) 8) u40 40)⟩,⟨Z1202,Z5135,Z1202,Z1202⟩,⟨Z2211,Z5857,Z2211,Z2211⟩,⟨Z2887,Z7399,Z2887,Z2887⟩⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,⟨(R u91 Z1392 91),Z5328,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z6454 u98 98),Z2371,Z2371⟩,⟨(R Z3101 u108 108),(R (R Z7765 u98 98) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z768,Z4452,Z768,Z768⟩,⟨(R u91 Z1591 91),(R Z5475 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,Z6934,Z2563,Z2563⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5033,Z1004,Z1004⟩,⟨(R u37 Z1915 37),Z5764,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2781,(R (R Z7194 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨Z1223,Z5161,Z1223,Z1223⟩,⟨(R u44 Z2233 44),Z6066,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2933 121),(R (R Z7463 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z684,Z4184,Z684,Z684⟩,⟨(R u91 Z1426 91),Z5377,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,(R (R Z6556 u98 98) u116 116),Z2406,Z2406⟩,⟨Z3158,(R (R Z7810 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z789,Z4536,Z789,Z789⟩,⟨Z1640,(R Z5496 u86 86),Z1640,Z1640⟩,⟨Z2616,Z6976,Z2616,Z2616⟩,Z3299⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3615,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5076,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1999 101),Z5798,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,(R (R Z7267 u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5184,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2281 37),Z6188,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),(R (R Z7541 u40 40) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z710,Z4288,Z710,Z710⟩,⟨(R u85 Z1493 85),Z5401,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2436 44),(R (R Z6620 u40 40) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3201⟩,⟨⟨Z826,Z4600,Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5569,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2655,Z7024,Z2655,Z2655⟩,Z3319⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3651,(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1177 85),(R Z5096 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2132 44),Z5825,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2855,(R (R Z7335 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u44 Z578 44),Z3879,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1363 27),Z5279,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2329,(R (R Z6318 u40 40) u104 104),Z2329,Z2329⟩,⟨Z2998,(R (R Z7664 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z744,(R Z4368 u86 86),Z744,Z744⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5429 u86 86),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2485 u104 104),Z6903,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3259⟩,⟨⟨Z894,Z4664,Z894,Z894⟩,⟨Z1814,Z5676,Z1814,Z1814⟩,⟨Z2672,Z7089,Z2672,Z2672⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4912,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1895 101),Z5749,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2762,(R Z7168 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z411 1),Z3752,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,Z5141,Z1206,Z1206⟩,⟨(R Z2220 u108 108),Z5866,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7407 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1396 27),Z5337,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R (R Z6463 u40 40) u104 104),Z2379,Z2379⟩,⟨(R u57 Z3111 57),(R (R (R Z7772 u40 40) u104 104) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z773,Z4468,Z773,Z773⟩,⟨(R u91 Z1598 91),(R Z5480 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6942 u116 116),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3280⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R Z1014 u4 4),Z5043,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5774,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2796,(R Z7205 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨Z1245,Z5168,Z1245,Z1245⟩,⟨(R u44 Z2239 44),(R (R Z6072 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2938 121),(R (R Z7467 u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4216,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1430 91),Z5383,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,(R (R Z6570 u40 40) u104 104),Z2417,Z2417⟩,⟨(R Z3180 u30 30),(R (R (R Z7814 u40 40) u104 104) u116 116),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u8 Z795 8),Z4552,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1645 94),(R Z5506 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2641 u116 116),(R (R (R Z6993 u40 40) u98 98) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3303⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3620,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z5805,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2833,(R (R Z7271 u40 40) u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨(R u37 Z2290 37),(R (R Z6202 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),(R (R Z7545 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 Z714 94),Z4304,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1532 94),Z5408,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u44 Z2442 44),(R (R Z6625 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3205⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨Z1733,Z5581,Z1733,Z1733⟩,⟨Z2659,(R Z7033 u116 116),Z2659,Z2659⟩,Z3337⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3666,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1182,(R Z5100 u86 86),Z1182,Z1182⟩,⟨Z2162,Z5839,Z2162,Z2162⟩,⟨Z2859,(R (R Z7358 u98 98) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z602 68),Z3883,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1379 91),Z5294,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7683 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z752,Z4388,Z752,Z752⟩,⟨(R u27 Z1559 27),(R Z5457 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2511,Z6911,Z2511,Z2511⟩,Z3264⟩,⟨⟨Z906,Z4676,Z906,Z906⟩,⟨(R u44 Z1820 44),Z5703,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u37 Z2708 37),Z7112,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5013,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z5755,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,(R Z7178 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3757,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,Z5150,Z1212,Z1212⟩,⟨(R u44 Z2225 44),Z5872,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7428,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5356,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2385,(R Z6480 u116 116),Z2385,Z2385⟩,⟨(R u121 Z3132 121),(R Z7783 u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4500,Z777,Z777⟩,⟨(R Z1628 u30 30),(R Z5488 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2592 u98 98),(R Z6949 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3284⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1021 68),Z5065,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1971 37),Z5780,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2803 u86 86),Z7232,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z498,Z3816,Z498,Z498⟩,⟨(R (R Z1251 u72 72) u86 86),Z5175,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u44 Z2243 44),(R Z6088 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2943 121),(R Z7502 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z701,Z4244,Z701,Z701⟩,⟨(R Z1470 u30 30),Z5387,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2427,(R (R Z6608 u40 40) u104 104),Z2427,Z2427⟩,⟨Z3192,(R Z7839 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z810,Z4568,Z810,Z810⟩,⟨Z1649,Z5530,Z1649,Z1649⟩,⟨Z2646,(R (R Z7001 u40 40) u104 104),Z2646,Z2646⟩,Z3310⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3637,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1154,Z5085,Z1154,Z1154⟩,⟨(R u121 Z2106 121),Z5811,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2840,Z7286,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,Z5194,Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R (R Z6261 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),(R Z7646 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,(R Z4328 u86 86),Z724,Z724⟩,⟨(R u94 Z1539 94),Z5413,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2451,Z6668,Z2451,Z2451⟩,Z3234⟩,⟨⟨(R u65 Z859 65),Z4632,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1737,Z5585,Z1737,Z1737⟩,⟨Z2663,(R Z7058 u98 98),Z2663,Z2663⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3719,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5109,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5847,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2864,(R (R (R Z7373 u40 40) u104 104) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨(R u91 Z1383 91),Z5308,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2351,(R Z6364 u98 98),Z2351,Z2351⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R (R Z7744 u40 40) u98 98) u104 104) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z757,Z4412,Z757,Z757⟩,⟨(R u27 Z1566 27),(R Z5462 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),Z6917,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩,⟨⟨Z913,Z4692,Z913,Z913⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5713,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u101 Z2729 101),(R (R Z7133 u98 98) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z5022,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1911 37),Z5760,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2777,Z7187,Z2777,Z2777⟩⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,⟨(R u8 Z1217 8),Z5154,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2229 44),Z6044,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2929 57),(R (R Z7449 u98 98) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u91 Z1422 91),Z5370,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2394,Z2394⟩,⟨(R u121 Z3143 121),(R (R Z7806 u40 40) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4520,Z783,Z783⟩,⟨(R Z1632 u30 30),(R Z5492 u86 86),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2597,Z6956,Z2597,Z2597⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1032 68),Z5070,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1995 101),Z5792,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2811,(R (R Z7253 u98 98) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R Z507 u66 66),Z3824,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5179,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2248 44),(R (R Z6138 u40 40) u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 Z2947 57),(R Z7525 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4272,Z706,Z706⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5394,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2432,(R (R (R Z6614 u40 40) u104 104) u116 116),Z2432,Z2432⟩,(R u94 Z3197 94)⟩,⟨⟨Z819,Z4584,Z819,Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5552,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2651,(R (R Z7013 u40 40) u104 104),Z2651,Z2651⟩,Z3314⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3644,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1173,(R Z5090 u86 86),Z1173,Z1173⟩,⟨(R u44 Z2119 44),Z5815,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2850,Z7301,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1350 94),(R Z5221 u86 86),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u101 Z2316 101),Z6296,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),(R (R Z7652 u40 40) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z738,(R Z4352 u86 86),Z738,Z738⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5424 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2471,Z6895,Z2471,Z2471⟩,Z3247⟩,⟨⟨(R u65 Z872 65),Z4648,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨Z2667,(R Z7078 u116 116),Z2667,Z2667⟩,Z3382⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3729,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1193,Z5118,Z1193,Z1193⟩,⟨(R u44 Z2171 44),Z5851,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2872,(R Z7384 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z642,Z4096,Z642,Z642⟩,⟨(R u91 Z1388 91),(R Z5320 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R (R Z6372 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u44 Z3072 44),(R (R Z7755 u98 98) u116 116),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z761,Z4432,Z761,Z761⟩,⟨(R u91 Z1584 91),(R Z5467 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2553,Z6926,Z2553,Z2553⟩,Z3272⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4708,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u37 Z1883 37),Z5734,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),(R (R Z7147 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1891 101),Z5740,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,Z7160,Z2753,Z2753⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z3747,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨Z2214,Z5861,Z2214,Z2214⟩,⟨Z2889,(R Z7401 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,⟨(R u91 Z1393 91),Z5331,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z6456 u98 98),Z2374,Z2374⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7767 u98 98),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z770,Z4456,Z770,Z770⟩,⟨(R u91 Z1592 91),(R Z5476 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2565,(R Z6936 u98 98),Z2565,Z2565⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1010 u4 4),Z5036,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1939 101),Z5765,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,Z7196,Z2790,Z2790⟩⟩,⟨⟨Z481,Z3795,Z481,Z481⟩,⟨Z1232,Z5162,Z1232,Z1232⟩,⟨(R u44 Z2235 44),(R (R Z6069 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z7464 u40 40) u104 104) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4188,Z686,Z686⟩,⟨(R u91 Z1427 91),Z5378,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,(R Z6558 u98 98),Z2407,Z2407⟩,⟨Z3160,(R (R Z7811 u40 40) u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u8 Z791 8),Z4540,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1642,(R Z5501 u86 86),Z1642,Z1642⟩,⟨Z2620,Z6977,Z2620,Z2620⟩,Z3300⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3616,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5077,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z2000 101),Z5799,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2829,(R (R (R Z7268 u40 40) u104 104) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z518 27),Z3841,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5185,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6194 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7542 u40 40) u104 104) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4292,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1527 94),Z5403,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2438,(R (R Z6621 u40 40) u104 104),Z2438,Z2438⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z827 u72 72),Z4604,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5570,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,Z7026,Z2656,Z2656⟩,Z3321⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3661,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1178 85),(R Z5097 u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨Z2856,Z7337,Z2856,Z2856⟩⟩,⟨⟨(R Z586 u4 4),Z3880,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1364 27),Z5281,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2335,(R (R Z6319 u40 40) u104 104),Z2335,Z2335⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7665 u40 40) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z747,Z4372,Z747,Z747⟩,⟨Z1553,(R Z5445 u86 86),Z1553,Z1553⟩,⟨(R (R Z2486 u104 104) u108 108),Z6905,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3260⟩,⟨⟨Z896,Z4668,Z896,Z896⟩,⟨Z1815,Z5677,Z1815,Z1815⟩,⟨Z2673,(R Z7091 u116 116),Z2673,Z2673⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4917,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),Z5750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2764,(R Z7169 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3753,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1207 8),Z5142,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2221 u108 108),Z5869,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2907 u116 116),Z7408,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1397 27),Z5338,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R (R Z6464 u40 40) u104 104),Z2380,Z2380⟩,⟨(R u57 Z3112 57),(R (R Z7773 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z774,Z4472,Z774,Z774⟩,⟨Z1606,(R Z5481 u86 86),Z1606,Z1606⟩,⟨(R Z2589 u116 116),Z6943,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u4 4),Z5044,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1958,Z5775,Z1958,Z1958⟩,⟨Z2800,(R (R Z7207 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z485,Z3811,Z485,Z485⟩,⟨(R (R Z1248 u72 72) u86 86),Z5171,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u44 Z2240 44),Z6080,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2939 121),(R Z7475 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4220,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1446,Z5384,Z1446,Z1446⟩,⟨Z2418,(R (R Z6572 u40 40) u104 104),Z2418,Z2418⟩,⟨(R Z3183 u30 30),(R (R Z7815 u40 40) u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u8 Z797 8),Z4556,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1646 94),(R Z5507 u86 86),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2642 u116 116),(R Z6995 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3304⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3632,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1111,Z5082,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z5807,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,(R Z7279 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1327,Z5190,Z1327,Z1327⟩,⟨(R u37 Z2291 37),(R (R Z6204 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z7554,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z715,Z4308,Z715,Z715⟩,⟨(R u94 Z1533 94),Z5409,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2445,(R (R Z6626 u40 40) u104 104),Z2445,Z2445⟩,Z3211⟩,⟨⟨(R u1 Z833 1),Z4620,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1734,Z5582,Z1734,Z1734⟩,⟨Z2660,(R Z7043 u98 98),Z2660,Z2660⟩,Z3339⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3670,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1183,(R Z5101 u86 86),Z1183,Z1183⟩,⟨(R (R Z2164 u98 98) u108 108),Z5840,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2860,(R (R Z7362 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u68 Z605 68),Z3886,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1380 91),Z5295,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R Z6336 u116 116),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z753,Z4392,Z753,Z753⟩,⟨(R u27 Z1560 27),(R Z5458 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),(R Z6913 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z907,Z4680,Z907,Z907⟩,⟨Z1821,Z5705,Z1821,Z1821⟩,⟨(R u37 Z2712 37),(R Z7114 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z5014,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5756,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2774,(R (R Z7180 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1213 8),Z5151,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2226 44),(R (R Z5922 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7430 u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z672,Z4156,Z672,Z672⟩,⟨(R u27 Z1403 27),Z5361,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z6484,Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R (R Z7803 u40 40) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z778,Z4504,Z778,Z778⟩,⟨(R Z1629 u30 30),(R Z5489 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6951 u40 40) u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3285⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1026,Z5066,Z1026,Z1026⟩,⟨(R u37 Z1972 37),Z5783,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2804 u86 86),(R Z7248 u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z501,Z3817,Z501,Z501⟩,⟨(R Z1252 u72 72),Z5176,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2244 44),Z6092,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2944 121),(R (R Z7504 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4252,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5388,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2429,(R (R Z6609 u40 40) u104 104),Z2429,Z2429⟩,(R u94 Z3193 94)⟩,⟨⟨Z813,Z4572,Z813,Z813⟩,⟨Z1651,Z5533,Z1651,Z1651⟩,⟨Z2648,(R (R Z7010 u40 40) u104 104),Z2648,Z2648⟩,Z3311⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3639,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,Z5086,Z1158,Z1158⟩,⟨(R u121 Z2109 121),Z5812,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2841,(R Z7289 u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1344 94),(R Z5214 u86 86),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2310 101),(R (R Z6262 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R (R Z7648 u98 98) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,(R Z4332 u86 86),Z726,Z726⟩,⟨(R u94 Z1542 94),Z5415,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u44 Z2454 44),(R Z6676 u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3239⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4636,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2664,(R (R Z7060 u40 40) u104 104),Z2664,Z2664⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3725,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5111,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2168 u98 98),Z5848,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2866,(R (R Z7374 u40 40) u104 104),Z2866,Z2866⟩⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,⟨(R u91 Z1384 91),Z5309,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2353,Z6368,Z2353,Z2353⟩,⟨Z3052,(R (R (R Z7745 u40 40) u98 98) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4416,Z758,Z758⟩,⟨(R u27 Z1570 27),(R Z5463 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),Z6920,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3269⟩,⟨⟨Z918,Z4696,Z918,Z918⟩,⟨(R u37 Z1875 37),Z5718,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2732 101),(R Z7134 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3563,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z985,Z5023,Z985,Z985⟩,⟨(R u37 Z1912 37),Z5761,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2778,Z7188,Z2778,Z2778⟩⟩,⟨⟨Z471,Z3789,Z471,Z471⟩,⟨(R u8 Z1218 8),Z5155,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2230 44),Z6048,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2930 121),(R Z7450 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z678,Z4172,Z678,Z678⟩,⟨(R u91 Z1423 91),Z5372,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2401,Z2401⟩,⟨(R u121 Z3144 121),(R (R Z7807 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z784,Z4524,Z784,Z784⟩,⟨(R u94 Z1634 94),(R Z5493 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2600,(R Z6972 u98 98),Z2600,Z2600⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u116 116),Z5072,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1996 101),Z5793,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2813,(R (R Z7257 u40 40) u104 104),Z2813,Z2813⟩⟩,⟨⟨(R Z509 u66 66),Z3829,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5180,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2249 44),(R (R Z6140 u40 40) u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z2948 57),(R Z7528 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4276,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5397,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2433,(R (R (R Z6615 u40 40) u104 104) u116 116),Z2433,Z2433⟩,Z3198⟩,⟨⟨Z822,Z4588,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5555,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,(R (R Z7014 u40 40) u104 104),Z2652,Z2652⟩,Z3315⟩⟩,⟨⟨⟨Z272,Z3645,Z272,Z272⟩,⟨(R Z1174 u21 21),(R Z5092 u86 86),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2126,Z5816,Z2126,Z2126⟩,⟨Z2852,(R Z7303 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R u94 Z1351 94),Z5233,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u101 Z2317 101),Z6304,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),(R (R Z7661 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,(R Z4356 u86 86),Z739,Z739⟩,⟨(R u94 Z1549 94),(R Z5425 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2477,(R Z6897 u116 116),Z2477,Z2477⟩,Z3251⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4652,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1788,Z5672,Z1788,Z1788⟩,⟨Z2668,Z7083,Z2668,Z2668⟩,Z3384⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3742,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1194,Z5128,Z1194,Z1194⟩,⟨(R u44 Z2175 44),Z5852,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2874,Z7385,Z2874,Z2874⟩⟩,⟨⟨Z643,Z4100,Z643,Z643⟩,⟨(R u91 Z1389 91),(R Z5321 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2366,Z6380,Z2366,Z2366⟩,⟨Z3074,(R Z7756 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z763,Z4436,Z763,Z763⟩,⟨(R u91 Z1585 91),(R Z5470 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2554,(R Z6928 u116 116),Z2554,Z2554⟩,Z3273⟩,⟨⟨(R Z933 u66 66),Z4712,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z7148 u40 40) u104 104) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3449⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31006 ok31006)
