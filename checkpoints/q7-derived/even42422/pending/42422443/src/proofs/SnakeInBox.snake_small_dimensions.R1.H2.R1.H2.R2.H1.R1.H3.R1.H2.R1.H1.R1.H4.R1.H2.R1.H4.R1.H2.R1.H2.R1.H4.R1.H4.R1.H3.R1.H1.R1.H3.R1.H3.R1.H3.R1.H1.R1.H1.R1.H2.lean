import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s14455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044956066809086022) (lf 155653) (lf 155653)) (lf 12027736550504854511682) (lf 141304358887647) (lf 8117450174931155845132)) (node (lf 119859250970779) (lf 1098999269653364932) (lf 3342667) (lf 11811553294)) (node (lf 1384489) (lf 59930162274341) (lf 126457259802696) (lf 990873288056553492)) (node (lf 1531963) (lf 138554371768524) (lf 1062947929356861476) (lf 107763145932836))) (node (node (node (lf 221195) (lf 127558247841886) (lf 221195) (lf 221195)) (lf 1925325) (lf 141304224751809) (lf 8781641047976964751372)) (node (lf 51129237020685) (lf 14832853147) (lf 3244397) (lf 122052099489806)) (node (lf 15704998062) (lf 9003074083391570215076) (lf 16577036300) (lf 8781442897289941483546)) (node (lf 95509714830349899516968988) (lf 2056419) (lf 135805256138832) (lf 140748495257636))) (node (node (lf 3288604685) (lf 15906480325) (lf 3490065) (lf 720660604922314766)) (node (lf 121506840682637) (lf 139103053717661) (lf 8264952079822667284510) (lf 1044957166320730126)) (node (lf 12886352046) (lf 66527500738601) (lf 2023438) (lf 96767761055776)) (node (lf 17114325151) (lf 2023655) (lf 1044912086343335948) (lf 107764756545596))) (node (node (lf 116560313385109) (lf 7449731087) (lf 3178821) (lf 1062937480237678606)) (node (lf 123705863954585) (lf 70925010329681) (lf 7822284277342989189172) (lf 8707583860102396117012)) (node (lf 466983) (lf 1941739) (lf 806234503990509600) (lf 1062937480238071840)) (node (lf 9445602263833815416992) (lf 70926889361469) (lf 8560009903114404757516) (lf 1071964470836330564)))) (node (node (node (node (lf 548883) (lf 15570108496) (lf 548883) (lf 548883)) (lf 57729796874311) (lf 9445881521099734106302) (lf 1044912086343794700)) (node (lf 15944730714125) (lf 9003002017000365523092) (lf 3342673) (lf 990895278289027086)) (node (lf 11879653541) (lf 134706081112293) (lf 136354475212896) (lf 1071938082557263892)) (node (lf 12685107355) (lf 13503584176538449985582) (lf 1062952878165819452) (lf 990882084149575716))) (node (node (node (lf 1278093) (lf 8781650099156684619868) (lf 1278093) (lf 1278093)) (lf 128657491869900) (lf 1157564759124213952) (lf 9445777877827245113356)) (node (lf 88521223397517) (lf 1810525) (lf 3162479) (lf 127550328799246)) (node (lf 59926403915789) (lf 1108016365787996386) (lf 135799618306062) (lf 10335338522)) (node (lf 864795044787683484) (lf 1728691) (lf 135805658841168) (lf 8707908128071660404772))) (node (node (lf 1225005489071439884) (lf 15906480269) (lf 3326229) (lf 84667764260878)) (node (lf 121508719730829) (lf 9298167940976811278492) (lf 136350717116456) (lf 1071984262045827086)) (node (lf 1482931) (lf 13282128667113555558440) (lf 135805256138766) (lf 8560136014899087638560)) (node (lf 106115691323553) (lf 9445854497302812360888) (lf 6051198665889813790732) (lf 120958896275516))) (node (node (lf 1261038684137005078) (lf 6510223433) (lf 3293509) (lf 882795691481792526)) (node (lf 1008911880453079196) (lf 70925010214945) (lf 8486511179185817124916) (lf 8117306064141126238228)) (node (lf 1564851) (lf 1941613) (lf 98417028677664) (lf 129753110380576)) (node (lf 55531042054213) (lf 141304224653533) (lf 90169349013516) (lf 129755526299716)))) (node (node (node (node (lf 2483200005) (lf 1071978764487606352) (lf 2483200005) (lf 2483200005)) (lf 647245) (lf 2105473) (lf 1062926485121794060)) (node (lf 51129237069837) (lf 16510542034) (lf 3277149) (lf 107757508788238)) (node (lf 12416589993) (lf 134705812644005) (lf 136354743648356) (lf 129752305074196)) (node (lf 16845889723) (lf 2023669) (lf 1062957276212330564) (lf 1044925280483409956))) (node (node (lf 3154370575) (lf 5436448781) (lf 3178765) (lf 81368558239758)) (node (lf 103914386186389) (lf 105181121531399715726983244) (lf 3252619) (lf 14898937870)) (node (lf 16040468655) (lf 1908841) (lf 135800692178958) (lf 127553684439066)) (node (lf 4228341791) (lf 16712114389) (lf 720652908340822028) (lf 8117450194722365145136))) (node (node (lf 83418980732527781374738436) (lf 6376005711) (lf 3277083) (lf 1153006175592333326)) (node (lf 52228882915343) (lf 123710025097375) (lf 1026919677798285356) (lf 6051252713483388846100)) (node (lf 103916265447573) (lf 1117020816129425576) (lf 806232304161914900) (lf 8707745996286051516448)) (node (lf 106115557105825) (lf 8389615675) (lf 84671790792716) (lf 130854501072956))) (node (node (lf 12416458905) (lf 119861130461395) (lf 3227975) (lf 990882084149297166)) (node (lf 88255274414894044227608610) (lf 141302345474209) (lf 136352327729216) (lf 8781442893991406600212)) (node (lf 12953526453) (lf 13429788191944845393964) (lf 1062947929088426016) (lf 8560280130087163756576)) (node (lf 97926681115943859833552900) (lf 139104664395965) (lf 8781388846397831544844) (lf 8707854102468317904964)))) (node (node (node (node (lf 13490266265) (lf 122060555403356) (lf 13490266265) (lf 13490266265)) (lf 876635) (lf 70926889590881) (lf 129751768203276)) (node (lf 51129505521685) (lf 6376087579) (lf 3514795) (lf 1044942872669356046)) (node (lf 1523886) (lf 130307497435301) (lf 806232303625043980) (lf 87971265249306)) (node (lf 68723839311931) (lf 2007219) (lf 1466448) (lf 122056797306916))) (node (node (lf 5435940877) (lf 7315628109) (lf 3293453) (lf 999880487445102606)) (node (lf 88521223348365) (lf 105181121531399715324264476) (lf 1026937269984591883) (lf 17180917774)) (node (lf 1450033) (lf 66527500755017) (lf 107764152565774) (lf 90170691190816)) (node (lf 12819325103) (lf 16443547829) (lf 76970511679500) (lf 120958090969136))) (node (node (lf 99516339658901) (lf 7449731143) (lf 3440955) (lf 87966299193358)) (node (lf 104464343359642) (lf 9371950412022486253726) (lf 15301640236) (lf 87970862596116)) (node (lf 9002857885867424759972) (lf 1925227) (lf 1062947928283119636) (lf 1062937480237989920)) (node (lf 141300197695649) (lf 16846250171) (lf 6936696424625011425292) (lf 107757508804676))) (node (node (lf 85232590957988797898440714) (lf 121510330785941) (lf 3195211) (lf 1071946878649925646)) (node (lf 15302197413) (lf 1876069) (lf 116561655005256) (lf 8117450179329202356244)) (node (lf 12953526425) (lf 138554371817700) (lf 98417297195044) (lf 8707863089876363362336)) (node (lf 125358554284229) (lf 9335178535360133824700) (lf 103363488743436) (lf 14898937926))))) (node (node (node (node (node (lf 286725) (lf 1071977664975962182) (lf 286725) (lf 286725)) (lf 1646665) (lf 141304358887615) (lf 8560172032700990390284)) (node (lf 1286173) (lf 990909030104334484) (lf 3178833) (lf 882808885621522446)) (node (lf 10920940892388331929636) (lf 130307766132963) (lf 136352864600136) (lf 9932767252)) (node (lf 11585104751533025091634) (lf 1957999) (lf 1062947930162167856) (lf 8117450188125295378468))) (node (node (node (lf 1155085) (lf 129757271130206) (lf 1155085) (lf 1155085)) (lf 1794255) (lf 1157564759124410592) (lf 8560289126291302236172)) (node (lf 51131384569877) (lf 14967070875) (lf 3260781) (lf 130849266253838)) (node (lf 59927477755949) (lf 9003074085041038983332) (lf 1112516660705427468) (lf 882790194729222170)) (node (lf 103916399665309) (lf 2056371) (lf 129754385449040) (lf 8191345250811324891172))) (node (node (lf 5436088333) (lf 13758931085) (lf 3195157) (lf 738675003700232206)) (node (lf 121508719763613) (lf 9298167940976811344076) (lf 109962437656616) (lf 1071978764487606286)) (node (lf 105564995961000) (lf 57731139051561) (lf 120958292295694) (lf 8707655924293503942688)) (node (lf 1581121) (lf 2023639) (lf 1062926485121253388) (lf 12617039932))) (node (node (lf 116560313417877) (lf 16040845519) (lf 3195205) (lf 1071944679626637326)) (node (lf 106113677893785) (lf 53332689952801) (lf 8412616116499787612212) (lf 7231862348601457147924)) (node (lf 1515699) (lf 1958123) (lf 806241101060374560) (lf 120957017227296)) (node (lf 565315) (lf 68726792364093) (lf 8781370831999322030092) (lf 120959433146436)))) (node (node (node (node (lf 1409392645) (lf 15838576720) (lf 1409392645) (lf 1409392645)) (lf 57729796874309) (lf 9445881521099733975230) (lf 1071933684510670860)) (node (lf 33537051025429) (lf 1098999269653250196) (lf 3178845) (lf 1044938474622779406)) (node (lf 128104984289445) (lf 130307766132933) (lf 138553498501216) (lf 1153002877057892372)) (node (lf 16845873339) (lf 131407411994799) (lf 107764152664132) (lf 11006509092))) (node (node (node (lf 13691486349) (lf 8781695135152958406748) (lf 13691486349) (lf 13691486349)) (lf 5436448837) (lf 1157564758855778496) (lf 720657306387382286)) (node (lf 103914654638235) (lf 68725987057755) (lf 3211631) (lf 129749620490254)) (node (lf 59927477723149) (lf 135255501365474) (lf 98417028366350) (lf 10335420442)) (node (lf 1135012671898730676) (lf 9224480056518695862450) (lf 1062970470351863900) (lf 103365904662576))) (node (node (lf 1812111379) (lf 1062970472097415308) (lf 3424537) (lf 10334978062)) (node (lf 1302559) (lf 9298154428528259072156) (lf 138549740404776) (lf 1153049056546455566)) (node (lf 1532083) (lf 13282196222757233557544) (lf 129754385448974) (lf 882793492593016864)) (node (lf 141300197744817) (lf 1153058410315284664) (lf 666609716033650700) (lf 122058407919676))) (node (node (lf 10805780629) (lf 12396644407632502292552) (lf 3342661) (lf 90164651393038)) (node (lf 1008911880453079192) (lf 141302345490653) (lf 138550545711156) (lf 8191093040436098662420)) (node (lf 2023615) (lf 13429788191944845590604) (lf 98417028759584) (lf 130852622024736)) (node (lf 97926681115943860034904130) (lf 141304224653501) (lf 8117306059743079727116) (lf 130855037943876)))) (node (node (node (node (lf 4630683653) (lf 1071984262045827152) (lf 4630683653) (lf 4630683653)) (lf 876621) (lf 70927023808609) (lf 120955675049996)) (node (lf 51131384569883) (lf 1794139) (lf 3293533) (lf 13153894414)) (node (lf 128105521225897) (lf 128108474179749) (lf 136354877866086) (lf 8191345242015231868948)) (node (lf 16845856923) (lf 2056437) (lf 12013142086) (lf 1071946878650286116))) (node (node (lf 9961593105864873598986) (lf 6241755205) (lf 3195149) (lf 81369229328398)) (node (lf 121506572230805) (lf 105180088500219139439820828) (lf 3449251) (lf 15570108430)) (node (lf 131404458762415) (lf 66527500755045) (lf 98418102239246) (lf 129752707727386)) (node (lf 12953575611) (lf 16712114357) (lf 738667307118739468) (lf 11811733552))) (node (node (lf 83418980840616371656237074) (lf 7449747535) (lf 3326235) (lf 738678302235164686)) (node (lf 105014166282395) (lf 9371954918371161194702) (lf 1035926877187244076) (lf 7231844334202947633172)) (node (lf 101716973625493) (lf 9150634525732254580904) (lf 882803943187972116) (lf 8781532972581023940640)) (node (lf 141300197728433) (lf 17114833147) (lf 8559982881516640485388) (lf 140750105870396))) (node (node (lf 101165808427156) (lf 1744981) (lf 3293511) (lf 999889283538255886)) (node (lf 88255274414894044026257412) (lf 140752589668572) (lf 138551351017536) (lf 7231970434992514236436)) (node (lf 12416622761) (lf 110016824868412175078228012) (lf 1071955128343183392) (lf 8707854082677108604960)) (node (lf 125908377215173) (lf 139104127525053) (lf 792710505600253964) (lf 655430)))) (node (node (node (node (lf 13423149208) (lf 127558113624156) (lf 13423149208) (lf 13423149208)) (lf 99740291233317385855844362) (lf 70926889590849) (lf 130851279847436)) (node (lf 33537319477261) (lf 14967087323) (lf 3309929) (lf 1062957271447273486)) (node (lf 1917102) (lf 9003074085041039229124) (lf 882803942651101196) (lf 7231916395095520575514)) (node (lf 68723570860085) (lf 2056439) (lf 2023504) (lf 127554355527716))) (node (node (lf 3288604687) (lf 6241755149) (lf 3326221) (lf 1044916484389896206)) (node (lf 103914654638229) (lf 123709890978005) (lf 810733698323677212) (lf 999920069864292366)) (node (lf 4362477613) (lf 66527500754985) (lf 12013142030) (lf 8117306070738196004896)) (node (lf 12819325087) (lf 16443416757) (lf 76971182768140) (lf 122057602613296))) (node (node (lf 117110136316053) (lf 5302181903) (lf 3309885) (lf 10737680398)) (node (lf 122058542669978) (lf 1843297) (lf 15435874348) (lf 8117288049742616723476)) (node (lf 9002857885867424759956) (lf 7449976939) (lf 1112518860265586708) (lf 1071944679626948640)) (node (lf 141300197630113) (lf 2072701) (lf 720652911562194956) (lf 13153910852))) (node (node (lf 102265185861787) (lf 134705007206597) (lf 3244363) (lf 1153011673150554126)) (node (lf 125356406538405) (lf 59930430971973) (lf 8486529204579442917448) (lf 8560172037099036901396)) (node (lf 16711688377) (lf 130307833233612) (lf 135800692539428) (lf 8781650066171335786528)) (node (lf 125358554316997) (lf 9445872510601273245884) (lf 8560136003903971360780) (lf 15570108486))))) (node (node (node (node (node (lf 548869) (lf 14764703824) (lf 548869) (lf 548869)) (lf 44535120453701) (lf 141304358756543) (lf 9395814412)) (node (lf 33537319477275) (lf 1098999269653364884) (lf 3211601) (lf 103358791122958)) (node (lf 10920940896786848227364) (lf 128108474425541) (lf 138551887888456) (lf 999880487445594132)) (node (lf 12819341499) (lf 13503584176538450182222) (lf 882808893070671932) (lf 90165322760228))) (node (node (node (lf 3020136461) (lf 130856782774366) (lf 3020136461) (lf 3020136461)) (lf 1925327) (lf 1157564759124410560) (lf 8707908114877520871436)) (node (lf 51131384569869) (lf 14698569883) (lf 3309933) (lf 655374)) (node (lf 33538124849165) (lf 1892455) (lf 1062947927746248716) (lf 107762474844186)) (node (lf 139100906021045) (lf 1859795) (lf 135805524607056) (lf 8781641061171104284708))) (node (node (lf 5436219405) (lf 15906611405) (lf 3227925) (lf 846761396367736846)) (node (lf 103914386137229) (lf 8265136760400524181660) (lf 125355600674856) (lf 1153043558988234766)) (node (lf 12886352040) (lf 66527500509225) (lf 135804450734094) (lf 846764695573987360)) (node (lf 106115691421873) (lf 2039929) (lf 1071933684510212108) (lf 990895278289109052))) (node (node (lf 2080579607) (lf 15973728463) (lf 3227973) (lf 1153009474127265806)) (node (lf 123708011454621) (lf 70925010313297) (lf 109963242962996) (lf 738671708118220820)) (node (lf 1564857) (lf 1925347) (lf 846775146974248992) (lf 122056528871456)) (node (lf 581699) (lf 139105067180253) (lf 7231862344203410636812) (lf 122058944790596)))) (node (node (node (node (lf 2483134469) (lf 15972810832) (lf 2483134469) (lf 2483134469)) (lf 15638012101) (lf 9445881518900173848766) (lf 9395896332)) (node (lf 51129237069845) (lf 1761367) (lf 3195229) (lf 1071960072789655566)) (node (lf 12416524453) (lf 130307766132901) (lf 139653010145376) (lf 120956211920916)) (node (lf 138001394393243) (lf 1144045712696983758) (lf 16577495108) (lf 990882084149657636))) (node (node (node (lf 1671309) (lf 9445804943405474496604) (lf 1671309) (lf 1671309)) (lf 6241787981) (lf 1157563659344150720) (lf 738671705165299726)) (node (lf 121506840682651) (lf 68725987057749) (lf 3285391) (lf 140746078945294)) (node (lf 1433647) (lf 135255904026855) (lf 135800423710734) (lf 1062934181703188506)) (node (lf 1135012671898730652) (lf 16980582645) (lf 1153051258992459884) (lf 882802288686039088))) (node (node (lf 1220629) (lf 1695823) (lf 3162395) (lf 1044919782924828686)) (node (lf 18144022454287) (lf 9298167940976408625308) (lf 1035923578652311596) (lf 1153052355081388046)) (node (lf 1482805) (lf 128108608659657) (lf 135805524606990) (lf 107762877497376)) (node (lf 141300197744801) (lf 1121531563521933496) (lf 81373255860236) (lf 127555966140476))) (node (node (lf 101715631349909) (lf 14430150867) (lf 3162439) (lf 90165322481678)) (node (lf 1008911880453062808) (lf 123710025212065) (lf 123158187999296) (lf 792714902975676436)) (node (lf 135252682408114) (lf 13429788191944845590572) (lf 135800424103968) (lf 140748226822176)) (node (lf 97926090784102505085681668) (lf 141304224522429) (lf 8560027917512914272268) (lf 140750642741316)))) (node (node (node (node (lf 4630814725) (lf 1153049056546455632) (lf 4630814725) (lf 4630814725)) (lf 745551) (lf 70927023808577) (lf 122055186694156)) (node (lf 18143888187405) (lf 6376104027) (lf 3342685) (lf 990899676335603726)) (node (lf 15637815465) (lf 134706081079493) (lf 139654620758136) (lf 8781641052375011262484)) (node (lf 9224227824150620029082) (lf 2007267) (lf 16576544838) (lf 1153011673150914596))) (node (node (lf 2214715405) (lf 7315497029) (lf 3244301) (lf 9932275726)) (node (lf 103914386186381) (lf 105181121531399715726917660) (lf 3187075) (lf 15838576654)) (node (lf 16040583343) (lf 57731273498697) (lf 103366105989134) (lf 738678304516898848)) (node (lf 12953575599) (lf 16980549845) (lf 792710503452491788) (lf 990888681219342384))) (node (node (lf 83418980840616371454885892) (lf 5436465167) (lf 3227941) (lf 792721498568917006)) (node (lf 122606352326811) (lf 8265145767599913156766) (lf 1026926274868150316) (lf 720657308937617428)) (node (lf 103915996881045) (lf 1117020816129196200) (lf 98416223453204) (lf 87966299504672)) (node (lf 141300197728417) (lf 16980598971) (lf 6051252709085342334988) (lf 8560280145480326545468))) (node (node (lf 85232590831888008332066826) (lf 51132995510293) (lf 3342663) (lf 1044925280483049486)) (node (lf 88255274414894044227608580) (lf 15504023779) (lf 139650862661696) (lf 8560136008302017871892)) (node (lf 12416622745) (lf 13429788191944442740780) (lf 1153019921635999776) (lf 8781641058972081029152)) (node (lf 116561924391109) (lf 9445872513900345131196) (lf 96766418878476) (lf 129749620490310)))) (node (node (node (node (lf 106507) (lf 129757136912476) (lf 106507) (lf 106507)) (lf 1695949) (lf 70926889394241) (lf 140746884644876)) (node (lf 51131384602653) (lf 14832853203) (lf 3178861) (lf 573454)) (node (lf 15704998062) (lf 9003074085041039229092) (lf 98415686582284) (lf 792718201510559770)) (node (lf 95509714830349899919687724) (lf 2023651) (lf 120958292295760) (lf 129753378816036))) (node (node (lf 5436088335) (lf 7315496973) (lf 3162383) (lf 1071938082556772366)) (node (lf 121506840682645) (lf 123709890928845) (lf 9298113862040845713436) (lf 1044956066809085966)) (node (lf 105564995961000) (lf 57731273269289) (lf 16576544782) (lf 8191093047033168429088)) (node (lf 17114325179) (lf 2040055) (lf 9395355660) (lf 129754184122416))) (node (node (lf 98966516727957) (lf 7449862223) (lf 3326269) (lf 990879885126008846)) (node (lf 1318945) (lf 53332690051153) (lf 16912449580) (lf 8191075026037589147668)) (node (lf 9002839869819446395028) (lf 15906726115) (lf 806232304564568090) (lf 10738073632)) (node (lf 9445602264933595545760) (lf 70926889492573) (lf 87970325725196) (lf 13153992772))) (node (node (lf 119857371906203) (lf 121510330671253) (lf 3260747) (lf 882802288551657486)) (node (lf 15302295717) (lf 59930430971941) (lf 125357748158536) (lf 81369229738004)) (node (lf 16711622825) (lf 138554371817676) (lf 12013830180) (lf 96768029491236)) (node (lf 12027664488512367419458) (lf 2089087) (lf 882782497476739084) (lf 15838576710))))) (node (node (node (node (node (lf 286739) (lf 14898937936) (lf 286739) (lf 286739)) (lf 57729259987013) (lf 9445881521099734106334) (lf 990868890010042380)) (node (lf 51129505521691) (lf 1098995421161226388) (lf 3244369) (lf 12616957966)) (node (lf 101716705222821) (lf 130307497681093) (lf 138552693194836) (lf 1044916484390387732)) (node (lf 105016045559963) (lf 13503516619794991923246) (lf 16577429564) (lf 11006427172))) (node (node (node (lf 81000834017453136196747268) (lf 140753327095916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1925339) (lf 9482770506747171569856) (lf 8781695091172493295628)) (node (lf 88521223397525) (lf 16846119067) (lf 3342701) (lf 120952453726222)) (node (lf 59927477723173) (lf 61029942616135) (lf 98416222961678) (lf 84667764621338)) (node (lf 139101174472885) (lf 1859763) (lf 130853897093200) (lf 8781650068370359042084))) (node (node (lf 5436219425) (lf 14832738445) (lf 3277077) (lf 84667093172238)) (node (lf 121506572181645) (lf 9298167940976811344028) (lf 126455112319016) (lf 1062977062656868366)) (node (lf 483379) (lf 13282196222757368004680) (lf 127555362160654) (lf 103364830920736)) (node (lf 106115691421857) (lf 1153058410315284712) (lf 5903624713299868942348) (lf 12617121852))) (node (node (lf 1253401) (lf 6510223437) (lf 3260741) (lf 846766893925957646)) (node (lf 864779649745649816) (lf 53332555735073) (lf 9298113875234985246772) (lf 90169885884436)) (node (lf 2023609) (lf 2056427) (lf 882803943993278496) (lf 127554087092256)) (node (lf 1613893) (lf 139105067049149) (lf 738667309400621068) (lf 127556503011396)))) (node (node (node (node (lf 4630618117) (lf 17180917840) (lf 4630618117) (lf 4630618117)) (lf 15570903236) (lf 9408965512754617893054) (lf 1044912086343876620)) (node (lf 33537051025421) (lf 135254830145746) (lf 3244381) (lf 107756837699598)) (node (lf 15637749925) (lf 134705812644037) (lf 126459138850916) (lf 127553281785876)) (node (lf 12819325083) (lf 1144045712696787118) (lf 990899682174271556) (lf 999889283538616356))) (node (node (lf 13691486349) (lf 7315529805) (lf 3318163) (lf 846758097832804366)) (node (lf 86322065875085) (lf 68725987057693) (lf 3309935) (lf 14764703758)) (node (lf 12819243183) (lf 135255904018658) (lf 98417296834574) (lf 1071941381092147226)) (node (lf 1135012671898681500) (lf 16712114405) (lf 666609712007069708) (lf 107763951239216))) (node (node (lf 83417800140907063963435012) (lf 5436465223) (lf 3195163) (lf 1071941381091704846)) (node (lf 52229017165851) (lf 69825364451415) (lf 900818886352863276) (lf 693635711844433940)) (node (lf 33538661720085) (lf 136904835899561) (lf 135805658841102) (lf 8117450185926272122912)) (node (lf 106115557171377) (lf 1153058410315186360) (lf 693631313797922828) (lf 129754989428796))) (node (node (lf 12416393365) (lf 14698586323) (lf 3211591) (lf 11006148622)) (node (lf 1351717) (lf 141302345490593) (lf 125357211287616) (lf 96766955749396)) (node (lf 3825639449) (lf 13429720636300764741676) (lf 990890335050367008) (lf 8191345248612301635616)) (node (lf 97926681079912863791333380) (lf 139104664527069) (lf 8707601870102859120652) (lf 8560280149878373056580)))) (node (node (node (node (lf 1646761) (lf 1153052355081388112) (lf 1646761) (lf 1646761)) (lf 876623) (lf 70927023611969) (lf 127552744914956)) (node (lf 33537319477269) (lf 6241869851) (lf 3318163) (lf 999906875724562446)) (node (lf 15637881001) (lf 134706081079461) (lf 98415686041612) (lf 720660608143589402)) (node (lf 1548349) (lf 2007251) (lf 2023494) (lf 120957285662756))) (node (node (lf 3288457229) (lf 5167947789) (lf 3260685) (lf 990873288056143886)) (node (lf 121508719730843) (lf 105181121517887267174711324) (lf 3219847) (lf 15972810766)) (node (lf 130854635831471) (lf 57731273498665) (lf 135802302988302) (lf 738678305187987488)) (node (lf 17114341567) (lf 16980549813) (lf 846753699786244108) (lf 11811815472))) (node (node (lf 83418980840616371656237060) (lf 6375989319) (lf 3506473) (lf 846764694902669326)) (node (lf 122608365609119) (lf 9371954918371161129118) (lf 1026937269984591916) (lf 720657309608706068)) (node (lf 6936804533563976614036) (lf 1117020815994978472) (lf 135799618797588) (lf 990879885126320160)) (node (lf 106115288670369) (lf 17114816699) (lf 6493974566855176880140) (lf 8781641074365243818044))) (node (node (lf 85232590957989897477251082) (lf 121510330785989) (lf 3162443) (lf 1062939679260966926)) (node (lf 12080971941) (lf 15772459235) (lf 8412670170690432434248) (lf 107762072190996)) (node (lf 16711622837) (lf 1135037413930598604) (lf 882803944261713956) (lf 8560289137286418513952)) (node (lf 125358017413317) (lf 9445872513899808129212) (lf 7231970430594467725324) (lf 14764703814)))) (node (node (node (node (lf 122891) (lf 130856648556636) (lf 122891) (lf 122891)) (lf 1794253) (lf 70926620958785) (lf 8560280119092047478796)) (node (lf 33537050976269) (lf 16846135515) (lf 3195245) (lf 120952453644302)) (node (lf 1917114) (lf 8707908163813707907236) (lf 12013633548) (lf 96767358402586)) (node (lf 95509714830349899919622172) (lf 2023635) (lf 127555362160720) (lf 130852890460196))) (node (node (lf 5436219407) (lf 14832738501) (lf 3326223) (lf 1153002877057400846)) (node (lf 103914654638221) (lf 139103322218709) (lf 125354795368476) (lf 1071977664975962126)) (node (lf 11879694504) (lf 66527500738633) (lf 1466382) (lf 792721500716531744)) (node (lf 12819226783) (lf 2089207) (lf 999876089398542348) (lf 140749300564016))) (node (node (lf 116558702772373) (lf 6375989263) (lf 3350935) (lf 1044923081459761166)) (node (lf 53328528793625) (lf 53332690051105) (lf 7822257255745224917044) (lf 8560009907512451268628)) (node (lf 9002857884217955877012) (lf 16846266603) (lf 98416626106394) (lf 1044923081460154400)) (node (lf 9445602264933595480224) (lf 70926889492541) (lf 8191075021639542636556) (lf 1062957271447371844))) (node (node (lf 119859250954395) (lf 134705007206549) (lf 3293515) (lf 96762392346638)) (node (lf 125356406538405) (lf 57731139018789) (lf 9298185943824139583560) (lf 9932685332)) (node (lf 16711622809) (lf 1135037413930598604) (lf 16577232932) (lf 103365099356196)) (node (lf 12027736546106405347394) (lf 70927023726687) (lf 107761535320076) (lf 15972810822))))))
set_option maxRecDepth 524288 in
private def p14455 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a20d9c42b08520eb42074195836606521eac3d5032a06e4421428787220e7c14348878626221a23dc1e508f523c616e826a90ab0f5408f4409838210221e6c2e504d50aae13582ab06d50b4e23b849d06e10896112885505a607041e648ef844e0dea476c227058923ae14688a384c6228a474c0a701aa01f2473c3bd06a10d7e06a80e886bb0b0c1af835d04f609dc1d548e583b60512471c477090511ee43c835b08f511c61358471090d238614b847891bf010c3e348dd84e607b246dc4a508fd236600a830103e111ee238847a916308cc13a88b5092222c2420c2fb1081235e11a81ec916b004c45a42a7854e0a9446ac307062a0eaa10dc8390435234e18980fa91a310ec01348cf86b60dba12ec25d08ed23360ba815a91630b7c45848cb816601fa43cc25910f10fbe059805e84ff09141f7827f059509c613883aa91770ecc45d445f81a2117a464c05d0776017a26dc32709b5231e1af835d07552316122837a9187017402f83bb02b10c5e07b80f9062e056a460c319117f042407c48bd889e0eac1af8228915709644554193854e064c03f48bb82ee0f2a185c361061522d611988b49173045409f48b785fe07ba45ac27503d90f5e0b9815a837b06f41eb840891670874112837a88a3114410d48b1852a0aca457c07102d922ae17f8207115522b62368460915707bc193846108da07fa454c1b90329229e0ed8141028a229609784b086170904185837a85830dfc16081fa9143228403a48a388020b4a03ac04b011a01d2450c44d111d227e230829708ed22760ca83569137060408f44498892129a1c6c227071922660988142912f04bc0b64895822a050a449c0a10016009a448c0a700bd223e13a81f0911b1004214400990660a5c03a800908ed222e14b804b00f121e619381fe90af07fc1c38847895e11ca422c109028912de0e4887c896b08fc13e81fa896304440b644a98216051224cc23f03ed125e00e885688bf002c42341df8042077a0f6c1e303d907c60f181f083d7078c0f541ef83c607ba100c1e5040101e6010807880ef008403b41ff83ca07fa19ac333066901d601080748067007c01941fd83ca07f2013c01d004d117622f845c88a7117c229444988be112221fc45f087d11e625b847888831264220445b892e116a238c4b108e111de25a847688fb12d4254421b88fa086a23dc47b043511e623c821a88ff11fc10d447788ee086a420c23510f105fe1de817e907b0efc42243d187820f421e3c3bd078d103e1de8840881b0f0441e4409877e103a1e6c3bf08110f0e1de83cc869f0efc206415b8292056a195c3c106550cbe1e0832e86530f04194432d87820cb2147c3c3051d0c8e1a78322908f0074044804b108e009a036c16d00da054c02e488981ee0ee42254887821603e2227c29f089d22160c983aa9107087411182c4895f125c2574881860a0c3c1d5487f80d6017a43ec1d702d921ee0e4813302850e261ad8388868f0c9c1a3487983de21de1e7836e818308fc060487580721f1a439c11500351c5e1b18131023512b61f182b4889f0a741d54117822e05b2042c44f01360212227c5db011e1c5a1b2c4b7089d0d5e1b2812085eb0d5c1aa82f5065d10ce25b843289231244256846689470f8c1b84211842e085410883e3094506560a581948b9f0d9c1d544a389460dc2042c0850b9d16ee2dd80410cb121c62468484893f127c25b8484888712dc221444589621112226c44d096a1182437c365075521b6123802c90a30a6c428426d878609b2435c071021a006a1cac39507420fe21c7c401071d126e11f849a805702a4015821f00f910ee22f843a891b12dc24644a3894621a641c82b487eb0ed41fa486786c60482432c2a300f9218e12380c085b30f0c1df82d890c3087c10e885f87860efc169485d818603b2228c4ad08a1216e17e878089270dc40ecc4a5092507360e681d902d9216641883708ecb2064173876490af08f4005802710620dba252c49709492156112822705a9060e1df81bd030501660a4805902ea056a429c16501b5214617682c88903120410d484f88c61212244c43b08be12221e5c3bd0795213625b849e906b0ef441a417f82fe20d2425c5b5008619fa0efc29901a201d2072c0e503bd118e25b8462909311b424e484780ea0a46419843084db09b414844b38876117c2354407876e05721e9c3bf07a6101a0d3c149034e05c41db815a82bf05240af444b829205c40ad440b8966112a1e4c3bd076605dc1e443d185ea0caa0c1c3d7081505660a4815882bb05240ae414787a2051c0c1484587a61022421c361023520fe05e80ec888f014423383fb895a111a1fbc2a100f9055e0a48156875f0fec1c983f686470ef41d78840863f0ef441f41e1863e0e5419141df83c205940ef449b817a09f416240c1818200aa232c0b9005510be217849a8493092401643cf89420e5e2588464818f091c063802a82fb0ef40be428b848600b20bec17d079d0a0e1418397051521060be83cc907f05fc1e6483d85ea0ca21e3c3af078d20ee11a82fb06dd10de21b8839895a124241bc1e3046a0c0400a81ee830f01ac02e407b830e034c03d4835875a0f2a236c4b508d910f625a843c906712d42264831894a125c21c4455886a12c422a482f85fa0dba19bc513066e132219ac3350a05) (q (ReplayFast.packedGroup 6 0x1e6a210c039040f202410387f287fb262c15786b304161a921e2c03910110e26096868d06b6094c1c383270d090abe4c581db001e08dc4c782af084204a40a28141020204b401c897b0f2207bc09884690f261294257842f06b609841c4836b06960ff41ed83c5084910861b481e703c200e4163c97b09b10abe4c7898b03b60da4007823703ce0a440f78469072e12942178487055e04a40a281410cda19d408081310cf2243c16d842c855f003c11b8369131e079c4c5829103de11ac21d81db004e020c157853b0a7a0b1c17886a70966029404886330f8e192403d83ac858f020c076806b0c6612cc04f86a70f8e0fb416342af801e08dc1b481e713160a440f7846b0876009c0418397090e11a425281db10ee264c210836d042e0f6c13582db055e03b4074842900e20b1c0e085429327076c49786c8931f076c42242c7931e0b1a4c8c1290cd910b61ad834b06d60f141ed842c931f0c7c216498d92221a324c5c1db022a05124c4c80504ea1c0a4c3c1db022a22624c2c6a5107f081434e45cf80d620fa22fc0a508bd0dce18083728a8b076c25445438a8615140b6435782420d5c2e7498380b606ba41dc35b107523d613a829511e9260605e82c692ff02841ee885892fb0524030497b86020bec3c8497981860b1a1b3c3670235128e0b8816c87a70a5c1e943cf86b622d41e784a2885725c4215807483b307641b64977817200a24bac8b5092225c24b5c8370602049c4b54973817203b24b8c29704ea0234159496f90c6207224fc49f04d525b609183e306d925ae1f18958822f045c457801a86930c9c1a4496987c6024c15a48f184a223c24b3c84f1169117611a81ef079e0dca0d0c1a108ba11aa4b2c35b04b211da23cc35b04b211e24b1c12307c60b4a475c0af00510a4e14988ea91f322d413a809911f2119a4b0c2750ec5256e010895a833f06040cf495f86b60dc24aec2db04d5256e14b88fc92932524135495988d212941b64957909e20da3bec48508c620dc3be4955860221da45bc015116d254e062802892a311b443c494f909e07aa43bc35b10ed2536171876492970944171826a82a704340a944a38246128a0f4c1e9056d0b4e1ad82d2929323f4241415382a603da4a3c4a506e5124e16f83e30925232e15088ca834f03fc0d38144886f08dc0078091128a10dc0134945852e024415a494383a206ba4a0c21f044e0df249fc8b5089a01d2400c20b040a2002449c1d10fa7076c3e9411383ae044c0a244b3916a12cc449493d86c20dea45ec2451179243e129826a9153047c454811a834b03f40d2837e91cf0f0447348a1848a0fcc061885090fb22e40a2812f10f907760ee814488bf04ac48743d380262282004c0210011060e1e9818285330a6422f4079811201e247ec22f11f924ee12983cc9157005445543f185de0fc2447c013111d241e12d81fe91b30bc448343d5846a23620d2c1a507a9224e11d8892911702344454877846a21dc0f74939848607ea02dc17500b5247e122891e926f07440a248c5822a2312197c32f11760d4249ac3f3016d1896087801a816302c40c48624926709cc496493187720c6a497c1310281245603580a7125212dc48a492d80d622421fbc29b058b0bb416240b381660fda495c29f11a902de15080b70595213e427826a91630264458407b815601ea494c8af0962006a03ec0d500f90a8e0c2812f023101f615180ab00f9249e1b0818502392496065812d006523a608788c5861a03e2420c205106d20d61b088c484af079414a825708ed12b615188e884bb0a5412e442183c621021a7c20910f106de16e88fd091612b20c1c34f030606dc0d6417b884205ec41a43b3818605da079c45501e505de1f682c882b305dc1d9815892470fac1be492185ca187248fc3f306f90ec611e8026863f0ec418f43f1880a035c16b437987e20eaa058c0b100fd00be05a8379005d055e0ba8156923b063c08c42cd845a0b3248dc221023d246643882b4922f049401348e391c609aa075c06705b603aa42ec1d110b9245606980e682e705cc0ab4913817e00a2488c15501ed23be10f88ee921f0f8c1ad8858921b094c11588b5109e0f3216fc09d05be12b614a8239095907de10681f685ab0a3416a490b8312047a158c1ed09220ac2481c30d00d10ed61da82848d370fac0344677848607d20eec17903b919a611f81fa83fb096c0fe4291852219a433a82fb0ced0a4614882ff06021b1a148c69b05fa1a62064c247019101e6025800b00f20a4401347fd8ffa1fa4102880a86eb030c0d6405b80b6240a1b6c36d04260dd2484c0bd04fa018a483c0c307da0b1a301c30105fa180a482c23505f6082c0f7490387760572312c227023d17b62f683010c4923fe12d803282a3004c0a84343868623fa1bbc227043e0dda480c20b04121f6a1a1c90109920d0c2884901868a0cfc26248ff898613f41a0850291fb0d6c129847691f70be40fc42d581960b52166c29504a211e2163c2c7043e0b3247cc83905710326064802e90b308f442c802691ef02b41fb419b911601540cd82b691eb0f8c15b4075852e01d2479c361023d125624882b68857114c24a440f8862009a1d6c06f02d90e0603581d103ae230a0a8c22b03d901be037815100b90de610f807f831201fa034c37904420e02032c06501be) (ReplayFast.packedGroup 6 0x76c44a42c786021172157c2050ffd081e40382050ff1070e0e8813c83430b84135415586020dba03cc1ad080e06a2037c25f08ed009603c806f040e0092037c07900de0094101887300e2045443d859b0b3205b2037c079004a081c012806f00f20684188810b040621cc15e80f7029223341518154834322fc037414d807219ba037c06f004a0da40f3814d03c20b1c105836903ce078421484d8829b068403c880d060201bc0128203055e0da4007823706b60dbc24e84a70876009c04186a504c2070c3e3814d013e0af4385414d8f8e003c037835b004a080c0a682bd0e05070e23e820303ce07440e1811510e604f4151812d070e22bc1928391073a0ef4125c32106a50686125866e80df04ac012806f04161f1c0e88129108a1e2a037c12b00de06843e34229877223320d0c06f004a081409587c280df0744094806f108a1e6a037c06f0546042c012820300f203dc0a481558b3624a203cc02500722612037c0250252080c2be857f022a01b600d807104510096157800f046e01e4012815500da0bec0f7846908d6129421d883b004e1c5c037803905a101b60aa802500f201b4157800f0e2e0d2c0d080390f8e20541c5881286971b2c31d86c907161a2a0d0c0390e0d0096012815503410a4609688fe84cb227c45a4025825605543e3800f046e04ac03681550d160bec0f78469095e009438b8109071204fa0aac025020f07444224079804a01b4157800f046e0994083807905f607bc01c81550e2e0a420aac00f046e01e417d81ef08d610ec013808308d212941b683db07be21d40aa894280f30cbc0b8803900f220520b8c2f9117d041e13282af001e08dc083817105f607bc23484a510761c5c037c68d00de1b320b8c06d04ca0abc36581070d1605c438b86c882e30f7c007823706b6257c21084a10c9a0e5c49988d6820f0994012806d001e065c0e880bb02aa250c0d483db02e20bec22e835b020d0996132834b03410e960a9889686970094197c155021203da132c12b0d0e003c11b806d004a04ac0b882fb03de11a425281d1017605544a181a907b60614083c717020d06161ad836a820f052c4c6854f020e06140b641718a8e152434589110546041c0b6402580da0abc012817104c90b463e3809f0e1105c601c812b02e207443e341718e2e08dc1b481e703c200e40948171001e07bc23484a5085e1e6c3ca8793028a13bc1ad810106d6106c1a5429188d212941484079801e08dc0f78469094a01e41b64265833a0992148c8151076205a132c36903ce078426c419d86020bec3cd417185f604a43cd402580da0da40f3800f046e0a440f7846908d6129421d8025033a05c41328027010607441b683db035a062432480890c6509960128990833b0094007823706d2079c036829103de11a425282af05a20db4356807987be1f1a012c00f046e0da40f3806d052207bc157832f004a0b441328686804b0cbc157806d001e08dc1b481e7052207bc1cb848708d610ec23484a503c20744012802706de0db40ce808304320f6c26a81ad083a06040c4863f00f21942012c2af00da003c11b836903ce0a440f7846710720784094867b004a12fc06180ab0ce2190c1ee82e512890cbe036836903ce0a440f0817109b20b46094812b0ccd05c6036836903ce0a440f0817109b106761b7821704d505c605d8025097d01b60b8806d033a04a4125c0390f15070e0a4814b035106760b8812b033a01b20d0c12b10e90676085893710e905c60b8806d055e0cba0b8c19d00da00e41d281710f8e067e08a893682e3003c0cb83df033e01ac0b8880d0576117c3c6419f87be003c11b83d908d610ec013809f05761b920cec237001e01b401c83a5055e0da401181e7022a0684137824b033a020c05d802711321f1c21c81c307be04c422d819f10cd068608a803903420b443e343d9906e1e2a0d0c03907be22640e1878b0e0620dc04f814f03410e96085806d001e1c5c01c80f7117e044c422814905f2072443b85a902d90e2e1ad814c870302f443f432f8072203a168c1d1125d0af6035887285770c044ac8836829b0f7c04f885880db01b4095811502990996007823708d610ec0138469094a027c316863f060201be1ef836c80db01b408a82af00de053649b868680df003c35c863507be027c42c835b0f2101b603681290256053429785310cce02ec0378229854605b20a6c115122214dc29a84b7108901b6036826f029905c605e805d0292017c13c88c91186059c0b2817101da039c17682bb057a036c13288cb04520f64437426f80d6045449b80bd0226230a0a6c02303ce0da4125806d022a0abc0a6819d01761a1a0cec11500d6017c02e88c9050222ec1d2826f07020c840a180ed01ce0d4419782f305a20e2c114414d801e150429f86af096e117c44c86b680db045403582af001e08dc49b8489017a017c02e82730292235c234846b094a116c21d80270d72150434383df12be01b4047814d10f6193a0a6c06b017a01740a688cb030206740e1884489130abc00782370d721a94343869d0d5e093c05282e5004e1224135462f8c6e18bc25986888c6f027c05286368f231c5c35b467585f203e22a1c09f004d10b6096813c88430f7c047885887fb150c21642af855e262c21083fc8a87082c103442d840e08143fd44298602))) (q (ReplayFast.packedGroup 6 0x152a031c0c70172018a1e2c39d0a9600e414585248783052403584a287570e742c84281807214e2031c399075205241408062871f098c1c7435587e625e209bc14b029204da0d4c285127104de0e881a8823f05a40a58119023e0d8c09b41d383a6011c0e9803f0a55074e1d58039007a14640e9828b0acd074e1d5803d06aa00e428c82490ae208bc2b4836f0ac2095400f8841040a119c41c83c50aca03244a9856f0052154413a81d301060f0410c82b6878b0eac01e8355007214641b78561049215c42b4884108d21294180822f024e233c38b85728783078c06480b50ade09942ae43ab829614ac0218517074b246c016439f82960c820e9c14b02920f6c1f183dd0aca15d40e981aa873b052c47943798292234a1b7c10908410d56299803d0ac507e611c849d09160dbc15982f904e607e2189c31309310d4e4a8849c859b08b4166848511e10d46116893a8693053c272429d853a24aa186c8d1094d0c2622880748607231c22e427f845e08b43f84279801a245a138c22f129509be1048348839f0bf40e740f3813e053c0798026849b156c2ac816c849700544aa41ff840a082c304415782ae006a0eec1db05e203b20ebc9610db1073e094835b092d07261f38378838b0ef41e08391073a092a0ddc223043a220c1fa82c8834f214c073419384f2017a0bfc5030a020cec261417b908a05660848889117d03ae097891c812b22d4233883907f609d449f804b12e2032c075805080bb025402e83c4812b0174359406983de0be4034405d80ba026c04a4113807200d436b405d812a072402e819f022605640bd817f096600e4402417f80721f1c092878a82f700e438141138392067c04a8237001e0914089817b00721f1c04f81ce82f723140cf811500721f1c09285790af61222089c09500ba00e42aa8557022502560e4805d012a05fc0bd81bb02fe064c0ac81a683770d4425980430cb9064e0bf811502f605140e98389080e196432e8665121a198a0bfc237001e067c31a817f08d610ec1aa8159032505fe45a86ae812b072402e8237001e231441a82f903de11ac21d843902fe05ec04a8027034f1a1c092835282ff01740e48439001e08dc41a82f903de11ac21d88c502fe064c013809f0a6a14dc08941938d0e0494337417f8a4e14a4089c8b9025e044c0b6417b8c66010c315415982160c340d38902812b025404f865680c30a84061807e80bb018402e83c4810b00e4042414190aa22a2042c0350ebd01760e48061038a08dc007805d010a0be418481ef08d610ec0138039006a1d7408a808303ce21fc140839f07521222042c085013700e401a875c810b0454473893d022a088408f814b0911017603081c9038a08dc007802301360be4181830903de1184235843d08da10ec0138039006a020c21c87c700ba15b43aa856b010a07f422788cb051a0e94047405d918a01ac1c0827900ba230c0a4816703ae22f444a80e7049a2492088c17f02f603b204dc8350391023e122827f05960f941384061838a0724030808f0d7a08dc00786a90086197c04d868b014a009c21a839703de07b417c8273125a193408885490a8e23bc03488b307b610dc17282dd09621b2c1f886c0822315242a38488813707240e280610a92151c0f38140811f07240e280610d52026c04781e700d602f425081090222230a04dc4390391023e021865e80c3018435280430cb501860478237001e067c03082f903de11ac21d86af0d0e02940134061833e023c11b800f0d5e1a1c0528027086210d4236839711ba0182047c115087208dc0078159106a0be4181830903de11ac21d80270106026c02182f5037614b4295808f04f219040c983aa8137026c32c41bb8106091402182f50a5a14ac047844f0c820b2c46580b307de0fa40dd81dc82b323141374061822a239c035887f00c225f4352869d017612dc12781ff09520c940ac42c5853602f416241cf804e10d41cb81cf03dd0e9613c8884839307241ec8039101507261ec86b4838b13640e281090842072425f80390b420e9226cc1c5021210840e484bf0a920e961d2884289ab054c0b641c583920714092879a839312fc0e288e9022a049426a8035024a072401c8736839304540898145007207242bc857b02d91356297853109120d4e1a98652897f071409283d903ce12fc1e587a885730f8415c44bf897e00d41ec80430d5512fe08a83d9097e00e43b085a30b4a122225fc1150cc2152c2a684888947029c02e41cf85f224f20e2c1cf006a073c0e2887503ce00e42cf85a10ebe05060e884a1114a0502250c06b041e006a20ec12f124d071643a8115007224dc2b5856d0389073e0e7841d11be0454021853d0a7607160e28144839f1acc08a81cf0cae14dc29a8489896e05120e7c115126e0514296852b038b07140e7816c88bb0fcc122837e88b70e7c140443986c2247a1e5c109084222fc07b815307720c6c1ce82f7112e046a1aac62f004d0d4631984b30d4d0bd602180390cad026e04d87c682b305641a842a3822a0d5438b82a3028a0bd40b681d307320f2a1aac3c1077a0d52214c1d3028910860a480f6883704bc0e2813c87b3106c1ec441d80861aa220dc035080f010c35243d9804a196c01c875c871304c409f4353806a010c3364189831204621a5c14909450c86098886685a3) (q (ReplayFast.packedGroup 6 0xea40168247040a04841dc873b024e092c38b8774877325ac39c43b7845e09d445a88bf05f206a21d9c12705750ea632d803f0e8106e61d2802d02a6088408d81b902d90e9e1028450856709d41594371873622a215ac29505ba0ad20fcc20303f10d0e124876883b308b4117877283370f8c11783710422127a046c3e303b1015e046819a80a700fc2de400180ae0004029404180820d0c02280370cb10d0e02083bf0e7d010601a8043008219fa0bfc34307a205fa1d1c00b0112009a1cfc23d119d0e66093824a871b1a2c062863a87172044361803d0ef50dee102860486ef26243ee436f8f361e7c193878686db00ec01b85da869b17cc01a873e85eb00f43404085810a0bd435480430b810cae2ee8227807a16f2112c2270449061e0c384b685d7028c1954177818605da0d2c2eb03490c4e0058312866b04843d54265846609920dbc295036d0cce005897e865708e447a431d84720f3a18cc23909250c4e095838a82c3079423c410587822452081c10502c2040a0e0c1c110790b2604582330026066a15cc79b0252049c2fd42b1813e09e2156c2ed0b9d0aae17282b8834309440d042a384660ac2150c23311f109661198495080105d612c8856821b043400d817501ed0a761a6840c8513094c23b42858e4a1ca4102872a85032614349424d84820c641bd41d9852e024c09381d9056905de178817681130934044872a849b022401c864a848708fc10681f703ea0c141878277089e072416441bf85fa0db20dac29d06ed03f607e80f88353119c41c8469094a028c1f182b704320daa0adc3b702b5066e025829704ea22d4230846710660fec41c819a82930d844858148834b0a6c1d940f386b603ca0ccc1e3045a0ab2090c7c70d0e04842fc82490f9e1c5c3e881a90efe1f0c0cc820506b608bc00f81e3060220dc2348461072e00f425284870e8e03cc0d241a98b0e042409fc0f7027e06d40a24059821222fc00d80f7077201620d2c8630f91066614587c0831f045443d811682431f1c01c86868103063c0978121044e02020b1c84b0ca9052e445844d080103f61eb80fc82930d8412088f30632069208fc20d062503ce12982ab11f9030611b88aa80df007c03740bf837e05b2031c3e308b5013e1ad82610901005e0a583a5023e0e740278063002e0ea428e40178542009400b40638a76066428b404f809e047c1d1839902920a242c5816906d2030428d836f00c6218c21580bf0aee154c2c783e307f2053c27540c1809e0a042c5404f823e001e060819909360304003853b009e167411d801d001a03cc2af8091052e0e741cf82a10b4e164c09481a881e714ec1e08016809f05244848016800f001c1ce82a0802f00d41c640078486001c2cf839902c60f0c1d383690656013c00b833306de0c72027c3a7073205fc19a81090639001e06082430aaa002c126820d061604542bc82a1025208f400d828500ce1f1c0a7809f004e10d4222804f00ae001c13988fb01e50a1610681630545090e0cc80c0835310dc20740c181820a2c28e40c186de05a41b481d3074e0e6428f8243018211940d4831d041a0a1224dc36f0af10ea60b481d3004a147a142c2850ced061e0a48186850b0e641d48863050906a61cc83a9035110ae14480bf0b09108e01e85b48227108c2e381130c55108e21185af007a172a211c113008618ca067c0cf08550346068842a87a701141d543bf8086011401c8654877b00fc357434b848207ea19fc65b0d02011c3524335866a0cfa1a2c3d30ec50cf63e380a301261b3a0dac1b50695021617a808509350ce62e0805d0d310bd632f80850bc10b5e17a82d6866f0ef41df842282ff0cdc0bf8339068a131a19bc17f0a260cf42644335866a0cdc28044a38c2200f42e1433f89fa143c19c8510866f0cfc289433386660cdc28842c7813a049c1f182c6893700f4307448987c60f6223fc3e3014609d425e4477845e2522202c8b5072e121c21c43d98f8e0f642fb80390d050f661ec85f88683042425042ad88fe238c23b84a508c20dac15681ea85af176401e85b6812b023404a411d880a06fc16b40f5844223b2078c3610239000e07a800301e10cee42d87e6858f08d441b82c708ce086443442c7802a0b1a0d9c1b302850cce19d84c50666131a19dc3410676143a0d8c129092d051e0d88146858b08fc162442b846610aa23dc23312e1117611788ce88b708bc4af4451846625d221cc22d11e10f4e06e894c826f08cc1e940bf817e04da13fc22b04fd1006119888e871b074c2b542a182d2168a0dbc22d036d038612c847a81670a8413e80b3093603844484325815200a2146c0830051098e192828d0802228c131838c886f07944b2409580260252210c06b0176039a203c0a504f10fd643c8847070d0b5610f821d11fe0b540fe4387864e0d6c12c8386838f1ebc3dc82750ddd01e60b281c7037201e21f8c5ed05f60bfc2f7408f889e023a1f7c12b013e125a162c27d05890f9e06a88f687cb0bbc44643e184fa0e021e2c39108b50eae3db85f506f300e4340428983a6162a126c10b06f1066601c853e82d305a401c83e482d3147c1e283ab03a60f9401f886300c60e8c1cc816902c60ea40a5814905120e7412685830b560dbc13a8581122616241fc814f09ce137c1f081990b5a076c27043e5873a) (ReplayFast.packedGroup 6 0x754343402181c603ec431806f12ee09fc16f8165007e04d40e387af04aa0bbc0a8846f02461ee40a387bd0e3e1bbc1ad802082a3118c0a886ee82cb00fc19f415b8c9e18f402b868c828f1bc416c8720826b1eb43da871d0dda015c04a81d50f55048e483826303f901d601f80e280cb082c3594051852e012c03a888b056e014402a814702de1164205806481f70eac02980e38f6e0a3c124880f051e0a2c147891300de0a3c431880512ee097c431828305be048c3ee82df067a1f1c07183db026a1fd42c985950e4e1bf414b82c90302080c17c8301022e1e140b2810f02b603ea09ac23305de0b7c381813500ae22d4396864908c2119c18e846d10721cbc0fe8293056d04d611981e304062614395801f04b60a5c405859b0b32258c08b880d026a0e3a071c7f304661f1c381817306b2015c396847f063a038c1f2872e86b308cc0f189850e56007c12d82971016258c23f880d01c60f920b9c2330f8e05cc02b872a82e71f1c10186250036202c3c5817307c6053c2734123841e048c1fe84f885bf02a406a886482471f7c34887230fb2007c12d829703ca048a12fc70304ea1f72055c0d5015603a205ac06b04bd01be1e180b500de1ef2138c2df10e209c205ac06f016a1edc17a8740816b02d414583cd00de02d43db891306b10d8e4bb86ee86b3218c3dc833f0f5625dc3d782350ddd0cfe1e287ae84fb10c41d8425f817603b2111c21d044605da0efc00b0a85022e009808b0096241422681de816b0eac037c25f016a09f4037804710c6196a13ec25f077202d212fc03f016b097c037886d0169073617881cd0b9d097e352806f10c609f2037c25f00de0b4e01f86b484bf202c037c06f007e097c1e8869284bf097c03783cd07f200fc19f803f12261a1c4c2823512ee18d212fc3bd00dd08d61758491116901be1e8806f0fb9048e48987c707c6048c11c82d306b21f82037c805076e0f341fc84030d4a08d4087867500dd08d614a825f046a078c48987c7003e258c1f1812300de0bec409835986c61012037c9130f8e0f8c0918295046a078c4b6849d00de0d64202c91300521374054814088070f341fc89130f8e0f8c14a878b0602100c4bb87028807028c0c043f980a600da1f4c2dd10390f4614583d087af0b743fb43d180a60f421e9c2e30bb90ad621c887105690f461458036876f0edc35243cf84ea06a445a43cd8f76201c01f86b0879300e430d43c785160f1c02180390cc50f1e2f1803d0b890f1610287b28007053c15884550005014e022805287770eec1e2841f082e14521e2c3bb09ea104c27843bf852a072a132c22d079905fe198817e80af004c02b40218042099207fc3c701fd0c1e11c83068367093c0d9408d847202320d4c239035109960f18264855708b4155433b833a0cea0bec10d02d9058e2e8808b0b9903fe1e4817d01fd00de01b860c816b058c05a83bf008e108a1ddc50d0a121054276434d85fe072a04cc09903950d163df82e50f710c8e3b282dd06890ad611682b4839708cc0e542b388520c8c2124259807a06620e5c40109220aca0c0c27504b103c6096818101e106ce12882550d41058e1a68162826704cc20181cb03650c5638b83c280bf0f1402f415f8482057c1dd831503f50f0e124836d851e0b161e985bd06da0a3a01bc0370d49023e162808e851f0a3c352416382c616ec1e0c04703310ee602285bc86db00fc1d5434d86da0d32147c7b704fb00dc3064193915e21ca047c06b017a064c13e84b5051e023a1dbc03b0eb9029e05388c280ff02ac03f43a98212070a1bec44b10890d7610285fe848b091449a43378412185a183c29712d102c631a80b10c950b2e12083e905e2250419b835d06f9034e2e78083030d023e18a8307011d02060698080836b06d416543579242184a036c115041a01b2156c0bd030e0ab20c8c19106ad0e9e40f82dd10490e3e1b1838e874b0b9c0cc438b86c604c41c743438592224c04a42d9874e0b2404a82e50f5607543df40d982d6036416c4063824e018a190c5ff03b30c2c30b41d3804223820d0c129023505660ac813c8333013c01c865a82af0e5c24381a0829705cc0ab404f809e177205ac3bf0bae00fc2d8404f8516013c1d48199016a068c39a40b58332013c1d48029016a1c6406487570e96254c36a827503c609243ac830107aa052c230818112b60c843ad4199809e1d2c1d482490eb2074c3a281990e6a00b40148059048e080c3ab83b703721b520ccc04f033221b43ab4199809e09243ac8301045e066436a8275035210020ccc04f04921d64180822f11d61c644b582690119013e145804e823708bc417404f8cb6079400f83a904920d0c0648953005200b40ec80b504421c641dc81a303321d3c3698297023604c43a9804f08a60b5644d888a834700a408483a5034603da0ccc205005202d438c802d0442020c12480c903b2254c0f283c103320f0c1d38405127e22d408d82db00621184098843d08da0b541c543c392a61b621e0c2050442095436d873b009621042308397087a20cc236848703be1dbc08d812d12ba0b521dcc7510ee61b8410283a7127e22d416d82dd006211843bc843d08da0b520ccc29704aa007c1ad826503320c0436843438752074c1a18371821206e40ac8144837300b411088eb06e206e21a1c3430e9a)))) (q (q (ReplayFast.packedGroup 6 0x562000c0190002001c01c814d0d6a00e4359835b007208c409c8103066a027c31a40078002006400e80070bd20cac30c826700ae0d6c30b834f05fa0fd42378473025a2134217811b030a0d1c137841902021f4c09e4007803a001c30c405385da13a4260832901aa035c07d400784a608bc07040018032001c002823f041a04540fb81f500360be4139827700ce025c02180390332014c29b854d0a52027c0008530812f08fc0fb82f9041a07d413981150036019c04b8277000e1484029c30f041a22040298192812f066408982d7007a128c04b80010b65006600c810700b707540cc4019800a016c00c80390d6619bc021819900721ad431a80610112073a00cc0b100b60b6c00282270332074406180e90196185c2de81d1003a094c1a7847308ea10bc21f8033025a062409e81050031016e003805b000902c600e8253000a02c409a8231007203b413584850866213433780050086066401c8231026e1ad41ad81a0826f18ec363812900c20e8a09ac01d04a604d4091822f0c3104d600286170163001c02dc23f041a04540fb81f50036106c13b805b026a05b40588520826b0c140b38179110207240c581aa81db082435940b18072150200ec01d0332001405880390d3902c643186048033074400280c3047e19a424c827b01020afc0768019126d02060e880c31286214402d81a702b9014e0978190803b001411f803d008600b42dc4005800a1abc01c80050516184a002c0050d6e0074002c00504820c2c029802101622304040869d026a04dc343866f127a049420684da826b04d4040c053004200141458253048208b40f480390102048c1a782e508e610bc30e893d11ca041617c810104dd029e03588c1014e059c120892d020a07cc49e40b1800a02c434e8241028e0d84491813704120d4435c4147800a02c434e848308da0d3c09bc30b0d6504d614585bc816300140f480b100720a2c120830b06c2248c09a862900ae0d4209ac03904a608b44908122816300e4241846d069e020614581d880ff01fc15382a5037d01ee0a382f280a706640218005033200f412485bc800b001435b801d80720a2c30d4005800a1ad401c828b0c310016145808103be06640108053000a00742de86b30d0e08241f1812b06a6116a00ec139110e083415e85bd066a117c0068136800b16e4342801d07c6117c09580a5000a002c22d81b70c62127435084ad12b6191a029c1df0332008408381df03320084040869d00f616f433781e506b608b402986b302060284058407b83ca001c443820d0b7a19bc2a08053022e01ec32540ab800e01b2040c28b03d200e40ef8199004202ac040813502120cdc45f82f903f20b9430e861703b610b41fa41f986b6094c116812304d617ec24283e3109a0daa09ac5e90c2e17e41a7884900c503860918616810300e4443820d057a052c04082690bd217e41a485cc8103221c2f4820d057a079400f80070bf2173429081270146045c09a80810ba102ae0f481df033200e400f822d03f207f413480ab0ba20a5c070861681570b6c01081d10156071a0fec1e5003e0d6c129822d0246015c14482cd052e188c03e85d283f30084003852100d907a614580390c09077e14581d58086089a0e3c61305ba18520dfc36104820dfc1da834a837b0fa441141b58b9a09d430941ad81860fcc4a1885d00b60d520a3c14707d60acc34d419585d209aa08cc3670232065409e4155840622c20a0c12702a903d605e898101ea05020d2c35b0456078c14b895b093a122c0f4836a833709cc151418d87ba099410b836a83070a0c27b415b845625dc192815a815302a41af418181860fda0b9c12b03bd0006093814f08ba1124000411b824e046a0b7c0f9126203da0b2c23f07e6030c0da4151807a1dc2059c0b3048a063413d827702ba059c46a8302828f06f40c183eb035904ee0a082c281230274049871880a700340488052826f002c316413586b60a5c4ad81f90511048e1a7820908e1043e1f18127037d040e0068129061a068207dc3a1113903961b0824c81c7127403140df87c6028c0938048810f012c0098297010e072c200813701be111a04ac3e304660c041ea809508d208644a34095846612541ea40538252256c13e4037847e0692010c021006e09241d5403780420924029803704920082037c2e51039015e19b8604809308bc0cd821104322464135402180420a2c1b6402384aa09442df4021812a1ef404a805700de218c13f802100461ec417289130f5619f412a833f04d612142468029060e02a438d402380ae008404a806f10c609fc20880e312260ebc43180210822244c3d583df068a03bc01180dd078a14141078331021e132c08184570882012412a826b090a118c3dc88b506c5038e04a868100ae095402b8095004210440378863068a09fc19f877d04d5025604a82d300ad025603788630042104448983af00ae00fc35780210822244c01f8863012a0b94285802909ba039409d84f2812b0f741ef868880df01bc2fa805700de0de203ac22f049e0814427884080df014c02bc7b71016008401b886300ae0a0c1bb891308221f1c1d783df0a0d015e4bb8036804303ec14580210d72008403a87be804303ec12480210d2603ec010886301c609fc037898501f60b7c4bb88630d5e192c31a8057012a) (q (ReplayFast.packedGroup 6 0x843a6400780a6001c016821f043a024c0398063010f021c0d181208127017c015c001041e00aa031c8eb00c5021e0cb817a80e7244c4bb810901f203dc188837c805700a4084810d00b2006c4a98072803b1144150803d07c6027c321400780a6021c015801d0002001c0cc80b3074a037c049803d0501024e1638093012f254c0904093858e20dc01e84671072025c049809f805e048204bc47b0c69024e41b8397090e04543228647049e02042148650800f014c043802b1226001c0908097064a25ac1f18115002e00041018285038a063c04981a5055d025e04b82050f0d025e4bb8097013e123c1cb88b50dcd027e09c8913066a045401488e501060aac3d0408780020784015819d00a6007404f80d9011a00a407080c501ba021c026803d0719021e3e6870f005e09d4043873081bb0b9c105803d024200bc4a9864b08a218d2062c02901ba031409040dd80020a0c0eb83d5097211a42308397094a121c3b381e3045e082c0c680f30eda0e2c3b5408d833a037447580e112d609a4105808d0e61038639c80df807a19ba06ec02901060374093809503ae09d401e863481bb06743cd820b079e1b9a06dc09d0da10366059876281ab067400082830162049c26b81d7016700f435740b18ce200f439d409f8056014c00e8913000e04840008977050607840ce800107fa083c27b896b012f09d4373400781ba001a015c05300560004024809e80c7042406c813e80bf00a40008913041e0162024c91312ee05ea015c053012e017c058800112261f041f180b300021e04093802b0406037c02486f7012612b4392402b80021f6c0f2858d002e063c08b87eb01ae018c015849d12b61c92059c11500020b9447287ec812f014c02f80970163000404fc74d007a1a4a02dc14b00021f043c0833b0dee049c02d4097922600040f0820f12ee052c04b809f12021f9a04fc09f000208bc1358485109a02c437d86f3021e1b8a058c0010f82037c3c0409f8002093c12a868e812f000413487c10f020cec37b814f09c5017e000801d0d2a00f4003405b829e1342029c32b00a6012c00e819f06f60004107805f020e0fc40f0805a80bf000403580bb00be025a02dc1b50305014e19587170096005c00e805300b604540a28521096d016e1bd8001041e027c02d405386f608bc000833105f60f64107809f00a6078424484ff072a0ca427d836f0732186a04fc001021222fc1e580f70452006a04bc017000902061178194803b21b400e832a80b71e6c31382b904950076010871700420bb4431801d0212016c0e8885d0186070c03880e9002e148405f405b8042007402d808102f60ab41cd84ad05da03d41368225115102062a2802080b7016c010801d0212005c17688630a4612dc1f3805710ba030c0e18071017e03a202dc021003a042402d83310002083c07f817e80b70cc40008021003a042400b82ed0536016c0e18223041e047442f817c80b7008400e833107ce015e0848001117e05bc1d082f71151015608488bf045203da00ec0dd0552001e003801d0331012e00085fe803b1c5c01040078332005c00e80070096244c3cb805500ae016c03cc021022a244c03c82bb04961f5c1ef88e5105901e610287f680b700043f14057824e1f2202ac0010fde20ac3ea88010731012e00080210c02187c30385eb00ea04544728356800f008414d82ed000e01ac15680bd10ba0e6c42f81dd0375001e025805b0002218c02a80570bfa001c033c37b0495015e02a800110c60d7402b85fe80b7218c30b405790c6092c30d40558002008408a82ed10c6049c2fc81d110ba030c09e8079115e0a1c43081808097218c2f4401d83320004117801d009625dc029c0530bd5012e01088630a420ab200ec001066207840cc822f0096007417e80531226015c02a814b1202138c0a787c880af1be438a88ab0e01014e30086211156181a00ec0010f061e943c4801d0dd1012e00083310332218c025860300a501561988001041d014e000833103c2083c48084fc809700042f285f10bce172400ec013120a22b41a74001800200840ef8198802300840cc400583a2108405d80d70759000638b800500020f1a002c0050002218c1e486b6800f1a8c01c860a8003000412482c500020394002800106d205a40088019033200f4003401987e622840e880c306ea06bc059801902ce05ac1c880db0842057200cc3f303a20dd406181af016608fc047816504f60202008c011033200f400080078492001a008c011000a0f84000830b003a0d8400c83270d6500660028001049216f400e830b01da057c09c823f066a19bc31a814f024a027c26784d309760a74160401180220074000830b000a092401c805707c2057c09c836902d2094c0f382cb066a0c842e685e90c3a0c9c1a78123029e11cc10984af02ea0e14096803107fe014c30a4011803a00e4000824906160044237834f0c2d0046000836902d20014165836105b600e41f0824902720cd42e685e90c3a053c00882e10c2a0f9c30a829b07c2173409c8335088608fc2e8816300960154139813a80030004002886d0589001e02185bc8003001400080c707c2016a000c005047e00b400e80050032000408f806700721ad41ad803901da001c345863b0256027c0b8849680cf186408f80570c2e001e1fa812d0212) (ReplayFast.packedGroup 6 0x460038001049217fa003c00705a60044003803d0d690046003801100721ad2008c0130022001c00a876900e6017a00ac0070c3100460088013800e00843a14011802208ac00380230ed21ad430c879d04aa0054009803f04d600ac242871108c602e40f6827310fd00fe00380010ff900ae115896680270aa4008822b000e0b6c0de806f04d2209c0ed80a90e660d0c00987108047001c3b4896f0c31004e0358972802300043f48007800e010c00380130046004432d4023804a008200ec0210081004e0008693002300e4003c00700420f0400880070d010046003803d007e024a003c013000e068c00b8370800f008c0038013002200ac024805303320b8c02580c912a600a4041801d0cd61a7c3188301077d00764a980c905c6081403a8671003a18b2025c0070022004c011802b0092014c0cc82e3022a015c025805100b21a144c2805480b30b8c08a820500aa0e243464055858e0152028c3890cf1012e1ad80510d0a19ac025869e80a3081402882710241015e436801280a71a744c2891310c6045402980550712056a02ac3890d7d014e02882dd00ea19ba028c67107321a22025c127063101260008692805706cc08a80010d2e19cc3508841040a0e5c243802b0332020436284290f960e64024402b80021a5c08a802b00930e2436140238026008c02482588047001c00980110046012c028825910c6244c02983d70f0e01540908295002a005c1f180a30b2e1ffc37f818f017221fc101819a80ab04541c4880280a7244c4318115027208140298335071225ac40f4053822a0e243cf405184b2244c3e581150046012c431820700a225ac08a83890f4d01461c488288097008c025825906b6078c00f8139045e218c489805100a609743e18787093a0502029c91310c60e0c3e28789024e01e2028c35b03c6007c10282cd0f2e0e6419a404b80460964015c9130f96081c1cc87988047008c08a800107121faa011c02304b2000443189130fb60d6c00f822f00021e043f1812104ae038a011c0010fc9004e1b685bd007a1774003804b0c2a004c0e385bd06f6078c00f8613052a0a2438b861a8027001c30a8011022a24dc29080130b7a0044003804b004600ac2fc80c303a217a41bd80510c0a20dc16d82e108c203a430e843d01960a44168405186f603142f4402b8022012c2f4812700ce186c302807505c2261c30e401382f602f40c388448023001c02980550026027c003805300aa0044009c0570026014402d802900b20e340168247005600f40314059805600b4123805b00c60b8c02c802f007a1af4067864c80b300b4123805902aa1f52031c0910159016e015802d048e005c0cb80590406016c0dc808480b708d402d40518026015c0ce805110da023404c80ad00c6254c01e868a80c7018c056c74912a61b7a04cc09105c602b414a8098815b00f435e40918ee21d2432f82dd01a200bc38c408d80ae004c4368091007a023435e4091811a1dc2042c6df00c700f431d405b82a21af2028c01300ae00ae3bb803d0d81004e02b802b00ae014402d801310da025c128820b010a0b7406286d1007a18b2009c20b045e004c4828397090e252c21c886d0ec5016e028825100020784105805700b621b405688eb06460314058809100c502b6128820b010a0b7403180c501b50216128820b0dd21b6c17180c480b7082c026823510da0352028c20b00ae08bc02d87cb019200bc4a980ad0052021445a82750106004c230846710660fec41c80b300a2082c1a682150189014617380510e31016e105805700b6021406380ad07c60ecc059c673007a1cf2056c6bb007a1dba042c639007a1b7202dc86d0109015e489805b015a015c4898863033a02cc3ea829505ba02fc4bb86f4817f0a340e540b392ee218c05940a3824e09d4051809481671c3c3cd8015033a08bc059881b035207c2059c275103502b648980ad00af0c9402b40ad92ee016c4898863027202cc05683348167082c128870d05ba031437340ad8416094411a87970732031438b83a680b72084489800100b6083c02c408585f6082c1e787a307321c5c414405b85f6082c48987cb10c625dc02d86eb12d61c4a02dc3cf1031015600b836d00a607fc02a8007004608bc05683d304d61214231808500b6014c000890500260f2c08940ad8b7e00f42ef405580b60424045805303fe001c011822f0c2e0bec02a81c7036a253a045c00109410156059805303fe016c0848007004608bc17d80551222022c135848508c607bc00985cc8117030c0e883a905b62174074852100e202fa02ac2fb000e008c117805504d6121423181ef03d6004c13983810b99015617085bd0a4217e430e81cd0b9a022c2e880ad00aa0772062c22f12ad016e0298007004608bc0ff805b038e036202dc0b3002e0db40298007004607fc02d822701b9016e0ff822f018a036416d82e10242187406181d100b5037611783d312ae1752062c1ff045e031406cc26b090a118c41b85e8818b07fc16d82e10a4217a430e839903b6186c09981310962050a059c0070c29016e46c83ed13062172029c05b0272014a031c3e30569016e000804b0d2609640318001041e244c4bb805b00b30164014405b8002078402d4053808e014a003c0070022027e02382f50021024e010874080c700043d740538002))) (q (q (ReplayFast.packedGroup 5 0x14402580250086009c02b805b086211b41ad800b08be0fbc00a82f9047e12640fb8203007e21e4020402780a60d6c11e82610706007c01b8015014200ec013803f095607940b081d3052a015403e804e8077014c0554027847a002c0208027007e00f41c3812d075100de0ed8017047e030c17881dd11b200dc0bb83ed01d2090c18f829f0812109a012c35b07061044189805703a2009401d8333002a030c02f82bf022203a40e083ba807704a401d405f8626015c11e823f00d2030c01e88510252013c14c806100a90096189805706b600941ed83dd002a08fc0348669016e00f417c808903610096189805700a6005c036831300ae074411e800b008200fc012823f002a0284013803b908a00f2012c35b03ea07ec10182f910f221241b5401b80760112001c021003604540208101021200f4001805700a600940288017083a12c200dc053004a0144037801b00e2017a037c1e704060174198820e800708dc17f812500050036006802782520bf4037802680ef0a2c0254075808e0a5c256805480e7007c14b80cd061100ee38b80138042004c01d801080d3041c0104001800201a2037c831073d0166084891100b203ac26a405f873a017a034c1270129019e1a08020800b02ec0e8800500f602d2032c23b080d00ce21e8833006603c403b4063841a0af202fc8971085016e11e817280b3054c44b8118800300041bb405780021f1a02ac0010e55014e000859a80a30004405404f8002201a025c0010fb901260008704808f0004381404580022032021c001101d01060008808807f00043f9403d80021e2a01cc0010f1d00ae00086e480470004352400f801e00560008804802700043db401180021d72007c86d000f1834000c02b0086008c015800106620664010805d002220fa000c0110002001c18a86b6800300040228001008e000409c8021009d0006003824903aa024c0088023001e196c00880650002042404588e50d5e18d448686b88003001c12480110002019419c822b04a619bc2a086af116e0e5c243826500261ae2007c0110cb6001c124801100ca08ac01c810911ca16f435c800f002a22841f986b102ae01a200ac0390212022c000820f002a001a01cc007049200440008065067208ac015866f0a8222dc23583970876121c48782db035a1a1c158827901a618d2015c007049200442de40238022012200ac86b062d004601e8011000e0924000819906da0424474808b041e21ac49b8316802300f401c80108027001c010836902d2229a008c1990022001c1248521000e008408a836902d221f2008c00704920c54008822b0bd2181430b88ab0c35) (ReplayFast.packedGroup 4 0x6c13082490516014411c835b001a01cc02a400d83c6012a004c009008d0006017805700220274004828b001a004c15480870096000401e400b8146002c01c400d84920142005c2950466078c1ad800a8013004c04b8009013a0042004c009002100160f188db0009002601480af0492014402a80cd0036098411c835b07c6002424e8197002e0a2c0dc835b007a0014025400b84360baa002c12706e5000e00d801d0006011c005804b013600fc0318041064e01ac02982610706005c00f8059007a00640028051047a0d6c00682fd01060e7c0c380e7093a11b423e843710f208041c28203059e24a406b804e800b00741c18003008e002c025809b0032014c00b8059007a00fc0318041064e09840478005002a04840538065014a01541968431052e11b401988790062080c266812f12510066029801700b200f400c812500a2015c0478004803304a4095803d065e015a005c01d0006011c005803f0082000c02381e7006a030400880670079002e198805d04060af404d40038136002c18a80450016000c02580250032052401e40198042009401f830b0082014c00b804d01de006400a836100fe107402a8929040621e4237836505a90096185804100420c5401f8327009a015c460803d02be053c092832d09a5002e001801b0042)) (q (ReplayFast.packedGroup 2 0x3a000c003000e09240288001000a244c02b400580ee002400d835b04720004130801f07c6002c01e80a300ea0012005c0770012006c1ad800104c2007c005897707c608e4024802b052a0012004c01300020a2c4898977064a00b4110836911520e4c1d080fd0636042c07b844b0289000600880010012) (ReplayFast.packedGroup 0 0x1180010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14455 : (runProg 6 (evenMask 217) (s14455,get4 s14455 0) p14455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h66 h67 h68 h85 h86 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7783 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1791 u3 3),Z3245,Z6995⟩,⟨(R (R Z670 u69 69) u73 73),(R Z2164 u108 108),Z3670,(R (R (R Z7111 u44 44) u71 71) u108 108)⟩,⟨Z989,Z2560,(R (R Z5779 u56 56) u120 120),(R Z7259 u99 99)⟩,⟨Z1447,(R (R Z2805 u86 86) u120 120),Z6390,(R (R Z7524 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7823 u44 44) u108 108),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u101 Z1892 101),Z3303,Z7025⟩,⟨Z689,(R u101 Z2311 101),Z3813,(R (R Z7140 u71 71) u99 99)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z2592,(R (R Z6076 u44 44) u108 108),Z7341⟩,⟨Z1526,(R u121 Z2939 121),(R Z6616 u104 104),(R (R Z7551 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z367 8),(R u101 Z1937 101),Z3397,(R Z7053 u71 71)⟩,⟨Z712,Z2374,Z5240,(R Z7163 u71 71)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z2662,(R (R (R Z6144 u44 44) u71 71) u108 108),(R (R Z7427 u44 44) u108 108)⟩,⟨(R u91 Z1598 91),(R u121 (R u91 Z3040 91) 121),(R Z6897 u71 71),(R (R Z7690 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u37 Z1974 37),Z3632,(R Z7079 u71 71)⟩,⟨Z810,Z2443,Z5599,Z7199⟩,⟨(R u27 Z1364 27),(R u101 (R u85 Z2736 85) 101),Z6294,(R Z7465 u104 104)⟩,⟨Z1658,Z3174,Z6942,(R Z7746 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1824,Z3259,(R Z7005 u99 99)⟩,⟨Z676,Z2168,Z3696,(R Z7122 u71 71)⟩,⟨(R u68 Z1027 68),Z2578,(R (R Z5847 u56 56) u120 120),(R Z7270 u104 104)⟩,⟨(R u85 Z1481 85),(R Z2830 u56 56),Z6522,(R Z7533 u99 99)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z7835,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3314 u120 120),Z7033⟩,⟨Z699,Z2329,Z3818,(R (R Z7148 u71 71) u104 104)⟩,⟨Z1114,(R Z2642 u83 83),(R Z6104 u71 71),(R (R (R Z7363 u44 44) u99 99) u108 108)⟩,⟨(R Z1547 u86 86),(R u121 Z2944 121),(R Z6624 u104 104),Z7561⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R u101 Z1941 101),Z3420,(R (R Z7060 u71 71) u104 104)⟩,⟨Z717,Z2379,(R (R Z5412 u56 56) u120 120),(R Z7168 u71 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z2670 u56 56),(R Z6156 u71 71),Z7440⟩,⟨Z1640,Z3100,Z6903,(R (R Z7712 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R u8 Z2029 8),Z3639,(R Z7085 u71 71)⟩,⟨(R Z827 u72 72),Z2455,Z5633,Z7209⟩,⟨(R u91 Z1383 91),Z2753,(R Z6314 u99 99),(R (R Z7471 u44 44) u108 108)⟩,⟨Z1726,Z3198,(R (R Z6952 u44 44) u108 108),(R (R Z7751 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7810 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u37 Z1873 37),Z3264,(R Z7013 u104 104)⟩,⟨Z680,(R (R (R Z2220 u75 75) u99 99) u108 108),Z3746,(R (R Z7129 u71 71) u104 104)⟩,⟨(R u68 Z1032 68),Z2582,(R (R Z5857 u56 56) u120 120),(R (R Z7275 u44 44) u108 108)⟩,⟨(R u85 Z1488 85),(R u121 Z2930 121),Z6558,(R Z7542 u104 104)⟩⟩,⟨⟨(R u8 Z308 8),(R u37 Z1909 37),Z3372,(R (R Z7044 u71 71) u99 99)⟩,⟨Z703,Z2350,Z3854,(R (R (R Z7153 u44 44) u71 71) u108 108)⟩,⟨(R u85 Z1178 85),Z2647,(R Z6116 u71 71),(R (R Z7379 u44 44) u108 108)⟩,⟨(R u27 Z1565 27),(R u121 Z2975 121),(R Z6886 u71 71),Z7646⟩⟩,⟨⟨Z481,(R u37 Z1960 37),Z3446,(R Z7067 u71 71)⟩,⟨Z739,Z2417,(R Z5437 u86 86),Z7188⟩,⟨Z1345,(R Z2695 u120 120),Z6174,Z7450⟩,⟨Z1646,(R u57 Z3112 57),(R (R Z6925 u44 44) u108 108),(R (R Z7716 u44 44) u108 108)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z2112 u73 73) u97 97),Z3645,(R Z7089 u71 71)⟩,⟨Z905,Z2477,(R (R Z5747 u56 56) u120 120),Z7236⟩,⟨(R u91 Z1421 91),(R Z2777 u56 56),Z6338,Z7475⟩,⟨Z1737,Z3203,Z6957,Z7756⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z7818 u44 44) u108 108),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u37 Z1885 37),Z3276,(R (R Z7019 u44 44) u108 108)⟩,⟨Z684,(R u37 Z2291 37),Z3763,(R Z7133 u71 71)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z2586,Z6042,(R (R Z7300 u44 44) u108 108)⟩,⟨Z1504,(R u121 Z2934 121),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R Z7547 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z357 8),(R u37 Z1913 37),Z3378,(R Z7048 u71 71)⟩,⟨Z708,Z2355,Z4597,(R (R (R Z7157 u44 44) u71 71) u108 108)⟩,⟨Z1201,Z2655,(R Z6130 u71 71),(R (R Z7404 u44 44) u108 108)⟩,⟨(R u91 Z1590 91),(R u121 Z2981 121),(R (R Z6892 u71 71) u99 99),(R (R Z7667 u44 44) u108 108)⟩⟩,⟨⟨Z497,(R u37 Z1970 37),Z3593,(R (R Z7074 u71 71) u104 104)⟩,⟨(R (R Z771 u71 71) u75 75),Z2434,(R (R (R Z5495 u56 56) u86 86) u120 120),(R (R Z7195 u44 44) u108 108)⟩,⟨Z1355,Z2700,Z6222,(R Z7458 u99 99)⟩,⟨Z1651,(R u121 Z3149 121),Z6935,(R (R Z7733 u99 99) u104 104)⟩⟩,⟨⟨Z643,Z2150,Z3663,(R Z7093 u71 71)⟩,⟨(R (R (R Z932 u66 66) u81 81) u86 86),Z2541,(R (R Z5757 u56 56) u120 120),Z7251⟩,⟨(R u91 Z1426 91),(R (R Z2801 u86 86) u120 120),(R Z6370 u104 104),Z7480⟩,⟨(R (R Z1762 u66 66) u97 97),Z3209,(R (R Z6985 u44 44) u108 108),(R (R (R Z7777 u44 44) u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7785 u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1818,Z3246,Z6997⟩,⟨Z671,(R Z2165 u108 108),Z3689,(R Z7118 u71 71)⟩,⟨(R Z1012 u4 4),Z2568,(R (R Z5783 u56 56) u120 120),(R (R (R Z7265 u44 44) u104 104) u108 108)⟩,⟨(R Z1469 u21 21),Z2806,Z6482,Z7525⟩⟩,⟨⟨⟨Z247,(R (R Z7824 u44 44) u108 108),Z247,Z247⟩,(R u101 Z1895 101),(R Z3311 u120 120),Z7027⟩,⟨Z690,(R u101 Z2317 101),Z3814,(R (R Z7143 u71 71) u99 99)⟩,⟨Z1110,Z2593,Z6088,(R Z7354 u104 104)⟩,⟨Z1532,(R u121 Z2941 121),(R Z6618 u104 104),Z7552⟩⟩,⟨⟨(R u8 Z368 8),(R u101 Z1938 101),Z3413,(R Z7054 u71 71)⟩,⟨Z713,Z2376,(R (R Z5378 u56 56) u120 120),(R Z7165 u71 71)⟩,⟨(R (R Z1252 u72 72) u120 120),Z2663,(R Z6146 u71 71),Z7431⟩,⟨Z1606,(R u121 (R u91 Z3041 91) 121),(R Z6898 u71 71),(R (R (R Z7698 u44 44) u99 99) u108 108)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u101 Z1998 101),Z3633,(R Z7080 u71 71)⟩,⟨Z815,Z2444,Z5611,Z7205⟩,⟨(R u91 Z1378 91),(R u101 (R u85 Z2742 85) 101),Z6302,(R (R Z7468 u44 44) u108 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3178,Z6944,(R (R Z7748 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1830,Z3260,(R Z7007 u99 99)⟩,⟨Z677,(R Z2169 u108 108),Z3742,(R Z7124 u71 71)⟩,⟨Z1028,Z2579,(R (R Z5848 u56 56) u120 120),(R Z7271 u104 104)⟩,⟨(R u85 Z1482 85),Z2845,(R Z6538 u104 104),(R (R (R Z7539 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z7838,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,(R u37 Z1906 37),(R Z3315 u120 120),(R Z7038 u71 71)⟩,⟨Z700,Z2332,Z3820,(R (R Z7149 u71 71) u104 104)⟩,⟨Z1115,(R (R Z2644 u83 83) u99 99),(R Z6110 u71 71),(R (R (R Z7370 u44 44) u104 104) u108 108)⟩,⟨(R Z1548 u86 86),(R u121 Z2945 121),Z6662,(R (R Z7636 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1957 u104 104),Z3434,(R (R (R Z7061 u44 44) u71 71) u108 108)⟩,⟨Z724,Z2380,(R (R Z5413 u56 56) u120 120),(R Z7169 u71 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2673 u56 56),(R Z6158 u71 71),(R Z7444 u99 99)⟩,⟨Z1641,(R Z3101 u108 108),(R Z6909 u104 104),(R (R Z7713 u44 44) u108 108)⟩⟩,⟨⟨(R u68 Z602 68),(R Z2032 u56 56),Z3641,(R (R Z7086 u71 71) u99 99)⟩,⟨(R Z828 u72 72),Z2464,(R (R Z5648 u56 56) u120 120),Z7210⟩,⟨(R u91 Z1389 91),(R Z2774 u56 56),(R Z6318 u104 104),(R (R Z7472 u44 44) u108 108)⟩,⟨Z1733,Z3199,Z6953,(R (R Z7752 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7813 u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u37 Z1876 37),Z3270,(R (R Z7016 u44 44) u108 108)⟩,⟨Z681,Z2276,Z3747,(R (R (R Z7130 u44 44) u71 71) u108 108)⟩,⟨Z1033,Z2583,(R (R Z5863 u56 56) u120 120),Z7278⟩,⟨(R u85 Z1493 85),(R u121 Z2931 121),(R (R Z6570 u99 99) u104 104),(R Z7544 u104 104)⟩⟩,⟨⟨(R Z326 u3 3),(R u37 Z1910 37),Z3373,(R (R Z7045 u71 71) u104 104)⟩,⟨Z704,Z2351,Z3861,(R (R (R Z7154 u44 44) u71 71) u108 108)⟩,⟨Z1183,Z2649,(R Z6122 u71 71),(R (R Z7380 u44 44) u108 108)⟩,⟨(R u91 Z1580 91),(R u121 Z2976 121),(R Z6887 u71 71),(R (R (R Z7653 u44 44) u99 99) u108 108)⟩⟩,⟨⟨Z482,(R u37 Z1961 37),Z3449,(R Z7068 u71 71)⟩,⟨Z753,Z2429,(R Z5438 u86 86),Z7192⟩,⟨Z1347,Z2697,Z6194,Z7451⟩,⟨Z1647,(R u121 Z3132 121),Z6928,(R (R Z7717 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z2117,Z3649,(R Z7090 u71 71)⟩,⟨Z908,(R (R Z2482 u104 104) u108 108),(R (R Z5748 u56 56) u120 120),Z7238⟩,⟨(R u91 Z1422 91),Z2778,Z6342,Z7476⟩,⟨Z1752,Z3204,(R Z6974 u104 104),(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R Z7819 u44 44) u108 108),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,(R u37 Z1888 37),Z3277,(R (R Z7020 u44 44) u108 108)⟩,⟨Z685,(R u101 Z2304 101),Z3799,(R Z7134 u71 71)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z2588,Z6062,Z7333⟩,⟨Z1507,(R u121 Z2935 121),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R Z7548 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z361 8),(R u37 Z1914 37),Z3380,(R Z7049 u71 71)⟩,⟨Z709,Z2356,(R Z5089 u86 86),(R Z7158 u71 71)⟩,⟨(R u8 Z1215 8),Z2656,(R (R Z6138 u71 71) u104 104),Z7405⟩,⟨(R u91 Z1591 91),(R u121 Z2982 121),(R (R Z6893 u71 71) u104 104),(R (R Z7668 u44 44) u108 108)⟩⟩,⟨⟨Z501,(R u37 Z1971 37),Z3603,(R (R (R Z7075 u44 44) u71 71) u108 108)⟩,⟨(R (R Z776 u71 71) u75 75),Z2435,(R (R (R Z5499 u56 56) u86 86) u120 120),Z7196⟩,⟨Z1356,(R u37 Z2703 37),Z6224,(R Z7459 u99 99)⟩,⟨Z1652,Z3158,(R Z6938 u104 104),(R (R (R Z7734 u44 44) u99 99) u108 108)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2160,Z3665,(R Z7094 u71 71)⟩,⟨(R (R Z933 u66 66) u81 81),Z2553,Z5774,Z7253⟩,⟨(R u91 Z1427 91),(R (R Z2802 u86 86) u120 120),(R Z6372 u104 104),Z7481⟩,⟨(R (R Z1763 u66 66) u97 97),Z3210,Z6988,(R (R (R Z7778 u44 44) u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1819,Z3247,(R (R (R Z7002 u44 44) u99 99) u108 108)⟩,⟨Z674,(R Z2166 u108 108),Z3690,(R (R Z7119 u71 71) u99 99)⟩,⟨(R Z1015 u4 4),Z2570,(R (R Z5784 u56 56) u120 120),(R Z7267 u104 104)⟩,⟨(R u85 Z1475 85),(R Z2827 u56 56),Z6494,(R (R Z7531 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z7825 u44 44) u108 108),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u101 Z1896 101),(R Z3312 u120 120),Z7031⟩,⟨Z691,(R u101 Z2320 101),Z3816,(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108)⟩,⟨Z1112,Z2594,Z6090,(R (R Z7355 u44 44) u108 108)⟩,⟨Z1533,(R u121 Z2942 121),(R Z6620 u104 104),Z7555⟩⟩,⟨⟨(R u8 Z369 8),(R u101 Z1939 101),Z3415,(R Z7057 u71 71)⟩,⟨Z714,Z2377,(R (R Z5404 u56 56) u120 120),(R Z7166 u71 71)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z2667,(R Z6148 u71 71),(R Z7435 u99 99)⟩,⟨Z1634,Z3052,(R Z6899 u71 71),(R Z7699 u99 99)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z2009 u71 71) u99 99) u104 104),Z3635,(R Z7081 u71 71)⟩,⟨Z819,Z2449,(R (R Z5613 u56 56) u120 120),(R Z7207 u104 104)⟩,⟨(R u91 Z1379 91),(R u101 (R u85 Z2745 85) 101),Z6306,(R (R Z7469 u44 44) u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3192,Z6949,(R (R Z7749 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u68 Z1860 68),Z3262,(R (R (R Z7009 u44 44) u104 104) u108 108)⟩,⟨Z678,Z2170,Z3743,(R Z7126 u71 71)⟩,⟨(R u68 Z1029 68),Z2580,(R (R Z5849 u56 56) u120 120),(R (R Z7272 u44 44) u108 108)⟩,⟨Z1483,(R Z2853 u120 120),(R (R Z6544 u44 44) u108 108),(R Z7540 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z7842,(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,(R u37 Z1907 37),(R Z3316 u120 120),(R Z7039 u71 71)⟩,⟨Z701,Z2341,Z3823,(R (R Z7151 u71 71) u104 104)⟩,⟨Z1148,(R (R Z2645 u83 83) u99 99),(R Z6112 u71 71),(R Z7374 u104 104)⟩,⟨(R Z1550 u86 86),(R u121 Z2973 121),Z6706,(R Z7643 u99 99)⟩⟩,⟨⟨Z459,Z1958,Z3441,(R Z7064 u71 71)⟩,⟨Z726,Z2381,(R Z5426 u86 86),(R Z7172 u71 71)⟩,⟨Z1307,Z2676,(R Z6160 u71 71),(R (R Z7446 u44 44) u108 108)⟩,⟨Z1642,(R Z3102 u108 108),(R (R Z6910 u44 44) u108 108),(R (R Z7714 u44 44) u108 108)⟩⟩,⟨⟨Z603,(R u121 Z2093 121),Z3642,(R (R Z7087 u71 71) u104 104)⟩,⟨(R Z829 u72 72),Z2465,(R (R Z5734 u56 56) u120 120),(R Z7229 u99 99)⟩,⟨(R u91 (R (R Z1393 u75 75) u83 83) 91),(R Z2775 u56 56),(R Z6320 u104 104),(R (R Z7473 u44 44) u108 108)⟩,⟨Z1734,Z3200,Z6955,(R (R Z7753 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7814 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u37 Z1879 37),Z3271,(R (R Z7017 u44 44) u108 108)⟩,⟨Z682,(R u37 Z2278 37),Z3749,(R Z7131 u71 71)⟩,⟨(R u68 Z1034 68),Z2584,(R (R Z5870 u56 56) u120 120),Z7281⟩,⟨Z1496,(R u121 Z2932 121),(R (R Z6572 u99 99) u104 104),(R Z7545 u104 104)⟩⟩,⟨⟨(R u8 Z355 8),(R u37 Z1911 37),Z3375,(R (R (R Z7046 u44 44) u71 71) u108 108)⟩,⟨Z705,Z2353,Z3866,(R (R (R Z7155 u44 44) u71 71) u108 108)⟩,⟨(R u85 Z1189 85),Z2650,(R Z6126 u71 71),(R Z7402 u99 99)⟩,⟨(R u91 Z1584 91),(R u121 Z2978 121),(R Z6889 u71 71),(R Z7654 u99 99)⟩⟩,⟨⟨Z484,(R u37 Z1962 37),Z3491,(R Z7070 u71 71)⟩,⟨Z754,Z2430,(R Z5458 u86 86),(R Z7193 u99 99)⟩,⟨Z1350,(R Z2698 u120 120),(R Z6202 u104 104),(R (R Z7453 u99 99) u104 104)⟩,⟨Z1648,(R u121 Z3138 121),Z6932,Z7719⟩⟩,⟨⟨Z640,Z2135,Z3651,(R Z7091 u71 71)⟩,⟨Z909,(R u121 Z2516 121),(R (R Z5749 u56 56) u120 120),Z7244⟩,⟨(R u91 Z1423 91),(R Z2779 u56 56),Z6346,Z7477⟩,⟨(R (R Z1760 u66 66) u97 97),Z3206,(R (R Z6975 u44 44) u108 108),(R (R Z7773 u99 99) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7820 u44 44) u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u101 Z1889 101),Z3280,(R (R Z7021 u44 44) u108 108)⟩,⟨Z687,(R u101 Z2307 101),Z3810,(R (R (R (R Z7138 u44 44) u71 71) u99 99) u108 108)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2589,(R Z6070 u104 104),(R Z7334 u99 99)⟩,⟨Z1522,(R u121 Z2936 121),(R Z6606 u104 104),(R (R Z7549 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z362 8),(R u37 Z1915 37),Z3382,(R Z7051 u71 71)⟩,⟨Z710,Z2366,Z5163,(R Z7159 u71 71)⟩,⟨(R (R Z1248 u72 72) u86 86),Z2657,(R (R Z6140 u71 71) u104 104),Z7406⟩,⟨(R u91 Z1592 91),(R u121 (R u91 Z3029 91) 121),(R (R (R Z6894 u44 44) u71 71) u108 108),(R (R Z7670 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u37 Z1972 37),Z3604,(R Z7076 u71 71)⟩,⟨Z777,Z2437,(R (R (R Z5504 u56 56) u86 86) u120 120),Z7197⟩,⟨Z1357,(R u101 Z2732 101),Z6234,(R (R (R Z7461 u44 44) u104 104) u108 108)⟩,⟨Z1655,Z3172,(R (R Z6939 u44 44) u108 108),(R (R (R Z7741 u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2161,Z3666,(R Z7108 u71 71)⟩,⟨(R (R (R Z934 u66 66) u81 81) u86 86),Z2554,(R (R Z5775 u56 56) u120 120),(R (R Z7257 u99 99) u104 104)⟩,⟨(R u91 Z1429 91),(R (R Z2803 u86 86) u120 120),(R (R Z6374 u44 44) u108 108),(R (R Z7505 u44 44) u108 108)⟩,⟨(R Z1787 u3 3),Z3211,(R Z6992 u99 99),(R (R (R Z7779 u44 44) u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1821,Z3258,(R Z7003 u99 99)⟩,⟨Z675,(R Z2167 u108 108),Z3691,(R (R (R Z7121 u44 44) u71 71) u108 108)⟩,⟨Z1026,Z2573,(R (R Z5812 u56 56) u120 120),(R Z7268 u104 104)⟩,⟨Z1476,(R Z2829 u56 56),(R (R Z6508 u44 44) u108 108),(R (R (R Z7532 u44 44) u99 99) u108 108)⟩⟩,⟨⟨⟨Z272,(R (R Z7831 u44 44) u108 108),Z272,Z272⟩,(R u101 Z1901 101),Z3313,Z7032⟩,⟨Z698,(R u101 Z2322 101),Z3817,(R (R Z7146 u71 71) u104 104)⟩,⟨Z1113,Z2600,(R Z6102 u71 71),(R (R Z7362 u99 99) u104 104)⟩,⟨Z1539,(R u121 Z2943 121),(R Z6622 u104 104),Z7559⟩⟩,⟨⟨(R u8 Z373 8),(R u101 Z1940 101),Z3417,(R (R Z7059 u71 71) u99 99)⟩,⟨Z715,Z2378,(R (R Z5408 u56 56) u120 120),(R Z7167 u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2668 u56 56),(R Z6154 u71 71),(R (R Z7437 u44 44) u108 108)⟩,⟨Z1635,(R Z3099 u108 108),Z6902,(R (R (R Z7705 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z565,(R u8 Z2026 8),Z3637,(R Z7084 u71 71)⟩,⟨(R Z824 u72 72),Z2450,Z5623,(R (R Z7208 u44 44) u108 108)⟩,⟨(R u91 Z1382 91),(R u101 (R u85 Z2746 85) 101),Z6310,(R (R Z7470 u44 44) u108 108)⟩,⟨Z1712,Z3194,(R Z6950 u99 99),(R (R Z7750 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1865 u99 99) u104 104) u108 108),Z3263,(R Z7012 u104 104)⟩,⟨Z679,(R (R Z2217 u99 99) u108 108),Z3745,(R (R Z7128 u71 71) u99 99)⟩,⟨(R u68 Z1031 68),Z2581,(R (R Z5853 u56 56) u120 120),(R (R Z7274 u44 44) u108 108)⟩,⟨(R u85 Z1487 85),(R Z2856 u120 120),Z6546,(R Z7541 u104 104)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R u37 Z1908 37),Z3326,(R Z7042 u71 71)⟩,⟨Z702,Z2345,Z3824,(R (R (R Z7152 u44 44) u71 71) u108 108)⟩,⟨(R u85 Z1176 85),(R (R Z2646 u83 83) u99 99),(R Z6114 u71 71),(R Z7375 u104 104)⟩,⟨(R Z1552 u86 86),(R u121 Z2974 121),(R Z6884 u71 71),(R (R Z7645 u44 44) u108 108)⟩⟩,⟨⟨Z480,(R u37 Z1959 37),Z3443,(R Z7066 u71 71)⟩,⟨Z728,Z2394,(R Z5433 u86 86),(R Z7180 u104 104)⟩,⟨Z1324,Z2688,(R Z6164 u71 71),Z7447⟩,⟨Z1643,(R Z3103 u108 108),(R Z6924 u104 104),(R (R Z7715 u44 44) u108 108)⟩⟩,⟨⟨(R u68 Z605 68),(R u121 Z2096 121),Z3644,(R (R (R Z7088 u44 44) u71 71) u108 108)⟩,⟨Z883,Z2471,(R (R Z5739 u56 56) u120 120),(R (R Z7231 u44 44) u108 108)⟩,⟨(R u27 Z1397 27),(R Z2776 u56 56),Z6326,Z7474⟩,⟨Z1735,Z3201,Z6956,Z7755⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),(R Z7817 u104 104),(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,(R u37 Z1880 37),Z3274,(R (R Z7018 u44 44) u108 108)⟩,⟨Z683,(R u37 Z2285 37),Z3756,(R Z7132 u71 71)⟩,⟨(R u68 Z1035 68),Z2585,(R Z6030 u71 71),(R Z7299 u104 104)⟩,⟨Z1500,(R u121 Z2933 121),(R (R (R Z6576 u44 44) u99 99) u108 108),(R (R Z7546 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z356 8),(R u37 Z1912 37),Z3376,(R Z7047 u71 71)⟩,⟨Z707,Z2354,Z3868,(R (R (R Z7156 u44 44) u71 71) u108 108)⟩,⟨(R (R Z1199 u71 71) u83 83),Z2651,(R Z6128 u71 71),(R Z7403 u104 104)⟩,⟨(R u91 Z1586 91),(R u121 Z2979 121),(R Z6890 u71 71),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z485,(R u37 Z1969 37),Z3514,(R Z7071 u71 71)⟩,⟨Z760,Z2432,(R Z5475 u86 86),(R Z7194 u104 104)⟩,⟨Z1354,(R Z2699 u120 120),(R Z6204 u104 104),(R Z7455 u99 99)⟩,⟨Z1649,(R u121 Z3144 121),Z6934,Z7721⟩⟩,⟨⟨Z642,Z2148,Z3661,(R Z7092 u71 71)⟩,⟨(R (R (R Z930 u66 66) u81 81) u86 86),(R u121 Z2519 121),Z5755,(R (R Z7250 u44 44) u108 108)⟩,⟨(R u91 Z1424 91),(R Z2800 u120 120),Z6362,Z7479⟩,⟨(R (R Z1761 u66 66) u97 97),Z3208,Z6982,(R (R (R Z7776 u44 44) u99 99) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7821 u44 44) u108 108),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u101 Z1891 101),Z3283,Z7023⟩,⟨Z688,(R u101 Z2310 101),Z3811,(R (R Z7139 u71 71) u99 99)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z2590,(R (R Z6074 u44 44) u108 108),(R (R Z7336 u44 44) u108 108)⟩,⟨Z1524,(R u121 Z2937 121),(R Z6614 u104 104),(R (R Z7550 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z363 8),(R u101 Z1936 101),Z3390,(R Z7052 u71 71)⟩,⟨Z711,Z2367,(R (R Z5179 u56 56) u120 120),(R Z7161 u71 71)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z2661,(R (R (R Z6142 u44 44) u71 71) u108 108),(R Z7426 u104 104)⟩,⟨(R u91 Z1596 91),(R u121 (R u91 Z3038 91) 121),(R Z6896 u71 71),(R (R Z7672 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u37 Z1973 37),Z3613,(R Z7078 u71 71)⟩,⟨Z784,Z2439,Z5589,Z7198⟩,⟨Z1358,(R u101 Z2734 101),(R Z6262 u104 104),(R Z7464 u104 104)⟩,⟨Z1656,Z3173,Z6941,(R Z7745 u104 104)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2162,Z3668,(R (R Z7110 u71 71) u104 104)⟩,⟨(R (R Z935 u66 66) u86 86),Z2557,Z5777,(R (R (R Z7258 u44 44) u99 99) u108 108)⟩,⟨(R u91 Z1430 91),(R Z2804 u86 86),(R (R Z6376 u44 44) u108 108),(R (R Z7515 u44 44) u108 108)⟩,⟨(R Z1788 u3 3),Z3219,(R (R Z6994 u44 44) u108 108),(R (R (R Z7780 u44 44) u99 99) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14455 ok14455)
