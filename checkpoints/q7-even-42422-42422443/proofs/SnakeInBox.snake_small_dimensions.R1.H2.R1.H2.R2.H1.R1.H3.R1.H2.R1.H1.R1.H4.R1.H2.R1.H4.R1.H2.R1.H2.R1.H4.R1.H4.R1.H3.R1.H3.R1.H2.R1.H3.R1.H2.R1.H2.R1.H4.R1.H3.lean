import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s32746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 8855220876281263800364) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 138001326563388) (lf 1614019) (lf 1614019)) (node (lf 614443) (lf 1153025968546758682) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 3506539) (lf 1646761) (lf 1646761)) (node (lf 26941189349415) (lf 8855256906177794457646) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 855787289937690684) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 1153012775078117412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 1080959577006932014) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1135026961187029044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577519767) (lf 1153030365653811212) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315055288) (lf 1153029269094957112) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14832607373) (lf 981896878013235276) (lf 14832607373) (lf 14832607373)) (node (lf 68723570860077) (lf 9150620990736868098106) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241787937) (lf 1153011674492731412) (lf 6241787937) (lf 6241787937)) (node (lf 3293449) (lf 1153043564356943952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 8043600165833586163756) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 140754333892628) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 972868784883023904) (lf 7584194605) (lf 7584194605))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 981880382318821422) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784587) (lf 1130517868967493702) (lf 52232238784587) (lf 52232238784587)) (node (lf 958547) (lf 8560081975002093977638) (lf 958547) (lf 958547))) (node (node (lf 1253527) (lf 9060335668) (lf 1253527) (lf 1253527)) (node (lf 105015777091735) (lf 9297996782744185028662) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 846754799298019342) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 1153030368875036732) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 104463940632718) (lf 126452897726542) (lf 104463940632718) (lf 104463940632718)) (node (lf 69823216705591) (lf 8855419052257054507084) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8191291198819703324692) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 9298077842039919706156) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 138001460477984) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 855787287454646304) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914795126800) (lf 9298276001523035996206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 1130531064717836382) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 837769595309211702) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 9150566945342316298294) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331803290) (lf 7674674275065304383502) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358887615) (lf 8191246185913173721150) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 801734203301724323) (lf 1135026961187028997) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 1135026961187029070) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755017) (lf 8117315072439892623382) (lf 66527500755017) (lf 66527500755017)) (lf 3391779))) (node (node (node (lf 598041) (lf 3473761) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 9298239971626505338924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 140754334023716) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 140750642249760) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 112155421147188) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 972854491231813644) (lf 14832836757) (lf 14832836757)) (node (lf 2023607) (lf 1153029268558086192) (lf 2023607) (lf 2023607))) (node (node (lf 14698111123) (lf 102259816349701) (lf 14698111123) (lf 14698111123)) (node (lf 33539064422427) (lf 8855355991966666555450) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087631) (lf 1153042460416114702) (lf 6376087631) (lf 6376087631)) (node (lf 1157564759124410608) (lf 1153049061109858372) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88858040197222780681601030) (lf 1144046255808168048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 104466222612656) (lf 9150666044325327929434) (lf 104466222612656) (lf 104466222612656)) (node (lf 16175145161) (lf 8191291199919214952470) (lf 16175145161) (lf 16175145161)) (lf 3522861)))) (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 819749693805723692) (lf 7046766631) (lf 7046766631)) (node (lf 1679557) (lf 1130525561656688652) (lf 1679557) (lf 1679557)) (node (lf 1941707) (lf 1153042461221421082) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 837765193437495342) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 972880880249536572) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 1153024869706203172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 1144009971790233646) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1135033558256894004) (lf 34638441930791) (lf 34638441930791)) (node (lf 135254427353238) (lf 1153040261258608652) (lf 135254427353238) (lf 135254427353238)) (node (lf 1040507) (lf 1153040264211398712) (lf 1040507) (lf 1040507))) (node (node (lf 120958896783500) (lf 1135019264605519877) (lf 120958896783500) (lf 120958896783500)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 1585318752055590944) (lf 7674674278363839266836) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3244301) (lf 1153043564893814872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 9371765739143089799212) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 1130525562327777302) (lf 5436416069) (lf 5436416069)) (node (lf 1974509) (lf 936845484885409824) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 1135002771931119662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 990906273875329104) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 8560118003799113007142) (lf 974899) (lf 974899))) (node (node (lf 1499287) (lf 136348368306228) (lf 1499287) (lf 1499287)) (node (lf 105015642841239) (lf 8486421108292781178934) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 990869989521358862) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 8560226102284798001212) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122058542596238) (lf 136348368306254) (lf 122058542596238) (lf 122058542596238)) (node (lf 12819325103) (lf 8855473095452583051340) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 1153049057888632852) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1116987273641574444) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 138002668584992) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 990895278289027104) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 136348502523909) (lf 11745239183) (lf 11745239183)) (node (lf 11879702701) (lf 918834384642424884) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 7674485122781442850828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 1153043561538371622) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 100064618463286) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 9150620988537844842550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605901) (lf 1153024868229808142) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099733975230) (lf 8191291221909447508030) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 1144034160575987719) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833775) (lf 1135033558256894030) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282160193960348811304) (lf 7674674279463350894614) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227941))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1130525563401519142) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 140750776483872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 14765719700) (lf 1153011673955860492) (lf 14765719700) (lf 14765719700)) (node (lf 13872496543863466164280) (lf 8191291214212866113584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 1035930175722176517) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 981886979388588090) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587355) (lf 6789077440436839301140) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 1153035867104346182) (lf 3260675) (lf 3260675))) (node (node (lf 100617059377319) (lf 1144050653720461432) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750106329264) (lf 9372063002007264231514) (lf 140750106329264) (lf 140750106329264)) (node (lf 136905372803273) (lf 1153042460952985622) (lf 136905372803273) (lf 136905372803273)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3244349) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 981879282806980652) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 936826794463068174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 936838887815544864) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 9150422825756193669166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 1044938474623098940) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107210014928) (lf 8117450188125295378468) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220755) (lf 100064618266676) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855654) (lf 1144046255204073524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 7674512145478718750734) (lf 8120901657) (lf 8120901657)) (node (lf 2089211) (lf 7674701321951836094524) (lf 2089211) (lf 2089211))) (node (node (lf 14966546583) (lf 1144026463994478597) (lf 14966546583) (lf 14966546583)) (node (lf 139100906021037) (lf 9372080998813587701818) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709701) (lf 8191201126827155750932) (lf 15906709701) (lf 15906709701)) (node (lf 3211535) (lf 1153049062854688862) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3375437) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 8486340038001930223660) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 1130525562596212762) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 140749299908640) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 3473789) (lf 13758472331) (lf 13758472331)) (node (lf 26941189365801) (lf 9298140893534214635566) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 1044949469739376720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111830139851395718072385586) (lf 8560136018197622521894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 138547391594548) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 981884780365332534) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 1153011674090078222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 8560262131081817030716) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 138546787237895) (lf 2617548835) (lf 2617548835)) (node (lf 1564855) (lf 9298239989218691383372) (lf 1564855) (lf 1564855)) (node (lf 135805726941351) (lf 855766396733489174) (lf 135805726941351) (lf 135805726941351)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 8855419034664868462636) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 138004279394336) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 936853181466918944) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 94561490010119) (lf 1140973581) (lf 1140973581)) (node (lf 16174686383) (lf 1144014369366392884) (lf 16174686383) (lf 16174686383)) (node (lf 114912656949392) (lf 7231790286609372577804) (lf 114912656949392) (lf 114912656949392)) (node (lf 16712130791) (lf 1153022671488221232) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738707979) (lf 1116992772206690358) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622839) (lf 9298239977124063477814) (lf 16711622839) (lf 16711622839)) (node (lf 1810651) (lf 1153030365788028942) (lf 1810651) (lf 1810651)) (node (lf 17249067261) (lf 8191327250706466537534) (lf 17249067261) (lf 17249067261))) (node (node (lf 11342749859) (lf 1144040758250029158) (lf 11342749859) (lf 11342749859)) (node (lf 17248542909) (lf 1144046255204073550) (lf 17248542909) (lf 17248542909)) (node (lf 16712016103) (lf 7674692293861860409366) (lf 16712016103) (lf 16712016103)) (lf 3162407))) (node (node (node (lf 1253509) (lf 3178857) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 95662746533934) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 936845487771353136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312604388730732592) (lf 140751447654432) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936845489248256140) (lf 819750798753185838) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550824083) (lf 126450682937396) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 1153018271025725452) (lf 14967054535) (lf 14967054535)) (node (lf 141303956299961) (lf 1153042462697816112) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12684845205) (lf 1116994971229945914) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 1135009369000886330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376104025) (lf 828743699054985236) (lf 6376104025) (lf 6376104025)) (node (lf 3482023) (lf 1153043563685855302) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427555) (lf 1144052852743716988) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 9372026979807314968678) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 990876586591125530) (lf 893003) (lf 893003)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1144008871808237612) (lf 11879653543) (lf 11879653543)) (node (lf 15503794375) (lf 846758100450377748) (lf 15503794375) (lf 15503794375)) (node (lf 1126030764565676202) (lf 828753594659684384) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 8043699246124900122670) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 936853182742134846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464106941382832) (lf 1153042461892509732) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1252013892092182534) (lf 112159112134708) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105015777091763) (lf 7527109351664846848054) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777817) (lf 8191029986742780477454) (lf 1777817) (lf 1777817)) (node (lf 68727329366109) (lf 7674728343549600366652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819030159) (lf 119852807864325) (lf 12819030159) (lf 12819030159)) (node (lf 2072765) (lf 1117004865827618892) (lf 2072765) (lf 2072765)) (node (lf 15839592612) (lf 7674728321559367811092) (lf 15839592612) (lf 15839592612)) (lf 3326223))) (node (node (node (lf 303109) (lf 3408207) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 138000520839200) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 972878680487821344) (lf 16980484269) (lf 16980484269))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 9371981913024715604014) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523156041) (lf 1130525566756962392) (lf 44535523156041) (lf 44535523156041)) (node (lf 16779231410) (lf 1153025969352065062) (lf 16779231410) (lf 16779231410))) (node (node (lf 3825475609) (lf 139646903238708) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 1135007169977630774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 7674593210272011567118) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544365527102) (lf 8560289152679581302844) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013838499) (lf 139646433083399) (lf 12013838499) (lf 12013838499)) (node (lf 2089151) (lf 9372081008709192351820) (lf 2089151) (lf 2089151)) (node (lf 1108013067185733798) (lf 6936714444521079078934) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211553))) (node (node (node (lf 335877) (lf 3318163) (lf 335877) (lf 335877)) (node (lf 59927477755949) (lf 8855473077860397006892) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980235) (lf 855774095798157348) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 140750239547424) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 94566926106668) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1080966172666970164) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 1153006176397639692) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2089207) (lf 1153024870511509552) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 1144014369366392839) (lf 1269899) (lf 1269899)) (node (lf 1116994424628641944) (lf 9372080996614564446262) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810637) (lf 8560226076996030562318) (lf 1810637) (lf 1810637)) (node (lf 141304224751857) (lf 7674737355146901635140) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1368103) (lf 1135039056553410672) (lf 1368103) (lf 1368103)) (node (lf 12685090993) (lf 8855473103149164445786) (lf 12685090993) (lf 12685090993)) (node (lf 132506789404841) (lf 1153025968278323222) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 1384593) (lf 3342697) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1144009971319865390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 846777891659677752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363537) (lf 999920069864292384) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 139646433083444) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667223) (lf 1153024868095590412) (lf 16577667223) (lf 16577667223)) (node (lf 141303956054201) (lf 8191201146618365050936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14832607387) (lf 1144016568389681159) (lf 14832607387) (lf 14832607387)) (node (lf 9224227823600260169882) (lf 9150566947541339553850) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376071201) (lf 972858889278324756) (lf 6376071201) (lf 6376071201)) (node (lf 3178761) (lf 8560262142076933308496) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 6715398563727063498796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953832472922519257092) (lf 9298276037806919712880) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 1153012774407028762) (lf 909387) (lf 909387)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 9150368781461153497132) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 137998104789004) (lf 13758963909) (lf 13758963909)) (node (lf 109412288176133264657432618) (lf 1153030366593335322) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 9150404811357684154414) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849485) (lf 882808887701962812) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419347153) (lf 7674638258362913259556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 1116988374160179246) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 1144034160575987764) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135254830153926) (lf 8117504218126684389388) (lf 135254830153926) (lf 135254830153926)) (node (lf 1121531562716496056) (lf 1153030368606601272) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 103364428988556) (lf 1080976069681348684) (lf 103364428988556) (lf 103364428988556)) (node (lf 68723570810925) (lf 9298194943326812946490) (lf 68723570810925) (lf 68723570810925)) (node (lf 5973352481) (lf 1153012774004375572) (lf 5973352481) (lf 5973352481)) (node (lf 3326217) (lf 1153049061915164752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 8855256905078282829868) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 137998775877654) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 999890383049900064) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1035923578652573742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 1130525565549002822) (lf 44535523139599) (lf 44535523139599)) (node (lf 958515) (lf 1153018272770555942) (lf 958515) (lf 958515))) (node (node (lf 12282175639) (lf 119855827861556) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 9371783759039157452854) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 891790796242812942) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050675216444) (lf 7969930291925018607676) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122056126677134) (lf 131950321729614) (lf 122056126677134) (lf 122056126677134)) (node (lf 69823216705583) (lf 9150566957436944203852) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1153035863748902932) (lf 57731273252903) (lf 57731273252903)) (lf 3293461))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 9371864818334892130348) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 138001863180320) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 891816085010481184) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914795094032) (lf 9372062977818008420398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7583965261) (lf 140754334498910) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 1153035864956862502) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 918834388467810358) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136281) (lf 9298140897932261146678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1153022669206519822) (lf 1810525) (lf 1810525)) (node (lf 141304358756543) (lf 1153030369009254462) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1144034160575987790) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500754985) (lf 1153012774138593302) (lf 66527500754985) (lf 66527500754985)) (lf 3457315))) (node (node (node (lf 598057) (lf 3490145) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 9372026947921477763116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 846767996055027750) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695729) (lf 936857579513495584) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219409) (lf 1135001672419213317) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 981896874993221684) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 999876089398689804) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 1153030368069730352) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 102259816349703) (lf 14698111115) (lf 14698111115)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604059) (lf 1153043559927758862) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 7969930297422576746566) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750240579768) (lf 9298239996915272777818) (lf 140750240579768) (lf 140750240579768)) (node (lf 16175145129) (lf 8560226081394077073430) (lf 16175145129) (lf 16175145129)) (lf 3359023)))) (node (node (node (node (lf 548871) (lf 3473723) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 837764092583641132) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 140754333827084) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 1153043560733065242) (lf 1941675) (lf 1941675))) (node (node (lf 5033271307) (lf 3441009) (lf 5033271307) (lf 5033271307)) (node (lf 34637770743823) (lf 8043618181331607306286) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960662733) (lf 990895278759051324) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419314353) (lf 7674701308757696561188) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243006692703223812) (lf 1144009971319816199) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930775) (lf 1144040757645852724) (lf 34638441930775) (lf 34638441930775)) (node (lf 135254830006422) (lf 1153042460281896972) (lf 135254830006422) (lf 135254830006422)) (node (lf 1007707) (lf 1153042463234687032) (lf 1007707) (lf 1007707))) (node (node (lf 120958896734348) (lf 1135019265209892940) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548475) (lf 9372026955618059157562) (lf 1548475) (lf 1548475)) (node (lf 843875) (lf 1153022669609173012) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 1153049062452035672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 140754333909014) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 972874282441244704) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 1144009971320078382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 1130524466708447312) (lf 43435743043599) (lf 43435743043599)) (node (lf 811091) (lf 7010609516003201613862) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 136347495333895) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 9150503894947532996662) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 999877188910317582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910140) (lf 1153035866433257532) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 999903581216882830) (lf 136348502523982) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564859) (lf 9298194953222417596492) (lf 1564859) (lf 1564859)) (node (lf 131407277777095) (lf 1153006177068728342) (lf 131407277777095) (lf 131407277777095)) (lf 3227927))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 33538124898341) (lf 1135001672419491884) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 138003205521440) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 999902477677985824) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 138547525812229) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 981884780365135924) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 1152999579327774732) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800631) (lf 1153049059096592422) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850667668) (lf 981884783385329718) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11511308765289616048152) (lf 9298194941127789690934) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369933) (lf 1153025967741452302) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 8560226103384309628990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773096719422698307588) (lf 1144034161180262490) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325175) (lf 1144040757645852750) (lf 17114325175) (lf 17114325175)) (node (lf 13282196222757367775272) (lf 7969822184643240591382) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 819750793317351470) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 140754334040102) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992432) (lf 972891874627551264) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 1144008872412823596) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1135019264605519924) (lf 12282388643) (lf 12282388643)) (node (lf 14497120404) (lf 7674593209172499939340) (lf 14497120404) (lf 14497120404)) (node (lf 13872496543863466033208) (lf 1153035865627951152) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698373275) (lf 1035930175722176519) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 1035930175722340410) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827035) (lf 7969669061156398088212) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 8560262136579375169606) (lf 3293443) (lf 3293443))) (node (node (lf 127005338443943) (lf 1144050653250650119) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 9372081016405773746266) (lf 1597507) (lf 1597507)) (node (lf 9150666052579047833768) (lf 1153043560464629782) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 1080958476085526572) (lf 7046832169) (lf 7046832169)) (node (lf 12027736542807803314182) (lf 1130517865209397262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056395) (lf 999889283538255904) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 9297996778346138517550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 140750105632828) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014896) (lf 1153030367264423972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253525) (lf 102258474123271) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407855638) (lf 1135043453861691444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486395928) (lf 8191020979543525720078) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2056411) (lf 7969849227131725791292) (lf 2056411) (lf 2056411))) (node (node (lf 12819062927) (lf 1144026464464650316) (lf 12819062927) (lf 12819062927)) (node (lf 16980091067) (lf 981896874993238092) (lf 16980091067) (lf 16980091067)) (node (lf 15637979301) (lf 1153024868632461332) (lf 15637979301) (lf 15637979301)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 8855274919476792344620) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 140754333941786) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 846777889042399264) (lf 1941709) (lf 1941709))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365777) (lf 9371927869829187059758) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364581849158054887438) (lf 1130531063778312272) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056439) (lf 7305766428382346068006) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 138546787024903) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 1035927976699084854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 6936723447322287325198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 1153040264479834172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87650737709102135901454371) (lf 138547525812302) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 131407143297191) (lf 972859988789952534) (lf 131407143297191) (lf 131407143297191)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 17180680224) (lf 6107521035) (lf 6107521035)) (node (lf 16175194343) (lf 972881979022753824) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 819749699241558060) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 918836583665713204) (lf 11879686313) (lf 11879686313)) (node (lf 1080978823225868432) (lf 7674512144379207122956) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2040055) (lf 7674692308155511570480) (lf 2040055) (lf 2040055))) (node (node (lf 1270046982567772170) (lf 1135007170581987382) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614297241) (lf 9372026953419035902006) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 7969930266636251168782) (lf 14832853197) (lf 14832853197)) (node (lf 141304358969585) (lf 1153040264614051902) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11611185315) (lf 1117024657909678192) (lf 11611185315) (lf 11611185315)) (node (lf 12819308721) (lf 1135043453861691470) (lf 12819308721) (lf 12819308721)) (node (lf 15638257865) (lf 1153024868766679062) (lf 15638257865) (lf 15638257865)) (lf 3211559))) (node (node (node (lf 1384581) (lf 3211625) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 981880382318608430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 1130517867491098672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363561) (lf 990910671452045344) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 837765192095219717) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 131948912164916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577716441) (lf 7674674273965792755724) (lf 16577716441) (lf 16577716441)) (node (lf 136905775456441) (lf 1153043562209460272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832328853) (lf 1135009369605242938) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029082) (lf 1144016568389845050) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376104017) (lf 846758097832902676) (lf 6376104017) (lf 6376104017)) (node (lf 3514795) (lf 1153049061244076102) (lf 3514795) (lf 3514795))) (node (node (lf 127005875298467) (lf 1144052852273938439) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 9298276032309361573990) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 999883785980084250) (lf 892971) (lf 892971)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 6863008545114027376684) (lf 12416524455) (lf 12416524455)) (node (lf 15503777987) (lf 936830092997951508) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 846767993437601824) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 9150503890549486485550) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1044939574134726718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818463007429755056) (lf 1153043561404153892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1252030384833748998) (lf 112155286732807) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 1153003977508569102) (lf 16711885001) (lf 16711885001)) (node (lf 68727329235005) (lf 1153029269363392572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14966513807) (lf 119855693643854) (lf 14966513807) (lf 14966513807)) (node (lf 16980091053) (lf 1135019264605536332) (lf 16980091053) (lf 16980091053)) (node (lf 129757942939812) (lf 1153029266679037972) (lf 129757942939812) (lf 129757942939812)) (lf 3178773))) (node (node (node (lf 565253) (lf 3440975) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 8043699245025388494892) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 138001057775648) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 999900278654697504) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 9150666020136072118318) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465229) (lf 140751984681048) (lf 5436465229) (lf 5436465229)) (node (lf 8389599349) (lf 1153029267886997542) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 139646432870407) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 1144014369366589494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967399051466) (lf 1153012773601722382) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457101795695841518534718) (lf 1153043563014766652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476983971) (lf 139647037456462) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 1035947767908483150) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108016365720617126) (lf 1153011674626949142) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244321))) (node (node (node (lf 335889) (lf 3375457) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 9298194935630231552044) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 936838889090973732) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 972885277557686304) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 94567060324396) (lf 3288473613) (lf 3288473613)) (node (lf 16174686377) (lf 1116994970222805044) (lf 16174686377) (lf 16174686377)) (node (lf 6107586627) (lf 792710503452639244) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 1153025970023153712) (lf 17114783927) (lf 17114783927))) (node (node (lf 1532059) (lf 1144014369970962486) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 918836583800078394) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 1153035863346249742) (lf 2072797) (lf 2072797)) (node (lf 17249050873) (lf 1153035866970128452) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628003282983) (lf 1144046255204073477) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248526521) (lf 9150621008329054142554) (lf 17248526521) (lf 17248526521)) (node (lf 136904835915977) (lf 1153029266813255702) (lf 136904835915977) (lf 136904835915977)) (lf 3326247))) (node (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 7527091332868290822190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 936849884207251512) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363505) (lf 140752253059104) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5570256915) (lf 95666437734446) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 1035947767908483124) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577716423) (lf 7674701295563557027852) (lf 16577716423) (lf 16577716423)) (node (lf 136904835801273) (lf 1153024871048380472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12684796045) (lf 1144016568994218042) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 9298140900131284402234) (lf 1548349) (lf 1548349)) (node (lf 6376005665) (lf 990873288056242196) (lf 6376005665) (lf 6376005665)) (node (lf 3211529) (lf 1153040265822011472) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 6862972516317008347180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1459205866317692932) (lf 9372063014101892137072) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 909355) (lf 1153018271965249562) (lf 909355) (lf 909355)) (lf 3178809))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 9297942734051098345516) (lf 3288670247) (lf 3288670247)) (node (lf 13758963909) (lf 846753702403866636) (lf 13758963909) (lf 13758963909)) (node (lf 1958125) (lf 1153035864151556122) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 9297978763947629002798) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 891816086956720188) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419347121) (lf 1153018272636338212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013756563) (lf 1135002772535476270) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1080990361923141684) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122060287819926) (lf 8191291194421656813580) (lf 122060287819926) (lf 122060287819926)) (node (lf 1153058409375531192) (lf 8191291218610912624696) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120956615032972) (lf 1117004866700378188) (lf 120956615032972) (lf 120956615032972)) (node (lf 1423171021246464044) (lf 9371981919621785370682) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585318752055656528) (lf 7674638249566820237332) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3178765) (lf 8191345279398627213400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 9150404810258172526636) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 846759199962005526) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 140748628738080) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 1080959575597367342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 972891875365814352) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 7674674288259443916838) (lf 974947) (lf 974947))) (node (node (lf 1237139) (lf 126452763508788) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 918834384776822838) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 936826793187606542) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050138345532) (lf 8117504244514963456060) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122058542629014) (lf 131948912164871) (lf 122058542629014) (lf 122058542629014)) (node (lf 69823216672815) (lf 9298140910026889052236) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 1153040261795479572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 981879282807193644) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 138001997414432) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 936852081955274784) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 102263641554949) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914660876304) (lf 9372080992216517935150) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 639588115048153100) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 1153040263003439142) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393365) (lf 918834388602028086) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 9371927874227233570870) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869901) (lf 7674692289463813898254) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 7969930293024530235454) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078338083) (lf 1144034160575987717) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 1080990361923141710) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642313) (lf 1153018271696814102) (lf 66528037642313) (lf 66528037642313)) (lf 3178789))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 9298276000423524368428) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 936839988602601510) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722499121) (lf 990900775847247904) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956877) (lf 1135001673023848492) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1035940071326974004) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 140746883858444) (lf 14832672917) (lf 14832672917)) (node (lf 66527500640313) (lf 7969930285327948841008) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 102263641718842) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 9298077849736501100602) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604047) (lf 1153049057485979662) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 8117504250012521594950) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1135043454599921784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750240579760) (lf 9372026973210245202010) (lf 140750240579760) (lf 140750240579760)) (node (lf 16712016073) (lf 1153035863883120662) (lf 16712016073) (lf 16712016073)) (lf 3457327)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 918828887084269612) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 137998239006734) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056431) (lf 1153049058291286042) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 3457393) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 8486340039101441851438) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 1130524465366270012) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 1153025969217847332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 1144009971924451374) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 1117024657037197364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1153043559793541132) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 1153043562746331192) (lf 1007675) (lf 1007675))) (node (node (lf 10403111055) (lf 1135019264605519879) (lf 10403111055) (lf 10403111055)) (node (lf 16980091067) (lf 9298276008120105762874) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 7674692292762348781588) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 1153043565162250332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 837764093925867564) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 137999044313114) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 990888681219162144) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940491) (lf 3416479) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 8855419035764380090414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 999913473130086480) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 7674692302657953431590) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 136348502523956) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 9298077847537477845046) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 140747018076174) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 8117540273311982485564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 158331889188880) (lf 138546787237893) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325179) (lf 9371981929517390020684) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 747680004065984534) (lf 131407277777063) (lf 131407277777063)) (lf 3277079))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 1144008871808450604) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 138003473989664) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 1044938474622779424) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 783720902088310828) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702697) (lf 1116992771199516724) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 5682263784414951669772) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 7674674293757002055728) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 9371981917422762115126) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 1153029266276384782) (lf 14832853197) (lf 14832853197)) (node (lf 9408965512754617893054) (lf 1153035866567475262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773132748219717271556) (lf 1117019160485757030) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819341497) (lf 1117024657037197390) (lf 12819341497) (lf 12819341497)) (node (lf 13282196226605859799080) (lf 8117396137233185439766) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 837765192095268910) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 846773493613166640) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 990906273405468704) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 95666437521454) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1144026463994478644) (lf 12282388627) (lf 12282388627)) (node (lf 14765555860) (lf 1153012773467504652) (lf 14765555860) (lf 14765555860)) (node (lf 13872496543862660726840) (lf 8117540266714912718896) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120409073868947) (lf 1080966174076698682) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 1080966172667134010) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587355) (lf 1153003977911222292) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 8191345269503022563398) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 1144050653854679160) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 9150666050922397696102) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1153049058022850582) (lf 909421) (lf 909421)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1116987273641361452) (lf 7046897705) (lf 7046897705)) (node (lf 12027736546106405347334) (lf 140754333843470) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056363) (lf 1044925280483049504) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9371783754641110941742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 140754334220348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8892402629997261095088) (lf 8191291207615796346916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 102263641554996) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1144050653250650164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777865) (lf 1153002877996924942) (lf 1777865) (lf 1777865)) (node (lf 2056379) (lf 8117423179721670639676) (lf 2056379) (lf 2056379))) (node (node (lf 14966546575) (lf 1144026463994478599) (lf 14966546575) (lf 14966546575)) (node (lf 1548461) (lf 1035940071326990412) (lf 1548461) (lf 1548461)) (node (lf 15906414757) (lf 7674701299961603538964) (lf 15906414757) (lf 15906414757)) (lf 3260687))) (node (node (node (lf 106501) (lf 3490125) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 9150422824656682041388) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 137999715434528) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 855785088431357984) (lf 1941677) (lf 1941677))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688749) (lf 8855473078959908634670) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 140751447810128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023603) (lf 7674701309857208188966) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 138547525812276) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 1080963973643878454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 7010510423617259749390) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 8191345264005464424508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 139646433083397) (lf 11208532131) (lf 11208532131)) (node (lf 1564847) (lf 9298276018015710412876) (lf 1564847) (lf 1564847)) (node (lf 1108016365787996358) (lf 140747554947094) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 59926672416805) (lf 9298140892434703007788) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980291) (lf 17181925408) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 990896377800671264) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 837764097751072812) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 102259816349748) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422757008) (lf 1153002877862707212) (lf 131955422757008) (lf 131955422757008)) (node (lf 16712130743) (lf 8117414165925346115632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1270064574753816586) (lf 1135007170716205110) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16711622825) (lf 9298276005921082507318) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 8117504219226196017166) (lf 16980353243) (lf 16980353243)) (node (lf 17249067257) (lf 1153042463637340222) (lf 17249067257) (lf 17249067257))) (node (node (lf 11611218085) (lf 1117024658043895920) (lf 11611218085) (lf 11611218085)) (node (lf 17248542905) (lf 1144050653250650190) (lf 17248542905) (lf 17248542905)) (node (lf 136905372803303) (lf 7674701301061115166742) (lf 136905372803303) (lf 136905372803303)) (lf 3227943))) (node (node (node (lf 1646725) (lf 3228009) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1116988373152989230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1130525564072607792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192074449) (lf 999917870841004064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111379) (lf 837765192095219719) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 136347495546932) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967054487) (lf 1153022669072302092) (lf 14967054487) (lf 14967054487)) (node (lf 141303956185305) (lf 1153049059767681072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684845197) (lf 1135009369739460666) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 8486484160886587736122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376103969) (lf 882786895388737556) (lf 6376103969) (lf 6376103969)) (node (lf 3547567) (lf 8117540284307098763344) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 1144052852877934716) (lf 127005875364007) (lf 127005875364007)) (node (lf 111063963566275) (lf 9372063008604333998182) (lf 111063963566275) (lf 111063963566275)) (node (lf 909411) (lf 140747823382554) (lf 909411) (lf 909411)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 7527091331768779194412) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 1130517865612050452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389533805) (lf 855775192826560544) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 9298077843139431333934) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1130517868833275972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 6789194543922755797030) (lf 974965) (lf 974965))) (node (node (lf 10268893331) (lf 112159246352436) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 8486340043499488362550) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711884953) (lf 1153006176531857422) (lf 16711884953) (lf 16711884953)) (node (lf 68726792364093) (lf 7674737350748855124028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966841495) (lf 119855827861582) (lf 14966841495) (lf 14966841495)) (node (lf 1564735) (lf 1144026463994495052) (lf 1564735) (lf 1564735)) (node (lf 15570862244) (lf 8191246162823429537812) (lf 15570862244) (lf 15570862244)) (lf 3195157))) (node (node (node (lf 1155205) (lf 3457359) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 8855355984270085161004) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 103360737280032) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1044936275599491104) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 3441023) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672337) (lf 9298239972726016966702) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1130525567025397852) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 1153030367398641702) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 139647037456436) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 8486484158687564480566) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051418) (lf 7674638246268285353998) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 141304358953183) (lf 1153049060572987452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12013854883) (lf 1035947770123173978) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 1080983764853276750) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 7305658333195195957270) (lf 1908841) (lf 1908841)) (lf 3277089))) (node (node (node (lf 598033) (lf 3408225) (lf 598033) (lf 598033)) (node (lf 59927477723173) (lf 9371981911925203976236) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698504331) (lf 936838890701586468) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 990899676335603744) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 1080958477495304236) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 1135009369000722484) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 882782497342226444) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 7674728336952530599984) (lf 2023655) (lf 2023655))) (node (node (lf 1794203) (lf 918836587491065914) (lf 1794203) (lf 1794203)) (node (lf 34638710399003) (lf 8043699252721969889338) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 1153040261392826382) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 1153042464039993412) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199971) (lf 1144046255673950320) (lf 30239724199971) (lf 30239724199971)) (node (lf 17248526513) (lf 9298194960918998990938) (lf 17248526513) (lf 17248526513)) (node (lf 136904835915945) (lf 8191246163922941165590) (lf 136904835915945) (lf 136904835915945)) (lf 3375405))) (node (node (node (lf 1384601) (lf 3391851) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 819750794927980590) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 1130517868027969592) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 140752387293216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 95666571952174) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 1080983764853276724) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907031) (lf 1153025967607234572) (lf 14966907031) (lf 14966907031)) (node (lf 1153058410315186392) (lf 7674701319752812838968) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14832279693) (lf 112159112151116) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 9371927876426256826426) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241853521) (lf 999880487445200916) (lf 6241853521) (lf 6241853521)) (node (lf 3227913) (lf 8191345275000580702288) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707362447494) (lf 783720898397323308) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1459208065542299652) (lf 9372081028500401651824) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 811083) (lf 1153022670011826202) (lf 811083) (lf 811083)) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 9371729710346070769708) (lf 3825541159) (lf 3825541159)) (node (lf 1646789) (lf 1130517865075179532) (lf 1646789) (lf 1646789)) (node (lf 2056429) (lf 1153040262198132762) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 3375473) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 7527109347266800336942) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 936852083230507068) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 7010609514903689986084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 801725406134829203) (lf 1135002772669693998) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1499191) (lf 1117019159478976564) (lf 1499191) (lf 1499191)) (node (lf 135254830153878) (lf 1153035863212032012) (lf 135254830153878) (lf 135254830153878)) (node (lf 1024123) (lf 1153035866164822072) (lf 1024123) (lf 1024123))) (node (node (lf 120958896783508) (lf 1117004866834595916) (lf 120958896783508) (lf 120958896783508)) (node (lf 1423205656064065580) (lf 9150666026733141884986) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585318752055656480) (lf 1153018271562596372) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3195149) (lf 1153042465382170712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 9297978762848117375020) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1130517865746268182) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 846773490995822624) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 1116988373153202222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1130522267685158992) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 8117396146029278461990) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 131950321729588) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 8043699250522946633782) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 972855590743441422) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852565098911132447113276) (lf 8191291220809935880252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122058542629006) (lf 131950455947342) (lf 122058542629006) (lf 122058542629006)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798886) (lf 1153042460818767892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162391))) (node (node (node (lf 122887) (lf 3227993) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 1080958476085739564) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 114355853721632) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 972880879511109664) (lf 8523735143) (lf 8523735143))) (node (node (lf 96216999387275) (lf 9060335621) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526761) (lf 837769590141796404) (lf 97318524526761) (lf 97318524526761)) (node (lf 7583965201) (lf 6493893502061884063756) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 1153042462026727462) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 100064484245558) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 8855473083357955145782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369947) (lf 8191201123528620867598) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099734106302) (lf 8117504245614475083838) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 1144034161046044762) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1117019159478976590) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642281) (lf 6936804516513626652694) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 9372062976718496792620) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 1130517866820010022) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 999907975236206624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 1135001672419213319) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 1080976068271767604) (lf 3959873587) (lf 3959873587)) (node (lf 14765719748) (lf 7674584201973245181964) (lf 14765719748) (lf 14765719748)) (node (lf 13872496543863466164312) (lf 8117504237917893689392) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 981886982408585274) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9371864826031473524794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 675621310113693716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227907) (lf 8560226107782356140102) (lf 3227907) (lf 3227907))) (node (node (lf 100616656707747) (lf 1144050653250650117) (lf 100616656707747) (lf 100616656707747)) (node (lf 140750240546992) (lf 9298276025712291807322) (lf 140750240546992) (lf 140750240546992)) (node (lf 16712016041) (lf 1153040261929697302) (lf 16712016041) (lf 16712016041)) (lf 3522863)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 94563234906156) (lf 7046766629) (lf 7046766629)) (node (lf 12027628456416746422278) (lf 846754801915494414) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1958091) (lf 828752495148040224) (lf 1958091) (lf 1958091))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169894) (lf 8855274920576303972398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 999902478013808700) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419117745) (lf 7674728330355460833316) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243022086067363844) (lf 100064484048948) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638307581975) (lf 1135039055815114804) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 1153049057351761932) (lf 8120901705) (lf 8120901705)) (node (lf 2072827) (lf 7231979464182001549372) (lf 2072827) (lf 2072827))) (node (node (lf 12819062935) (lf 1135019265344110668) (lf 12819062935) (lf 12819062935)) (node (lf 12685107373) (lf 9372062984415078187066) (lf 12685107373) (lf 12685107373)) (node (lf 811043) (lf 7969840197942238478356) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 1153049062720471132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 8043618180232095678508) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 846761398985261082) (lf 5973352521) (lf 5973352521)) (node (lf 16175177901) (lf 999895880608120864) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 3441021) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 9150566940944269787182) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 1130525566220091472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 8191201136722760400934) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 138546787024901) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322647) (lf 9371864823832450269238) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 7674584203072756809742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 8191327249606954909756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1335331) (lf 138547391594574) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 9150666036628746534988) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 828744798566613014) (lf 128108608413863) (lf 128108608413863)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 33538124898317) (lf 8486484153190006341676) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107553867) (lf 138003608223776) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 140750105313312) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 783720902222528556) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 1135007169977434164) (lf 11879702673) (lf 11879702673)) (node (lf 131955422757064) (lf 6051198665889813790732) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114800375) (lf 8560118009296671146032) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738707987) (lf 1080963975053443126) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 8117459183229922230286) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 8117540274411494113342) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773132750418941878276) (lf 1135033558995271782) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819341489) (lf 1135039055815114830) (lf 12819341489) (lf 12819341489)) (node (lf 16175145191) (lf 1153022669743390742) (lf 16175145191) (lf 16175145191)) (lf 3326245))) (node (node (node (lf 1187973) (lf 3539303) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 918829986595897390) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 936845486160740400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488242360368) (lf 999913472794427424) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027202705) (lf 819750793317302279) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 119852807864372) (lf 12550824099) (lf 12550824099)) (node (lf 120960776175764) (lf 7674638245168773726220) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496542763149099064) (lf 1153040263674527792) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403094669) (lf 1080966174210916410) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559987) (lf 1116994970222968890) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089183) (lf 1153006176934510612) (lf 2089183) (lf 2089183)) (node (lf 3449251) (lf 1153042464174211142) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360931) (lf 1144052852273938437) (lf 100617059360931) (lf 100617059360931)) (node (lf 13356277955) (lf 9298240003512342544486) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 972862187813208090) (lf 893027) (lf 893027)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1135001672419278892) (lf 11342766245) (lf 11342766245)) (node (lf 13490512067) (lf 137998641659924) (lf 13490512067) (lf 13490512067)) (node (lf 1663147) (lf 140748494503968) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 918829986730311726) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 891817186468347966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107209818288) (lf 1153035864822644772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256632912558071889926) (lf 112155286732805) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 1144052852273938484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2040025) (lf 6936651389728249266190) (lf 2040025) (lf 2040025)) (node (lf 2072701) (lf 1153025970828460092) (lf 2072701) (lf 2072701))) (node (node (lf 14966841499) (lf 1144026464598868044) (lf 14966841499) (lf 14966841499)) (node (lf 16980091053) (lf 1080976068271784012) (lf 16980091053) (lf 16980091053)) (node (lf 15839592644) (lf 1153025968144105492) (lf 15839592644) (lf 15839592644)) (lf 3293455))) (node (node (node (lf 172037) (lf 3359055) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 9297996777246626889772) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 137999849668640) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 936849882931986464) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688745) (lf 9298194936729743179822) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 140754334384208) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8117423167627042734118) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 139646432870405) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 1116992771199713334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 7305658328797149446158) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902398014) (lf 1153042463503122492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476967587) (lf 139646903238734) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 9372062994310682837068) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365787996326) (lf 6789140491931134230550) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3178785))) (node (node (node (lf 598023) (lf 3539291) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 9371927868729675431980) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 846766896543399972) (lf 14698520779) (lf 14698520779)) (node (lf 16175194287) (lf 999903577189629984) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 918828890909671468) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 981886979388424244) (lf 11879686289) (lf 11879686289)) (node (lf 131955422724240) (lf 1153003977374351372) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114783975) (lf 8191201142220318539824) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 1144014369836744758) (lf 1269907) (lf 1269907)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 8191291195521168441358) (lf 16980353229) (lf 16980353229)) (node (lf 17249067249) (lf 1153043563148984382) (lf 17249067249) (lf 17249067249))) (node (node (lf 774711505958748292) (lf 1135039056419192944) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17248542897) (lf 1144052852273938510) (lf 17248542897) (lf 17248542897)) (node (lf 132506789404873) (lf 8117423158830949711894) (lf 132506789404873) (lf 132506789404873)) (lf 3260711))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1135002771930906670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 140754334122032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192074417) (lf 140751984590880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 837765197262700590) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 138546787237940) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564253847) (lf 7010609501709550452748) (lf 14564253847) (lf 14564253847)) (node (lf 141303956185273) (lf 7674692312553558081592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832328845) (lf 1144016568389681157) (lf 14832328845) (lf 14832328845)) (node (lf 9224218816401005428890) (lf 8855419042361449857082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376071249) (lf 936830091722489876) (lf 6376071249) (lf 6376071249)) (node (lf 3383707) (lf 8191327260602071187536) (lf 3383707) (lf 3383707))) (node (node (lf 6715398561535624495238) (lf 783720896652492844) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 9372081023002843512934) (lf 1613893) (lf 1613893)) (node (lf 1007727) (lf 1153011674895384602) (lf 1007727) (lf 1007727)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 819749695416352812) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1130525562193559572) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 936839987327189024) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 9371864819434403758126) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1130525565414785092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 8191147093527231856678) (lf 958563) (lf 958563))) (node (node (lf 12282175639) (lf 8926117940) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 792711602964267022) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8191246184813662093372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966841487) (lf 126450682937351) (lf 14966841487) (lf 14966841487)) (node (lf 34638576148527) (lf 8486484170782192386124) (lf 34638576148527) (lf 34638576148527)) (node (lf 15839297700) (lf 8117504222524730900500) (lf 15839297700) (lf 15839297700)) (lf 3227925))) (node (node (node (lf 1220741) (lf 3490127) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 9150503889449974857772) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 138001326243872) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 140749836845088) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 9372026949020989390894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7583965263) (lf 140754334482524) (lf 7583965263) (lf 7583965263)) (node (lf 8389566517) (lf 7969930279830390702118) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 837769590141796359) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 8855419040162426601526) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820175514) (lf 1153018271159943182) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304358887647) (lf 1153029269497610302) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013887651) (lf 1117012563415990362) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 1117012562409111630) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642343) (lf 7674593214670058078230) (lf 66528037642343) (lf 66528037642343)) (lf 3326241))) (node (node (node (lf 335897) (lf 3440993) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 9150666019036560490540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981896882577490058) (lf 1130525563267301412) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144046262788341934) (lf 999906875724562464) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288604689) (lf 1116987274514333740) (lf 3288604689) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 1144016568389681204) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832836805) (lf 936825693675978764) (lf 14832836805) (lf 14832836805)) (node (lf 16577781943) (lf 7969876242132420296752) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 918836587625283642) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 8486421110491804434490) (lf 33539064487963) (lf 33539064487963)) (node (lf 1826911) (lf 8191345238716696985614) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 1153043563551637572) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 1144046255204073479) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248493745) (lf 9371981937213971415130) (lf 17248493745) (lf 17248493745)) (node (lf 16712081641) (lf 1153030366324899862) (lf 16712081641) (lf 16712081641)) (lf 3457325))) (node (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 8043600166933097791534) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1130525564609478712) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 140753058463776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 981880385338818606) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1117012562409111604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577716375) (lf 1153029266142167052) (lf 16577716375) (lf 16577716375)) (node (lf 1153058410315186360) (lf 8117423177522647384120) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832607381) (lf 112159246368844) (lf 14832607381) (lf 14832607381)) (node (lf 68723570860085) (lf 8855473085556978401338) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241853473) (lf 140747420729364) (lf 6241853473) (lf 6241853473)) (node (lf 3260681) (lf 1153042464845299792) (lf 3260681) (lf 3260681))) (node (node (lf 8486322024707295297670) (lf 8043564137036567134252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931139) (lf 9372081032898448162936) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 1153024869035114522) (lf 811051) (lf 811051)) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p32746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc22784ab100e096438581bd036a18f4308860d03b2194c0f98b0d159a0e9439d88bf0ee21f947d8828f04622b6c1d583709f63184430282af056a3ec2403c6c90d962c1c0f98acc84b30dec2d68aff0e1612ac0da863d0c2218140ec838b15b608c41d1873b117622fc3b68771100e21f43f28365051e1ab4157860304b228541cd8277162602dc3118ae8a0630e2c56d502f8e763d06810828e9d0f223c43f4259845a1c2c1d1873b11761db443e86030c4a0e645894255845a18f47a08adb07461cec45d88bf0eda1dc443e87e50c060a3c12c825507623a1a7a0c6110c1a3d02816c2d904e93d061de837090e302dc13d45ad895606f40da81d90b5a2c1c32d86530cb207cc53a8b0d15ea2c5456688711e8218f457a8b150d961c242af873b117e1dc43f2883d11761db440388b70eee221c3088605097e407414782af056a285413a8feb06f62b6c80fc2e706c940762f986010cda0a0c25a4f418aca2b34365870910e218f439d88bb0eda201c566860f0c1a15040a68b0502d62b6a582c23105ce0db22d6c4ab006224b42d085ad0d821b343648acd162a15a458286cd192e2b32582c41d08722c122d6c5a1095600c449685ad0abe3d04586865703fa1b840948c970a0e10e420e4f418b42198425581b50e6718142d845ad8b4212ac0da86050e6616b47a04fb184ea28527a0c4ab036a326a399c73316261c1c2d0858b095606f431e81d9125a195c32a8a7503fa2c54438873b117a1dbc43585a90816325a399c58b095606f40da863d03b21ccc2d385bd193718142cc4c978dc215ac495c1290a1521c6308860d10e11cce435876f117a1cca438c39d07462b6c0b583788e6718f4307860d0c0a153c35c8f950e521cf42af8b150cc71c2439945b18b3216b67d8859e895724b480e85b109560cac30686b8895716b4255865b160e197458a86c90e12162c32b8b0d15ea18f4307860d03b224b4494866315fe12fc39988b7117a1ddc3b7885b10d616a420585090a1a16142a1853f02c2058c019840107e9198e2d684ab0cba2c5432b8b0d15ea196c58381d90d921c242c5863d0c0a1ccc45b88bd0eee1dbc42d886b0b4e16a42de840b0a1214342cb8409097e2ba42a285848b6714ac23a884d117220c22d6c4ab0cba2c542b28af4895724b480e81f90b661b7c09484ab0abe142a255c659162a2bd43298b0d0b6616b42d08a7503b20ec4308860d09560e8c56d82e9205512ae384863d168e407c31e870912560a5414782b5056e285433184ab0e7222ec3b6887d10e2180a255c44f09562bfc2b58f4090e3163464d8c97084e172c209882510e12d1e308860d046208b456d8a1505d20e241b84665874e2b6a331c2af0c221834302861d0c3e198c3328b1315d23d2c1cb8b47091a1cba815c15b06f140a64269027917222a2812c88f0fc9408e384823107460a5439d90218fca223c45f501f8fca1dc445f8738a03b07dc32d81fa8b63014c37085b103f5406e36a83510e054066442877ea02f0fbc20e501580a6086414d81f6a0271e74808c8a70f71403e06c81aca01b03fc35c405980b6016404380a49f331b7c7cc500b886e134a804c6b50a05401e27986b8a00b00fc0a2808286cf0e041b350038e2a08e430c500180a6086c0414fff801e000410681c89ffb10dc26b4ffb80aa10ec0414ff99cfe199c73847c7914e1f1a7fbc21700a606d40fd4ff580a608640fe4825914a20927f9c7110d9e3fc632e83b70e8d3fbe1aa835701053fb622280829fd705ac7f4c3ab17e13f9e41a86030ee622027f2c7130a82116c20e4fe3917220127f0c2eb069a079c19a4fcd8e120b9c365836d1f7e1cd27e1cfc30b0913563b688ba899f133c03d84d49e1f12ec225847499ef3c3c67b84691e213eb625d858897e31c545d4c23907120dd25a3c639072e09e2582c1290a0d29665f88fcd1fc22fbc52c88a90eee213445b8b4694b329647f08bef17e21c2458286bf1f5a1c8c5d4854717b13eb61bd837f16fe1c540ad83ab1f593f8652c8fdb873618e47e8c70f1f69296652c8fd117de156c7ed4fdf86ea182c3974fdd8f5622643c94fdb94b23f445f78fc787323f1a7ecc6e10d713f5e0e182af04bd3eae38786091f553f465f887091fa21ddc4548fbb16093f465f8884d116e3f2c7e68fd09fa7056c1b94fd197e22fbc5a3cfd10e122f1432687390e660e7435386cb1fa62d1c7eac12903493f4e0a6815d17b2151c2964fd18abe15ac5ec8547178a3f3e384864d089e1ccc353852a9f9b15945e24fcb87323f262ad8fc78e1e18c43974fc58c6e1cba7e1cf9d10b53f06204859e9f771afc31283830e412ea639187210a86152c30d86251752296405b840908ae12721b4c70906d10d9e3848fbb0eee22a41b388070eda22ec1b4c7370e721a742f6872086cf0d9c35183689f7f22ec7dec8ad100d3eee3848805116e0d9c35487369f730b941b24fb78ab61ca27dac55b0e5d3ece25d858486d30da42f987209f6311042f54faf8e12213442787770eda22a445d871f0bda1cca7d6c23906e93eae1cc872e9f531c2439b88bb0eda213c22686271f4e1aac2954fa78e12193c11687351f4b180c45d8fa3915a21f27d0c6bb0c461c827cfc2e706d53e7645c88b69f371dcc4604f998cb607d42dd4f978db61d327cac54f0a753e4e118822f1405) (ReplayFast.packedGroup 6 0x190436586628fcb2ba43b8d04915e91dbe1d5876f0c2e1c540ad904c8edf1dbc0ad8715209d1dbe0ad823f14ea326c57f870b02da3a7c58a864f0716416c56686cb074a1cec45e88bf0ede1dc43fa87e5075608fc53a8e9f162a416c56683a50d96193c115871506e60b840d281a7022a02ec1898293067a0abc1f0505b8e2a0ba41de83729d3f08fc53a8239142a090c308816d0e2a24b41e28fa31f2e1d2c35a86d7159a0dcc58381ff03be1d5c1ee8b0d056a3a7a7dac6251f6a198a7d1c715078a1d320b6c16d20b62c5430b8fa2a0bb1b643a64c9b8e2a326a0b6c16d162a416e36c855f0e2a0f143a6860f15ea416c2b08afea0b71c540b5904aa0b31b84094833aa057059457f416d8e2a0eac0b6902aa0af221c33650538c9e1c2436583a50e6905b61778fa302da40d632f8afe9f471c547d18af4a0431c2438f8b4720071c2436486470e6916a62c585a89f6b2d1c392416d95ea116c22e86170e2a24b4494816d00660bc41bc8565078a2c5243dcfa50cc516ce23a85b310621aac1c8c77710f6180a1b7c7270c0622a445c887a84ab2bfc12a836f0722400c50a439187222c3438a82551f6a201c589862b0c313ed61c58391161a1c54305880716261cae3ae872a90ab1dcc42a48078c4a0e362a38fea86df2bfc2b3844f0c9a1c24304861706de00ac01881b5037a201c22f8663116e22ec3bb876d1152213c43e838d16263ed41c5871506ee0dc40a685330d421aac4388a152042189439050218e3a180c11690349f6b159c22787090e2a18e42978723029a0dec1bb438d8ace113c3848715071a14bc0a69052871b150c38a903c86df182438a902115d24124589836f0a8640f21b7d02115d2412458987090ace113c30b838d0a5e053430b86090e2a415c1b7839306e90dbe38a836f1f69415e0a6871520a5412631185491fd50e362b3864d0e121c54426884f0eee1db445488bb0cc61ce4365839d159a0ba41b8837b07120e3450a8b130c4e152439250218c2e24b44948537209228548108b1305e2185c38a815f20a70e4c1bb50218c4a4082824c2f10e2a0e3c0af8376a0430bc42b3864d0e121c540ec815f02220ddc1bc810706f60e7408a832d0e722b3445b88bd0d961ddc3b788a90fea1c8435183169fd7159c38486390e3e22a43bb884d116e3f3a31cc567089e1934384869d0d42198c26a852a890722b44274391925218e40da821703ae0e3c57a83911626095431c81b51252085c0eb9003047224b42418feb05d20bc456686cb0a6e2ba48108aff1fa711747e950218c3a19042b3903f0cc53fae38a83c106e105b604f816d1fa7116c0194483836a085c4968fd2872318e40da8929042e075c31a825520061c5449683910e5e3f4c57a8feb09060bc430f8ae90a6f116422a8032890724a44968639036a085c0eb823904aa400c1c88fd30c6a1c543978543089219043848feb05d22b34365853706ea0e7414d873504f222dc05184830eee2ba441884bd08e914de2a184490e12053429b8aff0ace14bc33184d589aa213a7f5c2390e2a0dc41bb829b02ee09e27e9c71503f207dc36f82e90d7118e60ec8af50c7208ac3058617047208fc50a8a751fa62c4c15a86210c821c247f58ae92092414c39c902104b1414e82486410e2a0e741d28acd071a0ba41b9814d02d62bfc22790530eee221c821c4bf0cd93f4e15a86210c823fac57490491fa622dc3bb88870cd616f42cc4fd3856a188432087090e72198c1ce83a50d3a1a9456682e91fa61c8445488ab0eee1db43f1887b11120a4430184a30cd93f4e38a837b1fa53fae15a86210c821c2438a84bd089619b4443877710f622dc30186a51f46198a31ccaf50c821c248218a1520ae2ba425e861f08963fac57f856720b21ddc44388a90cda0abc31c8b1320761524331869d0e3d18e61c8863904e9416638488b720a61ce40a6839d17e13fae8218feb1429415e8218a150c760e3c438504395ea410c57490551f81199633288bca0ab18cc57450538e12213445b853320a31a9c331504f875641361c58374a09715ac2a050498e2a159c57f84571f45410e12a838b208520ce4478832a0871c54821856715fe0eac0b58374a08712f431086410e121c54824866d110e1ddc45b86630e721b2c1ce90431599412622584bd0c821c5415782b514ea0ea4154837101760ba425a8acd107a1b2c3b888bf0cc5411e3359045915622b4444504385d20dc2820cf9d110d40fe2268709207540f61c6872ea07722ec3b6884f116e1ddc45485490e3e1a8429550398c8240de3848734a06b0ea453a50338c621662816c23f0551400e31a90029f631b8409483369f47157c2b38aff193705ac2a04b47a04e22da3f3c21d042e16623bac44f15e91cce3ba87e684ab095410b821d19351996450886a895708c41474259845a0ad41474255895606d412a8a7503e2195c399425584aa2c542b782588b5b3e8c301425984aa2c5413f892d0cb207f436d8b070b1616b457f8af5089e1954586870b095606d431e860d076609643a48751162612fc30e85470c0621ec3bb8887115219b4392837b1f6109562d68aff04aa197e2b38af484ab095457a4259846219945a342558956201c398827f0b5a2bfc38581bd036a184430281d9125a113c12c9033160e07f432f858b04aa40b450a50338b5a)) (q (ReplayFast.packedGroup 6 0x1d8e3b18018a1cb027430c50e39d96199c76150e19c9e3cac2c18f32a1bf062c0c3809301713e6e32385a6907f1c2432684b50e763e6c41f50dd87e6107286dc04f00a60a9a864c1f5219143662ef86fca1af1c2c3848bea8a0b015428250d5889612ec25a47018da6145c38050d38c9e191c55b50d18a2e1412867c5650ac62f026cec439087e0fd2689cda11a26129c6ce43538daa0d4c08f8336900b1c1c40248ab8b16192c36690ce8a7314e445550cf83be169a866c2d904f922de38388b68e431c1c39050cb8d9e42f23efc88f0fbd1c8e38387229f7308c47dc50c98baa1b4485d50c783b20abc14750778baa409e3298692916f1c8481388b6907b223c41e4805a0ee2012862c6170939430e17986b8a1831c34118839f06c942fe812880a8fc722e43f150a380ca428c05550bd8caa1d1a85dc6530b6d42e62b78744a16f00fc02184eb09da14342a1858490d7195c16886928dff0d4436a86fe907721ac450883aa16b177c2cb50b38a2e140a858c5470ac63ed2857c6470b491df644c877d00c921164228064a15b050404150ab89e213dc0d447a7914a1e9a449c8ad11261ac2854cc2b061a31aa3bfc77f00c9425e84b87aa8f3b229c3ce50a794320dfc51c50a580ca0294851d05d0ef542863f688590f2d427e0798118a02306b43c3d0110f0d42761d28a92a07f2c8481f8b58a1370b941738acea13322f43fac8a10fe9225645088950d61211e44c88468f1f22943c7509791321eea849c6c90c8e1424283855f08161cec33285a4a10b1dd44055071873e2d6282ec8a70f0d41561d0903f87462a1281ec787114e1ea23bfc77f021622143d048458efa226442247c991321f2281ac0e9010540ae0a48082a03f0b7416d80828a7b1c4c29e4ba982b62ea27dbc2f105de14da743c7110dae19643a3476d8e1a0e8482647398e1e3eda0b5c16b0eda40c20b5c76d15b605ac58a87390c16181c30283ad210a1d1a43ec643097a180c43e84ae959b219441f476d8eda40aa436c0ef01051dbe40b880e8edb1db43b7484f8fee1dd6447886c8edb1db445c88a90eea18cc2a58ae8906f180c743880a8edb1db457f856b0eda20dc57f47778e1a0e8480f476d900a08bc1c0870d0e72181c302876d162a15bc3a58777073a407c566476d8ee2415239cc76d162a213c57f8739161a18b43158ae90ee22c4a39cc76d162a1ce442790348e731db458a864102d62b6c384860b0c0a40f4331873921221b04365839d07462c1c5668a7503ea04a415283df067140f682a876d162a213c57f861b207e40ae3188b12909f18c43b68b13109e28543178760909f1db458a816b15b6213c3ba88a91172201438486090c0e0e04117902b116e0e8456686e1209605341b582e10d7122de45b88050e6b1c2439a86a906c940ae3b690751629213e30385430c12057429f484d9fc622a241bc6090c0e05742a047778c0e18141e58f968eeb1c3430d872507021dbe31a8a148edb181c30283b90ade417229cc8ad10b90956454816d917220da0b5d07502d629d40b68775109e1db445d9091160e196c12a884d0eee22a48498b13047e1dbc38a90710cc614e434e8619205640f212acaf50c9a09543ba884f0eda22ec0b58a75047e1c243b7816d21221ce48388b07073a196c0ca82aca12b0e2c1d450918d92191c331502ba12640ac589477587161dd2838c16b14ea08fc0b686630d9641c4566505190c641423bad091029a424c589870902da059457f87750a8e14ba849c39302b642460b583a914e91cae315872aa0e31c5417483a706f140f6384861b0e3d3a7e220808282d741c4327870902da24b4494906f159a1b2c39d88b70eee22a474f8fa915fe05ac81e8b130726153c7e9503d82d61c2438a903d06f61c943118ae9211b115c2a6853ea07b05ac49689290aa23f4e38a908d06ee14fc17782f11fa53ea60b690710c9e1c248378acd0d961cec45d876d109e3a7c45b8777115240f43508af5089e14bc0a68fa916261c8c38f903b06f618945748a15211f15647efc0b703113ea60b690710c9e1c248378acd0d961cec45d876d109e3a7c57a844f0a5e05341c983ab17e23f7c50a85571f5140f60b690710c9e1c248378acd0d961cec45d876d109e3a7c3ba852a8f6322943d850198f7a3f1680c80649d3f150c38a8fc515fe05ac29f85430e2a182474f903d1625423638a86170a7d3f162a187150a8e15145898ae907263f12845c7bb0fff22643ff506f871641ba844c2230bd5421e1c5815b075121f643e88ad107141c61c590709007216440150678c82419a842c6b506e1420e3208662a103195c34b487f90fe180a3a2c6550e8941fe32b82a4a0fb1b643a2507b8eda22aa83cc4bd0cd940ee385844d0c4640ea83bc77711521c821d4c715047e0ea41ba50758c9a2bd2839c4090929419e385886320ce4142838c3a5159a41be0ad905a87871c5411f83c30cba0dc435a874ca0d318ec834506d8a1a13a2835c239071e41a605b8278a0cf213433187770d3a22a438f506591722132828c70b0a5e14b42fc9050a0c71c2439c506190ba162282fc64d0e713f7e38a8fdea09f19543a54fa99f522ba2826c6cb0e6d218e38388b711761ddc3b688a9109e41323b9c77310c540ae2a3902aa09b14bc29685f10d421c7a74fc5470a962bfc22b8ae89937) (ReplayFast.packedGroup 6 0x34c3bd88130b9938b67168eed0b063b9a8ded1030e4546ee36490030cca220a8dcc231052546de41188bca36b06c40e451b38ab213a28d8c6cb22fd46be3128724a35b04348d5c79d0f5146a6327873aa34f1fbc18051a5841e3f128d1c6bb0e4546861d6838b06e60dd435a86110e8d0efe17483bf06e5467e3c587a0a3373f148cd519d8d861cda8cdc8490a2546660fa833aa32f188c39251958d4e17e4295519385c60c4a8c8c8c11166463e83187370bda463634e871ea3171b0c8bf48b98c9e22e28c4c37f111944e61c49138a30f0bac0fc5185846a09e28c1c235055128f63118a3ca3031354297517f8e3e2d1c39b517d8dba1ae22fec5fd0a55458e35f862522c545ee2de88aaa2f31d548bbc6cf0e9145d6312871ea2e71b343638beca2e30b241f2516f8d961b1c5fd516d8c9e2a928b0c2e30d7e45828b5c6bf22d33ebc8284a3d8c4a28f28b3c6651155459636e85b6909f1b340ef88ab109e0c428b1c3830e4d45862c586cd1129457e43187369f6b19447da515d848a0dd28adc5bd0b6d456635f8722a2af02dc31d8235059209e28aac8110f3e043280cd0190359454e35d90aea2a3185c13c514f843607f28a6c52f1f57113c5e64eab83be3aaa7cacf950a9e3eaa8a5c3ff09cd452636c874ca1fb43f43a6514789763df28a2c1090305450e1db874ca2831e743bc513f8c6a167a89ec457225944ee11782e506d544e611c8370a26f08bc1b5513588620854422c845099144ae36186bb225544ce45d907b0e3d44c62ae872ea23b1b4488e512f8ba2427a896c63b016e126a895cfaf0a5617c42fc871f168e198a894c85d10b641ec7ce91278e3e17b433151258b7a102c2da511d8ba216d42dc86050cb61f9c88e81f6a24714343735121968e1c8288fc1b903ad3f4e0b2838b1fa544760da8598a237152c85784bb209b413445940c78482031c15451199ce2445e73484a71a59445610e81f6a22722cc38f51118ab6139a887c3f9102a0192886c6310e51442e432889aa21316f437344058c6610142cb5107912622ea882c6310b2d440e83d889ca20312dc25750ff845217aa87ec61106e943ee15482ab047a07ea87cc23f06e143c6878852ea1ef18142cb50f59cfe39dc3728e3ea1e71dec3ec82c2a1e340a439350ef842a081c44b50ed8a9a43ae20484e6a0e718cc83950e9859e0b3404150cd8c621ce285cc54d0a75408e2a290228e970edc32e874aa1630b941b650af8a96428e311871ea13f18cc2048596a12740a438f504d8ee61612817c6370aba1ca2811c44d0a554086227852aa03b0b5c16980829fcb113429742c58ef61f641624fcf8c46152c8104fcd84620db27dcc2270bd53ed611688769f3f1c2484945b38e1616ca7cdc035214521f6225887c960b194480e48b98e1240ba456c7071f69229e38390b0914b193c81148a180aa3f9244fc5671f9d22661d08fcc912f162c7cd488f8e261ae2446c70d1f712216024909e9107162c85748818e2242e243fc62f21990966322825890e318ec4384879873e2c1243ac709209916962c585a4839700e40e541cd807207320e4c03903910fe601d83f887f700ec1fd40a9806a02a2052c0350149029e01a80a6815700d405541198092046208dc0490235045e0248116821b00dc08640bf808e02fa060c0470181030e02380c283c7012c0f141e5809607920f0c04b03c1043e01b810e87fb00ec1fe41cf8072073a085c0370215219e3868f9e882301342084413809a104a207c04d081d105602684148e6f1c2439b45a78b16169a0d9c8ad0365219645c88668033221400c481f910a207a3ebc8850fad1f2e44287ca8f1722143c547eb910a1faa3cac8850f2920ae442882a8ecf22643b34829913221d240ec89910391f5644c87d48f5722643d5479f91321e7a40bc89910511fe640b87f88fe3205c3f847e1902e1f8241ac865106921de447887e8f03223c3c04859911e2232411c8a1113d1fbe45087ee902b2054411484b902a21e2417c8151095206e40a882e9027216443b47ed90b2204a3ecc8590fd91f4642c87d88f9b21643e64765914e1d923e1c8a710351ece45387b28ec722943b147c1914a1f42358c8970d61180e44186028f07220430141b38f8206ca3c0c7c3036501963c180648ef71e0403247798ef601923b4c77900c900663b480188ed71dac00c47678ece00623b2c7650031203e407881711861cea82fc70920bd0d96386836486db1c341b6436b8e1a0daa38fc7070e3d1c9e38387268e4b1c1c3924fa18e0e3e8239dc7090e7514be385852e8a671c2c299452b8e1614aa296c70b0a5914c63858530a1bb015486e50cb8e22432a85ec711217941ae31d906a97531c545d4504f8e22413a395c70f0e551d163888744a0fb1c4483e501780aa405a825c71320953fc63888ff083ef014c0fb41f980a607e20fdc05303f507fe02981fe883b015420e47498e221d223a3c7110e8d1d2e388874a8e9b1c443a64f978e223e5a0fec05303f90de638a83788a831c4c2a0453b8e2614ea29fc7130a7d3e563898f94819b013c06640b9807a02e20ebc04103ad0dc638a837086e71c541b943758e2a0dd21bbc71506ed3eee3838fba8e5f1c3c397472d8e1e1cb2394c70f0e51435e38390d6a11b1c4c84650b58c5242d27f9c7551fe5439e12b825119d1))) (q (q (ReplayFast.packedGroup 6 0x72a872c0e7019a4adc872426d8d0209b416f40ab80c6016c90580aaa6a318bc34a534f807620743be800b07f14d363c3900ea69711b48ef5349876a0a8a9a3c28725654d1623084d08fd7181430882748f7b1fac3de534381d20332988c0ed26213fb61138feca68303bc113868d05bd4cfe3468fb8a67b03a4268533b8c4611342a4846ea6731b6485e47538ea61d1299bc44b08dd4cd6822866ca6671b4c2815331886e1072155c00d022d0a8e155861105454cbe32e865915454cb62c5863f07214cae4619062a2730ba41d39138a653074c0e0532787de1ae41778032a1f30ba487c53258ad214ea991c61d24754c8635d869aa63f08c444c531d8ad614ea98dc56d0e914ab607992aca63304ac19353178eae42f298ad05d25e54c4e3148598a623122405c530d810a4c32987c6e50a253f063198fc0a61b0344053530b8c661662978c3ed25e14c2625292f0a60f00ec2148fc4a60b10e404152d3811a4b4a981c03501c24b6e09692daa603206c032427d8cc2133a139c2730c1609f2924c2ed24911bee0a486fb06b10a8620982a107f54bfe2d781faa5fb16bc21d841ca5f74a240eb5213a42606b297cd0cb02194bde24484d0a5eb037423480a6a5e7021c05352f18846103a977c22901054bb608b834910061eba956c12b23d64ab2975c08501a20302974c5df0c521a4a973c0f325c9422e0d6908b06914b9608590cb8f3a1ee40d643238ea6432a18cc32306321ae2971c6db0e914b860dc82f2a5bf006c0108082802b0054006846d2416029a96ec46d014d4b6e0249018a3db01341f6910e812f04cc8f64095812a025c30c52d98952030296bc28d017d4a0610b9280a5ab1eec0d652d3894e0302968c32d20291dfe01b877e88230fb42d18410a59f110c26c52cd88420fb420783f905431f0c413429985320a8430c52cb81da11fc04b80b8a59303d417c810ca58f01f403f85af0bd54b163bd92c390060d1a8d2c0390262012421991a4a58300b406652bf840606c40e652bd845208842cc52bb8a2e13aa8f3c12b23cd4ae6316849ca56f026c14c80cc9fdb03bc7f652b5853a07e401580cca567023405f52b185ee04d408652af82564ab60798116a5570bec8da52a9808200f413d48019f8a1b94400834aa54f0364952c08701494a8e04880cca5431eb408c529f90ee202c1b5529d8f1e02fa909d2130f6d4a6e0968118a533417405242d585aa08a4349520581da481294bc0ed09a14a5616586928e9f1d3c3a25293888a1a34948c0ef09ad0e6e1cd872e82c7058c0b08032a51f19043619036a50b01249428d1aa51b181430582a89093144c4158848a51706f417952898c6a165a942d2851a59140628086b8a50f0ed41f351ef866247ba942c04d1aa213f427b92839ac615e46ae5281836a075a1b8c2ef04860dc288ac5bb222a16d293fc59f0446165a93ec4c3097e2a5a93dc63b04f51bc637886b8a4f30f8c34783e0a4ef1a1c33e8618a4eb0b6434952738d9640da91ed23d113549c636a83368d37448433146998d36181434c526f8e3e40a481047478eaa1d1a881c71f22061b9a936c5690e9949ae45888590cd149a683d8720a4cf112c2575265889e12ba931c75b205d498645e88230dcd497e3b788c3206d442e88585a4a4bb40dc2fd8364a4b71ba4411888aa4b31b742da52578b9e194c34852558caa41f2358c8770d6146de8db9036a4a7174438152518a8e408442a88b30e49493e320861f098619a2926c22f06c942d620490b4a49716f484f52498dbe1ae2923c1b503ed49161ff83f4a39b473445e52438ab248d2920cf9d206d48fe3f08890a47b3e74331523b8d7e0dfc3905239a082198a91bc5a31f1d48d620484eca46722ac0ef886f0ff20c5a918c28d03c148be06981aca45b0be40e4522b82061ae23ccc81b0f3148a611e81f1244f196c152522581e6043224fc6050c1e126224bc49f0c12125a911c2ef04860dda910c10d243f0d1c40187a2a43b10841f6810b23fa0fe290dc5a303c548660e992178c6a166290ac14104360c941ac52138f4e045a908c03501ba1da22d5c5ab0839483e06c8035009203cc3bf467f8c16185c24d46758cfe19d430c490b8cb21d32477c90b11ea0e84477520d8b063e22905c3f9102a1e32904cee3095a34fa903c0ef09b1481624684d8a40703b426b5201822e004c0f051ff8aa2057429e513d8aa644f285cc457217147f640a87a4a3f7199c7c851f9810201e426b51f78df617aa8e9c61d23a524ae370892aa3eb1b7c32d81f50b6d0ce6304861704e90cce19c86b5066547ce0d8805b0f9a07328f8c2eb06b1473e07291ce820b041435c432781e6042a18ec327063a1ae28f7c32b0d7147b607a810aa3d71ea43ce810aa3d3003405351e781e64796085879b0f4e22128f1c7cd0f45477e04291de8f2341743c842698c6a18641348598a35704348d58118a3c309fc06651df8182477c3c847b581f2055408c87ab0f69477e82e80a6a3bb021c05291db82aa1ec43c247359f3a3f8c39a51d98d4a1ab48ebd03723ab3efc1b251d3a08e1c7a8afc5470ac6457a8e8c0e101ae303274fc0431d3d473e04880b8a39b208c37451cb9e5e3c8c2bd8e46a39317b481b51c78d520d928e2c0f9022d470e06a80d31c51470604680c0a37f038406b8d1e9dbf10bc2148ede8b9b) (ReplayFast.packedGroup 6 0xb64835546580a2013c0d051a7a34e22baa31c3a528253aae1d28eaaa8a7174c041453b87420b9c29d853f0abe0534a298736a8c308bc89942d584421fac16a480983be20243fa8310a8bf0df4899545d82425022a21c399288544963349125095d42162df8879210a22aaa1fc629287d516e22284d086ef19041bb5459846250f2a2bc76d0bfa22f42fa8894a8ab1c341179079889641e2a29cfbf06d9514610e81fca7a3077c9e8544f867e3c2a449c7071126225445d88af239151362df85a4a8971b0c84153b78b3e4edc9c345fd8e16198c45e85fd1175512619e83e6a1030b44840544785ca1b0c8ebc3a30c9e08c48eb544587623ec2428c89510a214aaa21c62b0eba1cb2a20c241055950fe2e78692a87b19442258390a8770d3c1f353d7889e4f5aa1cc39505b20f92a1bc2d10545425e84b811aa86b184413c54338c9e4c82a18c6290b2d47268e4871ea85f15aca16c15d1fa950ae3178278a77f162c9df538b87164e2a2d4c6470b5150a61d19412a0b70e2c82d532588ae4c922a9c55326f14d961bf9364a84f08d41649226a56b086495a538da71a4fb4041542584320b7aa11c6db07664c5aa0dc6e1025215ac28353bb85d64eea936d41b24d950860ae941ca8370574a0d52a98c2e116c22e92a90065506e307941a8ad315a492a541f8db21ae2a0ec56b0a79506e2b48540a4db1b6493654198c9e4482a0bc8b3214550560ef85a88bfb225424185fca827193c81b54119f3a4a3aa07c6df21755036320861d2241490692088a88e5f0b84397837b06c9135626a9020a817202445e925ca3b317fc8ec429581760a52a04c1a9034a501e04c80cca6cb4d9444640a9810a0344054540582ae041a9bac65726e94ff62c5844f277d4ee61178fbd277115b62b693fca80715bc3a454018b9e1a527d1c6d90ade3e8a9ffc56d21714ff61e58f96a7f70f2c2b78f969dcb160477253f983421d0c0d151ad81e604ac8d653f7a726445219dc1d705d60cea9fad14313f10eee1c983baa7e74eac24e53f18cb216d27f3cfe7266d006600c8118a2871b6432e9142a7df15bc3a651438ade450a9f6c0430082167a9f5c6d90a054fa61e28ba8a7cf0f2c094856f03514f96419846ea7c7162c324844f10ed4f860938106a7bf173c8fa4fd79fae16629eec3f725f54f6e36885b4a7b3112c43b53d78ca221da9eac05300aa16ea3ebc61704ed1ece0f087d70f59054e3d9815284b3077c12c53d3836a07e29e8c63f0b7e1b142d3459b8c6a166a9e7c4c501b219b42fc8474a79b00ec01a8478a35b46b408b410d81ea04329e5c5bf0d8a1ba29e4c6330b35430e017803121854f1e25e9336a78b047c0a550c78dbe431a9e1c0c901e119fe05b867f20d1006600c87aca783162c3248876a77f19241c853bd829a06929ddc2ed00654ee60a6836aa76f4a0417590588b731b7c2dc53b590164ece8128859051e19ac0ec915aa763196436b85b6a75f18d40e98274a75b02bc0c453ab8c12185c13d53a9808200f413943c98cba0f247cb53a783b216da231c4630cd94e9605a8496a7471b7485d53a181d602e283cc62710ed0fc61f8845e8927190c83c423f847e0dd2240c481092618629cfc8590cd94e760e18302a73718143078494a733191433550f98da216da86fc18b01d6437a1ddc3bb21f14e5e2de9395838616629c9c055083600ca885d10b0dd121964328886a44f07d491351998dbe46629c8c051009e06a29c7d27f0bd6165a9c6d387010211049c647e78fce07e29c6c1d70b314e2e0ad8372a713125c24d80430a6d4e1e2cf927f03ad4e1611f83c106f14e0e1c88886a7030b649bfc62f0d2d431e3298695218e42ea19ac1f50dbe47d419a85bd067a1ba29bec5bd0cd54dee2fd9036838307cc0e0537988ae02dc31d849ca6ef4734947529f8e1a4a7a9b1c8a90bf64d8a9bac2350c5e1862878c44d0a9243c292dd25b0cd54dce3f088b4a243448481b5371a47621348c4524d85ca0df4926536f867e1b1c3744f9f8b163e7a2d9c44d0b653e963848fa486ef18741bb51ed884247b2928c56124a1488609a922090fb187c43e51338d9644ca9a5c0d126954c863619320a41f04b4907536d827248ba919c6cd24654dae21e84d0a3b317d48ec4fb785ce3eda939c64124e509b6113826ca59304d496452d381ae4b4a96cc0d725b110462168410a6d304c408c52ab84064aaa95ac0e725690b5631782d4a6b304cc08551df81a2477a90dc209243548b6106922ca3ef08a48fb41b38b1e06ca3c0c58f0f010e6e319839aa67f1b5c9ac52ff888a4cfa37dc2290df54a7610e92fea36b080c8da45ab887616aa92bc62924ad470e06b91c2a37f038c8df50ef8d9243ba51ec61d1479455e1ca9156912f1b2444b488582562212441c6c91105220636c888090f31c3443c47e981aa0b0c94e87e8a48f085c9235285808e4a12951c0e52545242e36b890aa26318dc898525f886e437280bc435202d44ce1d0925f0eed3ede11783a106c93e962c58fa520050dde899927282bf14dc7db815f06ed0e6e2ae839aa6cf0b2c8c253658ede22d439147538d9e1d4a9b1cfe306c94d862f08404a6bf14bc26a873aa6bb17b42f991d68dff177c3af86fea6b71b7c2dd53598ade242a815c22520554d5e10f81d6a6ab1f0c43953538dba16e295bc2090362)) (q (ReplayFast.packedGroup 6 0x120c811837714ee2bac98f80b70ecf15644524377a2ae2baa00cc2c51f920e8436382e7123a26341bb88bf117a20f43fa882300322e94558864f16020cfc9b783110b7a07640ef8bdd26a6433c5e0840b036712ec93340198d8e3f24162898d06ee22ec7de88bd10461fd43f7876b048e0e84173870d0ac64d7ca2b8151029e136c53882e70d8e0e849ee82c51f9229dc497823123ae00641c3834110221f243b381cf036526361628fc91312502c7e483a10e620b9c0eec8bd0fea26320d9c1dd036529c6363833f26de0c4c18886eb0262046410487af0f521e7408594a10605263616486c70dc60ed4a37876107c91dae48e82c51f921b1c17385430c6a1dac4c68377117a2c0441186c7067e4dbc2de8599038622524c6cfc9058a24743b586350a86502c36382e7046a0b2413a8b0103860cfc44a88bd1313433c3b648958fde208c538476b8a86091c1628fc928161b1c173870d0ac615143b6898d131222f43f7882323922a7498f814d02a2053c29288950b1a163c0c3876b02121f34575833f26de0c0c10781caa39318d43638235059209d457581c3067e29c6a4f8302923b156448e86c71f920b148ab837711763ef405b940b14e22ac4452931e94e30b9c36383a12816158c452935e923b1b1c7e482c522ae0ddc45e854310461b1ca6843778eda518c2b18ab0858b0ddc2a882e707421b1c35d82c5294a0dfca608a7112394316329940094e315641bbc2c5294a0dfca6086bb07421b1c1bb8a0d0c46152c8bf8565141d2476506937b142117be2a3854b14750dde1ad830706ee1c4c84690b91f8243b40b092e1200d0dde16294a506fe530435d83a10d8e28442a3853d29a10b16a52837f0d76502c1d086c705ce0b142a183770c4642bc8bf88af115215943fa8f9d28c65264a378a7086ef0b142a883768a7b227444d907b1f3a47221bbc2e707421b1c35d82c50a8617bc1bb94a506fe502c2ac8ae315ce247448b891b22be05440a7856309b605343b688bf117a1dd43fa882328de29bc00c833d0a7a16f42e788ab15c914f631a93ed0b32165c0ea840709be13940c180b30106149e090814a858b52941bf86bb07421b1c17382c50c46149c2a590af22fe22a42af85651f3a3f8c81b85fb06da053429e8aee858b0b141bb94a506fe502c363871d0c6a2b9c48e82d91fbe29bc118931f0a76053419c81d3255204440c34fdf85b218d49f68713046a4dd413a845d08b6074c019811129951c762049378858b52941bf86bb07421b1c86285f30bda1c7481b88bd1046534457182e707421b1c35d85ef09b6158c44c8151206e22f43fa93dd104603ec0a6863506ee52941bf94c128163f7c573891705b200641a18341031202cc57082c515ca194c2e7943f26a2165c21a84d08f7b1ef40d654d1a13e10242de912309cd3f7e7ef8ae728de29ba862c377294a0dfc35d940b07421b1c9bb863515fa2b8c16c80b70812431483454cf8aca2e4a452c14d03110b163b688bf0eea40941d086c703be22ac2e088a5051e02f4162546f85b20ed4a53946f07c153362a8853ca6ef158c2a3917e86ef1b1c1d086bb06ee4a3c45d8fbd117e21642a585470a861b8c3988fc90cc21d8430e8641294a0dfca05870d299e05341b0937715c614fc2678ae1089212fca6654cf8c8219841d082e7263e0db4115863527da533c571891d14de0b242678ae104ea12fc0e986691c0a16f40b184010b2d533e8ab840926f229ca9bbd09f0b7a4ddaa66ccb510ed4f760258049062d11ce25e866908e616f49ee54cb82ba061a9ecc62327b1532695e8358a98f16f42db54c58742521c81b537b8c46149e2a4917f214617bc29388a91f3a3f8c9bd54c3846252f4224853aa9830e04a5254bf8c1e1272a5ec70d0c9e08c443b4fc9a8163f22a5dc511203152e635e936e80331b1c18883130dd607740988018a96f1aac29494b58e1a08bc3108876a967130c57054b18aca417a26ad4950ace13529afc36d0bf618049af54af9496493457b54a9846a09d2a05d4af06f60e8417386c72816208c3fa87ef294a0e64a54833f0d7a4dbc18082ff06260c4410494a10f464c62a50c1b1294152be1bd94a5073208bc7db91330ede1934461876d0ac62f04a56c551284152ae219877ca9530e5450b54a7846a195c16582a4854f195c15354a58d8e1aec3bb54a38ac6408aa50c7cd0395527e375906d821241b27d9c5651f65527694790370c9a2f3aa4dc565097e1612a4cd28f206e525e3268af2a91f08bca4754958c9a159c39d54878c9e521aa49c3b503491dde17383a126ba1c843bb9472a92308d4153548f8c8244caa46c6090c1e1a4a2dbc6dd0cb616daa45c07900ee0d62a44c6dd0832140aa43c64d15514dee9bd836ca90b0fa480a83e2a907175c36e8653290310642da547f867a0fa29bbd28f117e216432093770cd60cf415783e8a8fb068c0d283b5254551be19e946ea63f193c98f547b881612baa3cc1590196069aa3bc157024a0692a3ac6150551517603b945ca3270cfc8c95473a6ba44823bbc8a90bf63f8c3bb54718462490292cc65b24b14e9e36e93a6a87f194c36e85cf0b6949061b2884d0e4d224e329943e8bdf224c2f785f524821c7aa37c1d9062115a63ab8568a8db4e4c2dd4fa386ea18447d1546b8c3a1c7aa34c2252009519e03b82dea0d7) (q (ReplayFast.packedGroup 6 0x418aa54ca8307422a428e3d0630e6e17ec8e3549d8d961ceaa4dc62f0fd61a5aa15c56720bd4c6e461905e898b0ae4262866ca5f33fac5e652ef8c82418a7f8cff1157549b607a813325f147361dc931aa3231b2c3bb46818d021862889c65705a21a52888c6c50c3a16fc88150ed88864a42849c64d0ace198a83ec6c3239a512a5c2c6430c8a2aaa5c1c6d30e05154e1ff855297030e5416c906896ff0b64a154b75a1e6084410986e896d7188c2a286a70d3a424c811475b8eb643325afc5452076464439b88550d4e528a58ec5390b1128c6431905122be418c42a869d0bda444a4b5c4a71bc925a624484ee9093111497747598c3e44123a7c13920310c8e1dc83228e8b0f2c97145558d86198a0a9c745170615540a98b848aab15bc4b541538e9e2e043a28b8316d641f42aa8b7502a62d7c26ec3992261054e2b286c30cc622ec241844f11821dcc45f883d0a8a12ec86a94a31f6614bc25784db09ba143c046841302a6209a2aac7450aaa2e0a3a7cb6b0e8a2e0c369874f170a41f428b896916ea1d6458e81290a12405c88847598ab6159436586631176120c22786e31462408426d884916fe1ca631587590e5121264608773117e20f42b284bf293612bc2c48425082604ec4244a318a8a28c23a7c56f0e9d25a628b86d30ad6153c281901709cd1d165b5896916be1d145c2926d1702527487688a920ca3e7444f8b75293f15ac85c50ed8a2e52a431c90ed16e95276a4e8547293d52a638f861d216a2dfa936c745170a41f45b585650d86198c45e882312d22d7c35d92638ab253424b4d263170a1d162b786d912d21d5c3a2526396d64124a568b74a1b31b4c28b875f21b132b63158738951b18ac3ae87389463498c5af496b8db21d3e3a789698ade0ee45b59143151a2dfc83e896b12d212fc5188b5f099e187c22594a91706152c9368b750ac232b4418885b110e4cec78785890b0a124c334842d01b604ec1099018a95315bc36c87510e9132b60b6870b0ac23d2465684b505160e42518d4a90c421874518839b170552a62b786d90e921d445c1856f16d612fc8bc8b8120fa1aeca5488b110b2492c33454a98e3e151c85c8b74a94b145c28354a18d421c7aa4ec5430a8e50745ba507da0fa2dfc3208645170a450c546507d8c7a5274546864f170a15bc3ab907ca93f05745ba549da2862e143268b6a852f08640dd829703ed48063d587d524010e3e04280be82bf18ec11c838f10e202dc20481d302be1272a0bc855282d5266215842f267551be42c880a9faf18a444985cf1fad518e1c091ab0e41515e079877ea8a7113443b53fd8e164ff29a3c0d5268d431631490c4a84f0ebca1345a98d9216a2a01c6d928054e2e1d5938a83830bac0e051f7888e47da993c055264d502e16494a8a80311342a28474a7e318b434953dd8b9e427a13bc62d0cae02dc165823504ee125c2c99350a79f04cc3bf5395a812039c0d4480985ce20245384837846220dc5385171872a45c29bdc6290b9e16d636e86530d261a442da82dd083213429bcc6d727e14dd60a6818285ab0b6416a536f86fa29a2827c757209d4d7e06f93cea67f190c5eb53378c624fb2954c3b924d94a5603b84d09fcf112c7f3526789764cda8e4c85922090ce61ca81d3067146f642e8584a357213453851058c8612fc33450db8c7e19a2860c39f14f13f7e1dc933e9f930fdc2de91049f5b1b641dc94029f4b46f43754a7185ce43024c6c0f32355262611883648927187c24945558aaa5082497c2cb26a10b162de84b726a103ee3178657252900667e482c5295a262400c892f05ce0e8445d8fbd01f608bc1b6814d249a22fc3ba82c51f92502c2ac8409213e18cc53b8931126a49fc2de88ab030e06245848113016a514a497c019074222ec7de80fb249a0b147e4940b060e1564204909f126224d427684e70df6111c1da811321d20f8200cc3a111763ef407d924d058a3f2400c8aea914b1aac811401985ce0e8445d8fbd01f608bc1b694ad058a3f24371870d219e229400c86271176120c45f883d0c9a11cc25d844b1f4a1aac2579023081650fc5ee40199f920b141d088bb1f7a0064a5748a5a19e08bc45d8483117e1cc43868761099e22945e08bcf20461904a5b491d83b2531a07dc019058a3f2445e882301f6427c2de94b9142d03ee00c82c51f9252b452a856305ce1b1c1d088bd0fea22ec7de848310461fbc520854520464d7c35080fb14e2285a452c473097632d244ac4c30c3e19b23b5c6410cd11c7606c90188a77187c52044738c9a41e21bbc4bf176107762b28fac80331b1c7e482c500320e84a0581dd0d7a0ddc34f85510e3a531445f863514ee24d45758231298614ec30f8b0f05b20ce4a6581d302224aa21bbc635046a0b241bb827504f224d457b81d503a6028c2a8864d08963f7c81b8b0f117e187c419885908e507761628fc90d8e0774a62801903ba18d43b582c51f92154453b931f029a50723b5c8bd10461b1c173833f26de16f49ca876a83bb006438982c51f92502c1d086c705ce08d416481dd0c6a09d40e98895117a40dc3b6949d0c7a157c9ba90db25520ed4a3b4895859208d431a827503860cfc363876b8aa222520eec2c51f92502c1d087310d8e0b9c57b864d03ba40da00cc2c51f92502c00c86a10d7a2c042b1876d1176) (ReplayFast.packedGroup 6 0x4aea9c2c0411f81490630e8724a16f130c85b50f18c4643c24e3c62524810e3e04280d12a4e0e3a4cdd3850106271c4cd93850106010402194251575271e9c280830abe0f244db8561295a271a4cdc5630aca266aa12c6090b3d448e89184eaa70b0154028855f0dc2142a983c0e728494b260b382f127094b06074843725821072916d22d23c64b22879c667086243ca409c0d7260d1f360d8805d00b61f443e6881303ca4afc19f85caaa7f0fb420747b38f66045a8a6d05d0f3a4534053553d81b2467e04b919f25e554ee2118fc4aa730a7c9515315a62a1de2a9bd2a30592473aa9ac0f50efd54ce1148e9eaa630c2c956552f8d12135aa96c22920092636095898ca8af04aca2b47978fa21e5aa95c3810e4d54a617d8ad595aa2bdc1c08a0eaa4f1e44052552580a2015428445ef8bde2902909c12d01f2484a9b7c7a726dd548e80892a68fd30a243f4552183361422a8fc08701b60292a8ec0850149546e068838eaa33081c18681e0857f037c3de82bea133426418b5517867e28d2920c22f248154560699513aa1a02faa87c0d3256654363c7936f8f6e06b2853d0a717224dbc58b54fb92b627440ef890ca183430456f50a7a14e0e0c1c08adea9f308740fc54818c46152c39253d58a1a13aa98bc54517d54c162a3854b174d4be631f864317954986172837f05fd45360069358868b0d143bc5147875e0f9a888c2e30621442622184d6a1a3175ca4050cd8c1618443495035826606b2819c5070a12157c20585a8a053110c81a46658c3a3faa2d4d0910cca16a27f8d1df05213f6e2b290909f8f39ec7bf857b1f193eae73d8f870b063dfa7caceeb1d2e094c68343bd82b60ef27b6c5810afe3dea1dec3bd05d204a49c2806f003603340d04d5fa34e1c9a67dc5170df933ce9dd8fd897f7188c35d85bf24d6428a4b7cf7d1abe129c7b6485b9ab612b47b4454f9f023dc42538d6289e713cc679897a89e725bc4ba84dd12de25d4279895f0a9e15147ca89668a9f257c4b7897509e614342a7896717f6216c4b24bfb9f6625922a7c95f09e6019c036854f12ca13442b2914692df13cc02a8053009e01442868bfb12ce33cc4bd850b0dba1b4c370815312e2250435d90b912be152c7e79111073a0e944b7943711ed33ce2798cea97f72fec2b0896497f725945fd895f0a8e13cc02a80510a1a216c2c284bf12de33ac4bd8639287e054c84886c9117a208c868909f221225c2675c6d9169d216e02a805110ba216c2418f9d113e25ec36c850a97f714344b28bf98ac212ec5f6c54717c246f2279c4f312c92f86241907b20461a84a7f44f38a2e157c286897109e643344ba86bb2236257c84f85bd17c21b9c44d8f9d0aaa15bc4bd4be18d861b144bd86d702a513ce4b884f30d7a2452279c4f312e2157c2868be112ea446c4af909f0b7a2fb44bd86c324c215525f6c06b00da1b5c3a193170bd52f865f0875112f52f864b8855f004a01ac28686c30aaa22f441186e70b7a40cc7ed81d68aab19342aa46d78cb21b5c9ea4bcd8baa4f6a5d7cacd095d2e1e6758cfb19e60c7c10d81f6969f014402a850a934f269c4d18032961b1b8417586b8957705748254a5f8aee39424eac6d5111d274e02a93048787522c1f043a9875252b45f043ad8976152c7bf43a98752156c7e383a9875215845e643a997f2151c58683a914be0eb45fd876107862e1c1bf950f073a0e8ca8643c393aa274c5a794f920762ebc2ac815e875b0eb41bf93e9170d0eb61ca854707862e1c11c83ad06ea05347d590290a5d0f0e1ca854729f622a42b78f3522862aec1188bed0c4615645d743a9961a2fe42a3862525f2151c8b188a90c4a0ea45c3822f17d90ea6a898abb076e151c8b18ff1115241941c583a907861cf48a655138a8e458c45883830c4a08b45e695118e16494435593d697db0ee45f64ff18db23fc25f6c56f12162fb49fe8bccaa1f2feca7c8b4729f54be697c8bfaaa1b45c455d550b8ab2062a147c64b051d54261c0822f0746541e32788b6aa0b41943559020a05340a4a7d5503844a0b7aa80c22529160b7aa7fc549214553f60ec8332a9f71c8c35f8b0c969f421c55d83a520de2d3aa7cd05f179945360a6865d0e9a157c0b28be10a8e453244bd0030cca225a8eac6a30e412026364873a8d9b1b344044805876a45c223cc80506d511c623c85f108e122de45b94f90d464752a7cd0370d3a22daa7bc3a124e553d63a890cca9e71874390525d8d964972a78c5490e4d42fe20081d7270e167430486290bd610ec1fa428f873e29c40ef90bf051d0de6114835884870bbc1218378a9df1004276452d8a5e14b42fc86a70e7546860ad91a0a9db10049c3547387562ea29b1c6af0d4e0e8c4078fcca6bb4d74a3993630e413f562b58fd4a9d715ec7a254e9909a2622a73d04522094fce31d93f2a9cb0b6434c51158ca644529b3c62f26cd51663869458a4eb18bc93a46918d221a4c07784d0a9c7185c24a54e1860e491a64bc3b312152286a0d8c9708722282a69d4d302a5537e598801916d153765bd80191685536e2b18b68a9b3098c06d825ea9af535c2c480df01b20982a6bc0e301ba0982961d2c30f5d53565b880191671534e00c8b4aa98f2d4400c8b889667006459954c587a61a62a61c3b507c153065a390628eef0e043bb54af8746))))) (q (q (q (ReplayFast.packedGroup 6 0x4cdc140898b220a222c444882320f652e47dd932311ae250a140c01f0d7a01c403780752a860e2426b9337007a010c24b849f03f24414445882329724fec4a941f98a86539c38f407180de01d4aa1838909ae1d5400d801f266e00f402189af134625f44d486bf0c3a125c24f85430e3e22bc411803f29724fec4a3403f8b7a257200dc01f2a864cdc03880410086006c4d788fb13461afc3118645098642bc0fc88b111b2216401f866883f301c400d88fb2a86268c3229337135e188c00f86bf0e0e01bc03a846109a600f40218073048e08b41c182b505be33bc76e8c6f08da11941b7401b803601c4aa189010c86007c99b8905097a553446686230e0e112c037807508c2134c0208fbb1162152c419885908ea19b4124825318b621da01fc5bd0b35006e0fc84bb00de550c038807305020b7c03a846109a6006c066801f007a00fc15a831f04a612cc664403f8c4e08b4037954300e201cc14082df0ca2112c03a846109a6007c99b803f008231c46c28e8318de0bf417d85ad20f22224458866d0e42275a0fcc2812a864cdc46e81f911c912ce038803f007a00740208cd319ce33bc17c8289050e2e1a140c4bb2a860a0400f806f00ea1184269801b00e2033401f831f0966356c68882fb05f235141ed8d4089670a0418f9543266e275c311801f0d7e1c1c037807508c2134c259828905161f5ca1e88a9215d1f5e00f803f183632d463782fb07ba321a259d543266e275c3118389003e4dc49f4896c863f550c99b89d70c46007c35f87070ca201bc03a846109a60e2400d8071019a00f4020804318b63a3c6978ce708da428c45888a927b25164145896d078a3a2a140c06f00ea550c23084d30712006c03880cd008212f41408c5b18ba34bc18f83b91d150c7e30f82890516124ca1e88868503006c0378071019a007c01f803d00820a046888da3063e09cc6c683df05ea362218fc3d107ba36541448d848503007c17d82f905020e5477b4281803e0bec01e8041072a09cc1ef8f2a83f312f430f806f00ea550c23084d3003e00fc02080430e0e1afc0fc87210e3e0a042368e8f05f63662140c03f007a010466982fb19cd07e625e861f0ca2112c03780752a8611842698389003601c4066801f003a01cc45888a9107a216433686690b7a0c7c2598c11081650f49bc828103f234e218fc4bd0c3e01c401f801d008201cc1448283050e50f46328c991836316c0fb831f05f231ea1c4c01f2a864cdc1c4807100de01d448489f113ba26dc32286bf0c3a135c25f87d7132642bc45888590cda0ad4aa688e88faf4cdc1c489f10c3a01c44848645007a010402184970a8651ac45888590cda0abc15a88e90c761f5a48fc6bf28d524666c382fb1db1243e35a938a91db0e7c9b847478d9e1d1a00fc389127224643aa89292a86249c03888ed00de007400f807300ea135c48f84bf0ade3f7c0fc8925083a17ac2df892b1d82077c487491987123eb449c47e39db233c412d8e84851f08c414743bd8c8a4ed21c4d3372a8601c403780730712553416f4389877a550c4eb913907120ad448c88e487130ef4aa189d722721f8c4f18389110e3e74829928f12a60e8caa7438987120ef4aa189d72272193c8eb4389877a550c4eb861f0c42262c47293a9071224c44b951d78cd616f44ae898b092626ba3f1c3bd2a86275c89c864f0fc6221c020804327da167430d937c8fc70ef489c864f1f3a1f8c82989532a9e0d4409483b1074653f4255518985ca475a498c6c306f644e41de91d705ca24c289cc071077a4cdc482495d8082010c9e4494f86fe23e23ebc7d7093124661ca93a8871300f40208239071249ea47cc3a32a0d0ef64a78071007e010c89c891911523e749c288f920a6250c95d8985251e0e8c1de895c923344e4aa28543129e51ac35f8559123144e6a939139116255548575139929e130c02180410c82187442c89570cd1253eaa189270d7e01c44809139215e22a47ce8fe3231225b4038890120a641bc4a755598d861baa5e6c6531799260e7e08982aa0f08c4a8348b7870222daaaac6bb0d7e24a289cd5432aa9235e4ae913911ad46261d19188aaaf420c5a3946aaaab4e144c1555382520cca3bbc6cb0eed5546320866aaa9f41bc4b9554d8082010c89f5425875e0a92038c043284a01c2aa5c5d10b39515e0249456a707182c9c351238c82187434d499b867e0b8c17f48dfa16e2d1c8a9424d8d4e420a038c99b270a01c4398870900de00f4020804300ea448c4c293370b3e550c3b0861b0c6a0ea426c824d11bd448e03886c313364e14398806f007a01040218075266e167caa187612a8a186c31a84d90a86448c4c588d713061aec8ba864123a622bc45482af10463e747ca86e70aee512a891c709007a0104021954b2246275c126c6410986341c74b8f5b196a19a4232824d2705448e361803f00861aec8a988af1046448aaa5c8e511ba454c32084c324d555262b1944aaa8f010c020859ca16f15942aa49e98aca193434d40718082450c0388fc1132501c699b914300e224e24cdc0410086255e2de859c80e3450caa189dd2a4e27a44f886bb00e201bc020804300e601d4aa3946b115e22cc41187730b3a16f4a5c8957133642daaa3c03f0086150c2765545807e010c27655438082010caa0c6290b3d549e0219425807e) (ReplayFast.packedGroup 6 0x3f26508838115ad325e2e79430972f04b40d64af1846e4ca24a3d0c107420e945364285850a4b52492c0f32561214606892a488c7187c42c846310ed202606e92f28f671b0c2b186628e5f0dfc4a345f981c21bac3738925226917d62fc85f510a11cb697a846924151ca62b183930e6e418c42a91948c6f084c879400f840a48043c980bf001a003c3d943bb874646a21c9c56311821cdc2b188c120c61b2c2b188c1233a4bbc3948393075218c43988a59192e20342fd864d0e5a20242a286d1179e2cd45cb870f077618dc5b6872f0d712026396864d0d96158c460919d25de1ca41c983a90c621cc452c8c97166a47d40fa8129078e0ccc37b8f548e5b158c46092ef0e520e4c326916c8e53230445985630a8e463a315c43726790e4e460856320c61ca431583931182158c326887515e11ca639483930ac62304318887516951ca62b188c120be18ac1c98563118218c45e490c9101118ae1c985631182467431590630c9a2f4a315c5631182467445985471f910e4e3ae8563118220348ce8c970c561cb41bd91c720be1ca41c98b6e992f156c2b188c1233a325c2a188b31f9140069ee937a9f93417c39b90630d3a17b438f8bd2992f150c2b188c125de22cc64b8fc920be1cdc831869d0bda1c7c5788bce9f93158c4608874992f158c46090630a86230445985630bda325c8c68736992f158c46086310c9a2f22578d48721922ce24c5c3b107c52026a4390628dbf1b2c5a546318c8e2022298c13d25890e5e2af8397192e157c1cb856128460ecc971917920021d445e38bc51792187483781290a8e1aec38f8af102a622a4172837f046214c21cbc5610ac60e5c5e545319fc64ef41b5439b842e4f4a1cbd01d0ac2158c2af812913761b7c13f83b128ba0e5c5e8898b03da31c404181a901d243121cbc12920de2dcc1d893bd04620e5c5ce85310c6218743108bd707362932298caf906fe14c2318d06f16e62be4172836b0ede22d491d853189ba2f5a1cbc27f130a198457c83b120de2dcc11884610a8a130c30f84cf072e293415a853117ae4cd491d453195f241bc5b98a4d06fa11341d8870b0c620fdc237883107220e6464343978cc21184267861f098611342a2870b20520e5c81588530a6216b41c8888910623f22298c6ab193214c4643502b8c3e20cc42c8fc988de3f2433450298cc21184267861f09862f5c91d837f11623fbc1ca8c86a04f411491d453186ba14c204ac095017107b60f685d9281d407e22284d8a03b15842b18bcb0ac2158c4dd8aab08370f1c0948f9903ea196c8cc841b1b12032ca205001a65e3e5a0f0c9930f2e07827fdc2b527313fbe38594529fdb03bc949840509ad3f4e05b93ab22593e8e186921288ef188c23b44d3887a134a76ec0eb05bd213e171884e88ef00d401d844d0a9211da747c3b107c13a2e18691ac9d0f4aac17d87cb0f4226ba6f0c2f72441006e00d902893a7006c4e94cf3803633ca0afc01b02bd377600d93f69b2b006ca364d8980364eea6a0c01b272534e600d90de9a5f006c8154d1180364c9a67dc01b1fa5058e00d816299cf006c7f64cd3803643a263dc01b203931c600d901e8a6f006c29b4c6f80364002632c01b1ff500ce00d80328107006c0414c5d825e257262dccf904a63a2222fd4a9074a0e8c58f409f813e117a60dc711283d0f160ad83c51f4530462f985fb29821c7a436c01b088621b25c3c12f022d0f0e07383c2970b187c9af4957809a255a142c30f05092d7e06c914c803f0b9400f49f18ac62d7a17ec4bd05f9204e023881293c71afc93049dd8c4a54aa4ebc2cf278526de3279362914315ac45046cd873e1b324d7c12b244926a607a92b093471084a9f429d853a4c1a4c9c0d32565262e32990d0930b19045c2498385da4f82318c631276d25f638393d888e71c2423949738d7e4d924b6c70b27ad257601d91ec8083187c9e3401188d24d3c3c480a7000a0044020495781c254ea4a9c469063d103e09580f3081e4a824a3d07b1f7a0b9491d85f306c9250e16494c29273145c274493181e604ac90e492b92924c7c47e492980aa014428b89278da61422492c13b02721baa484cddd094e3782482c053009e01441d7833307be0a8a480c57d1cdd23ee0d8922c850b0a14102920091d30234069879b0f1e1ec48e0856102a9239600d93bb20b123762ec902691b3095ca8f48d780363fba424c01b109120ae01a93148f2b33d468786e51a11103e3ca882b0182004420748cd87da10841fd483b843606f4179909503ed1f5e06c80e11a0d1d1e36a87028b4b1b4c85944b38dc204a4284449f80f601e42f544658b4a20ec25743898666461c19b436f8d861b245ed431f81b24bca17ec44b0c8612ba140c289050e3ada13dc6d319f507e6310822d056a097a061c211026a54d203ac171034101ce31485df0b3101c600d8051215901be06b84a70185010e18592ae808300ec2348429221d00fe302861104f500f6538884d1f41007611695108037551c00d8389007a3a1caa1801d008601cc03a85eb2a9a1d1c3029386807b0ee41c4401f8d7e0dfca38401b8036550c020898300e201bc03a95430712135c3aa801b003e4cdc01e80430502278c4c286bf0c3a125c01f81f88503010402182fd12ae0a0217ec01b266e010430e8fc113150a06038801b003e)) (q (ReplayFast.packedGroup 6 0x4438785790af60b1c4cc8ca68e1f004412b8caf183e160c2c08cb909c232f2008c25700221c3c6578583197213dc61480f302664792387c1330af215ec65384f7184e4dec280c0f323d5095e0088c49189e14042b98c4d09c2305c27b91e7184500460088257058e31242b98c4c858f15ec2ba8caa84af3374359850b02862d3c670879104ae312465082c70e26300c60387d90e1e31f437c83df18e6081490a8c668e1f1c443878211042a31cc6188cb2980f033c06f80d901a6020c6398c0718260b349514c03826626662708c1c8fb3013480c4713806e00d460e817d180d0b1e21084df1939095e66e86b30e261c44008850b02862d3c67087910e2a15ec62284a513320b1c61a8c090fb230ec09a8c1704ae05fc0b98c41187e30b41ae94db16e51f66388860d0c0e1c3c37c83df0ec230e434a83d50cc2137c1148c411886020c97892cd08d220b460187d901ca0b0c1448c0c986b050c388870f18a21d8463884df187208141058211186e30d464f8c3a98a31bd437c8c51042a30ea604c4a50af63022163c7150e1e033c8e880dd01c6020c6018c39043e05f40c092a3186a305c61f82c72a513026211804d0ed2209497884df1885266638987111332158c4da401199ba1e44388870f189e32bc651858101c201342118cbd00220f7c63f81391862330410a9019006e00d460f817d181130c634586f50ec100466578ca30846013438886b30e1e31d46188c7f0df21d8427084df183e142c0998011040a082c6348c5f193f0c948594c319946108c02682110272004607084e109be307c64f9535002230c40bb8c0899c3145466ec6b30a05330e2b185651897537c5df48d987420e8c53f4791996e31542bd8cc28e5b342c7ae8e09010e0fb4396425784ae1e4427b818f0332399c6f98d2b094e4b4c3c9881725e2138c72f479184ae15cc46c84f71cca15cc46c8257031e06646f88d2925a61e4c40b84a525e21e4246cc4e104ad1e462718e5c8a03313c2bb8c4a84af35d40be85010aee39dc1eb82568a03095c1eb8e7c84af066425b8d7502e605fc12b85771a4e38ac6708def239612a446c879125d5095e66e8d75237e05cc12b817f01fa0cb473a8ce3189e38bc6f98d2b1c9610bc709804711b21e243c2877d0f1e04f49698e671c7620ec2804d75a76e39cc2bb8e7884af095c9db8d750aee05fc7394d7582fe39e212bc4b71aea15dc6718e231c5e392c12b8d2a9aeb349c71591cb19c2388412bc28704ae0e3a66ecea9006a00ec6ba8d7b19ba138c670817d1ce5337672e817d19b935ee01d85731af6067472f4d7b9aea138c0ce93b69aeb3aa401b8d791aea35ec2b98d7c9aeb00ec01b84df1ae93aa601b85770afa35f401a8ea9033a338a754c19d02fa39e26bec19d1af93a8613593a09d3b3a8474e8213040a3aa274ecea11d3a08247674ea1840e08541088ea09c2715dc2c1819d1cfa384c1ea91fc9c270cb470983d51c75384e10682111c2638bc80ac1b5202947f671d82071c451fb68fe88cc8f47064428141f7843207da086c10d06ba1e8c3f68384a7ef04ac18592c3008545768ae8032a7db1b7428452bda57a0f849ab82270b3146062b191810f654f8619f81df23c54f661a1831302621baa9ebc40b24c9003e143800e881f12b420753d3a7a64f5c685846719fd4f5e234846b1eb94f4e7ad8d0708da3dfa873cd3f094e3b8a62dc54f095212946a847e38fc6439c62d50d1846243421ffc3ff00654f26312822d0e0e113c32893c910ee214c45890210d4245d29e4c6ab0d3e49ba12ac4bf0c86113c2a384af04aa51aa9e3c43b202e4e3a456c4010b3911ce2b2864d0c460e0411788ad0e4a1a9423988b0a3ab0e04117862523aa0d928c6d18d216d3f3e35f8fcea77708d431a8618916f08bc45b525d9fc63e7417383a124b94ede2b9857d1ce94ed63129508a75708bc1c09132a2cf459c82953a98a2a13aa9cfc70b098611343368889114b120c45285ac8037013c00d5399836e075a97bc0ed087a4bda9c9c4452a5d4e16230953ca6fb03a4027814910911e3640d878ca03f03bc346901ea6f703cc94d52ef80fa519a8cac02b25dd27e64fc91949e0b06f40fd4e1f9a4a387c1438e289d2b3a5417c8f04a6cb0b941738ad0a6c7160c702535f95920b9c569513794da44dc4fb534f873e0e8c5975195a32a28e299bc2b5051d4cbe2c18da2a653039c04153278c82525a98ac0e707cd4c1e028805306654bbe01482f2a5c7102c88e52a180a60874041527b82520e22930c6450c8618fc551520da41a3e02912c07b01020b7a90ec6d32949482e26184bf16b538366fd8e050cce3832900c57b0af23dea8f6c4c3171546564fd83a5143527e64fc9194a3c71b2c18851d78346524c06651a996320b8c569519996460b8c56f519594520e7c50349f987460e844fc518f889a151429747198be21a8438c852aa31b23043b981dca30f0e4c42a94a2a2db1afc1bf9190a29b4a8c0d05139874625ca89ac72f1175117622d845d0065072e0d882030396478c98c45398b1214e4392512d85e2059c1b9510f8c965052879cb5309862cba874cef71e220c2475650df867e1b1c37550db8c3e130c33850d18c8a0e42864d39f117d43061ca8182a167325c7fb50ad9bca11a466b50298c3e130c86d501d88560fea00fc39f003d) (q (ReplayFast.packedGroup 6 0x38126bdcff91c61355e0978d569aef024c05c40a188b20282670cce11c9935c61b8912d22b9355e186800e9a7b05241ac4d39844e3142137c26704de1862681c3b90349338671386671c89317e304915098831814a1a46ef9882317a376c6ed0d3a1bba663c22f253d331632092f8998353bc0194c3f95d6151c57143cb822233021e4c3c9079634f2611ca6506fe28d2388c2f704ad0ab61cf923283730ab427a81b9055a1be40a18711063a13e466294c8974700dc389c133203119ae1fa803283730ab427a81b88b3f10b42138f58843b151c2a58ba283730ee40dc82ad043a13e4330890b0e9a167c87b41b9855a087427c85150286014438883b905021ae49158cc50372447c20092bd00660e2c09491948b3f1bd463a428384920a0c1c7421d877208742cf45bba06a0efe809809685030e5463d83e0843b53d433087550772242c21f84df09c6331c7dc8fc107c208749f4815b030a473c0d3421d8cc20ab43aa83b91216331c24f8fc1259e10fc2f5821d1f7216f426f84e306f604a460d9143232a49841708395019a02e429d81a718860534335866911123ef483d8c3f1a06308c1df85bb010a1c4c74a81330aea0a04a894c2399c235da335c53b184619aa663c2ad09f2331a692ce6f1a4a12b47314d3786fe0e0c5164d058af6160479a4d039b0a3b3417c8e82987f30fc89b82b5142a285c7d08a0c8a771874310853a99df18749358cd099c338dc17c8e10987f3b9c61f8e28892b156424e8495016a135a66fc1332a69334635f94f2999f04e48454cbd809a012c0238d36855b15bc15643bf9a0615d4682433b872a0f82156c2ad067619843aa83b9121631d41df859698eb111c8444c45806e00ec01a8cd0855b0ab46644c1f84360c6c782473f988a1cfa335cc75241619ac1be837f183d327626f859c98bf317c6b3812f1ae10b1e17c82c6867715bc19d4c2398ea482c93e82e5056a08c42618c2314821af423c466b98ea482c93e82e50c8a08c4335946f06d531d625f94b2988b037c622473f988a038c06d8cde8e7b00dc01c8035199d16ee6aa85751aad0cee1dc859f09c6137c19d459f8b3e0efe302914886770ee466484ec855b0ab427184df07a2062a156c7550cc233841df87430e7a1cfc1568c75029208841ac833b0b760c6c60d433ba51233bc19d4c758eaa0efc15681490e2231d410d83590636401a63ac2ad077e1cfc39e8ce10cc216742ddd1f709e216ea156c3bf197a065463a807d00fe0efc3a18ce1197a05d41f0873f0eaa198415680b705923272156c17507c203ac33084d702ea05bc0bb866107c203ac16f8d391ad635ec1564c758cc20efc3a18cbd02ea0f840758ce129ea35f413582d318ea16726bec16f02ee05d49218d389af74a047e04cbd877e1d0c65e83e119c205ec0c084ec997b53d465e814727f24a8c02780eb0cc20b241668cd3239e31d42024d759aea3bf46ea830d1d6935d66ba8dc9061236fa6bac30b061e3a92694c30b061e3a9a68fc30b061e386265ec3dd030e1564a9b93f8993b03ac64e802b015e4d5c91292ef197a167264ed3a11d4244fa1dfcce1077e05bc0bb84ec97e300dc01d8d98877f33843aa8661193a0f6c1ea8d2917e215641df4bf1877e35ac1ba8d1f27363e5a1dfc7111aea2fc41df83752916182c30880949aeb198448591f71a3e43dc7cb4d1f92160524388835901021b646ba4c9d9a3e32741eb81a49aeb142c861841c9ad7182ca714d69825a04e46e44d3d8db60e22695c08d018134a622192029a3f0f440d24cefa5124a0264fd319193d329e0248ca6986b037c61a4ce3861236b260bcc17186933861dc856f1991327e64f810e99931b644858cc899bb4dbc94d4c418266310266dc12d212e06b2664d0170a15331e2cc8cc58c0a0ee43a64cc1a5c21ae260bc0e3182d32f61138c12997340449864cb3810a403ca8987b9056a4a62657cc09263132ae06784d91889329e026804b1b79328e6518e3d041e383a651c20d042a3852650c0530432020a64fcc9f1b6e0bec6e34c9f85ee0be46dc4c9d87720f8263fc4c3097e25fa63ed20124191e8e3d18508900308544004c75888e1bd4609876098e700ec96d40dd81ba03846724c699ce20b1c6d14c67810a4b6261bc0e1186d317e09a8133025636ba628c04f2651254e6fd8cf112a63b82627d2df017131366268f83084e3da2626c43108463dca624cd3f23be33c2622cc4501b203846774c4599b603747144c2d985a347c0688cda9887310c62280dd01ae3312622ccdf01a23492621c0d901c2034c6644c41827204b46b44c3f8b0215d47744c3b8b462a8a61cc04f01ca020a61bc0d31ab530d68e191bf1a7930c66188ee51dd930c62c1857f1dcd266621e8998985b03640698cc68ce32164337c6710bda19ba614c5811dd526660768998984f11041f785d10839126e30386130935308e51f84bd1491307e2618a40826f04cc09b4c1d89864cea60bc0d51a49304e2f586d7010530362118f6a886b015421a8082981304cc8654285825a0a12603c0d501b63312601c42728ad04de09b812b1b650306a8680c0969f04b409d8d6a93334b7c9884801886620023ecc66109ad1e462ac84ce8e27367c2ba8da08e1f0a24a8942c78266432c0874257826a487c087400b8266025ca9a87a10016207c1fc401184ae) (ReplayFast.packedGroup 6 0x417468084211a9a02a467f4d019c064bcc68040a98f6e1ee43c7905d0151125623081198dde04647188ce501b6125208cc1191b8a33c46fd8ccd81b2344208cc0df199a04640d64ccd81be35b46d5919f19ad04663db87a7110a04646af80f9199936663db87b90f4e41746ca930d1abe346a6caccd5110a335a404c73f1afa12540d687b70f721e9c82e88091ada357c66a4809910a36ac4048cd69afb1cfc6f28e711a2238126bdc8250825342e33091f8892b35fc6728df51a1636d2245cd7f1c7e36d470b8df105f246b223ec00f1af6110c33084cf091611f424284949af7003c0c08f61001e13846cf81791c75357e3db87b90f4e41748f481189a2304b466ec0f919b9343e82e831e9a17221481e92f29a0f03e494d4cb39baa403a63fc2b514711306260901898d331d4111911f22f91cb67bf8f6f08461cb2624c7b70f4e369c4428de8986b362419b415f8ab2057a60bc70b27c52fee9b29198907718847fd40ff81fe20ea4a1c39512852d3e30e91048b3f10c42cf498582662d3a472c455248920ae11081d68e83179c733470f8c8a4eca232c64908c918de06c882a8bdf038c31b44978d7e357a235c63f17f50ff636e8ddc81fb1c5468840c38dba3652007c37b001e030c0b8941d02f60f341ed8399072a3dcca3294030a2a138c07e873f092e4f4c1fe85bd0df654b4183812901923da44c2846b1cf6336c6f4446b8bde30fc15a927d19de2a721fed3d31af638346e08d071a1e01843c4881d07f903f63878f72818703f400781490cc2145428b80c321fe08a437d86dd29de30e40948185032a11ac97e850a8187003c07e83db0e1e36646bd80c31bdd1c3e3308f648187367c8f3855f09ea030c6e2446b8dc2013c0ac81950326142c47283ef09d903f628a800f02920dec1ed870f182e50847d68399079a3dcc855928502ea03c407e8c6f08d60a8c4c287411af6367c62690e3006e04cc10290188e8305242de82292486020c4c78c7f19de31a2387c6611c1d03f66038f551a16369c73d8ef11ac204cc387400f81fa05ec00740c39b3e3ac48f384f51b7d003e6248741001e030c73d8c351d9d030e3a080fd1966003c3a08c49182e3ba477280c3034613c46be40c3a50a13dc2c080c29ad306641f34cb3a50e4a8a163cda31e0e0b1c74b474181fa003c33083990a2e40443b087410cba4a8c7b94c499cba03f261ac0df01c23b9a07ecf8309c603f47b08c4909ea13dc7e383e70332153c61a4c4981fa3d841f38c4918bb3f1c77e85751eb1312607e8f8309c63d8439f93d309e2067c62e8c491ad232ca07ec66101fa133a61ace631a1a358c9a58f5e81fb19847b28f8309c6184c61a8661001e3bb428b901107ce0ec41d5902f09f203f480986b89cc715d47318d2d095a39a2817c4e30c26068c803811120274b847e050118ec21b642b783d10e99184e303861309393bb628b8eed205d11ae6248eeb08d633c27d0ce3119e2361ca9e8dfa9f2f1b649f74f83801e06127b9c1a109ea069a007c00f1ec2064c1f3400f82ea003a6dbcda31d2e3c1c7a68db71bc93b3635d94f2801f05c47b08f811ec2301c7b986ef1ec2301c28a85190cc248d426780f11d9a4a846d68581001d35a62c08d6898933bac8738c489f03063c1f34f739cf632cc7784f6b9de648246244f699b8a336c71842bf835a0afc3db82110f1e33d4a8d8d4286173b6c6e2830b1da13d9607491089ec3145c776c66103720e643b0400380064a6a054c0a9056a546a387c0850e1d3b366bd8ecd032e37be2ba8eb09b833d846f78ee086130c2c1848dc09c3338647764f5b9afe38fc6da95311cb1398e7318eec9eb339f42b98e709dfb39f42c08f8098bb38fc7188db51cd239841088c5c9ddb34b48ef8ce49dd330a47184ee59ce2368c71e8e049afb4a1406185811af9030e7348d7f1c7e39c46fa842301853b3e6d38e7b0b763822766cd7b0b023a9a758cf8123f63bca754cd6323be34326d0cda11ac13a9e6d18f4d1e0e54c46f24ea58862172a22fc45f1d4a2e3c1cf8b569d4b117c5614e95a0724104aa84e838c0a182c1524e6f9dae3ce43338f26837f4b8417981bf04e9117622e853e9ccf075490b4e65a47219b2731cce508da39826aacd551ec9397e2238fb89cbb110c711c0ed0fb1316e24684ce90b703d46d5454f98b6216c2a74dad9c4636b271ec0df0b7538ee6bd873f0b76383271bd0ad1bb530b610682071d01062e242818a980f301c6164cb3996637a2717c133025a35b2713c1330272362a6aac4ad1aa9388e6f28ec3061a3c1a6dfcdbf1bd916569cc85950c3138666728e7b08d639c270ac0d301b2332a709c54b0a8a2ac2708d20f1a35383e2768409099d003e7188d2d1be236d40078e249be70e540c54df19c7e36d41868e249bdf199c7ad4d078e7e35ec7068d07035a37563c3831e9b7b36f477a4dc989c6125a603c0df180d371e09681391b9d36fe3338de49b7b3a8c2d18ee29b7302d40c44c358c0a52fa60bcc35182d36b67758ec31e0e37946d68d5a9b6f0be49fb4dad81aa04bc0074da9840e3ac26d0d1df1a15263e4c7854513851cb63968f6e9a1f341c9e9831e9a0f33c468786671a0d367e6c38da90cce368a659c12d1a1632cc6b04d85842240626b4cd691b0936667bf8ef10cce3e3a6c2cd071966356a6becda30b76)))) (q (q (ReplayFast.packedGroup 6 0x3f0207dd45b01f5220e16890811f3207d431582a287eb10041fa9431081616f44414f6b8cae0b447b54f6d8b7a070c9894f6b8ebe4ba27b4c40127053d9636892529ec748541514f6187560682446c65705964dfa36fc3a30dbe22321ddc3bb1ebf3efc7164f5d877245e2407c6cb0c9e203c5384d5781aa355a61ad307186935e64c281371af13d6e01b91411351034670a80d11a593d6621d92c725413d3e11083329e8f399c21a4dcb80fe372a269c68f09a53cd61c481fc98fb31f479a4f45a6c637d263ecc7d1d413cd663e8e769e5f178c2f080829e5b021c0468cca9c1737d42bc8e0a8fd302343f440a18482028277ec2eb24e13bb67a6857d1ea93abe76b8d47050e3aba379c6f30d713ba662093509d4339f42bb8e709bdf3a84135802b26ad09be33e8dee812b03ac13780949dcf317c62093ba9b4f369c9568de89dcb0ec472a83e08d0b0f8434283e29d9f0f841f283510ec13afe35f82e508f1388605b84ce9b9701dc26b4d53826204f46d74d27827204b46e546b781a60bdc93643378d661adc19b4c319862354c2c0857d1a4e0a1c7104def8d0e0b646f74eb1a29600ca754c689213d38b61d18fcc87ff18ec62f9069093a08ec11b83fe9c57403c3c392a69c5306fc35c4c31986238b47158e289d4f115c2674e1f9fda133a6a9ce1f186215fc75f82871aa538ae2be8e2a9cf304646cf4e7594660e0c56c4e6385d61b5435c4e5183ea0cca71dce631c7615f42bf8e508117109c7b140898116022443b40c181a60302400c13d100136ce0978db29ce748949034e6b82de13ba731ce3b1e8a16047294e5d8cc64244326864f154539561a7834d010539265b28bb500322cb2723ca05144e459c52d4e3b9e9e3d1c2c18e549c1b1aec8c54dd586fe0e0450649018d8648f437445718ae224026e4cdc91ba937066e08e0c9c0b37747d546838d06381271bcfbd20f64752706cf2d1c9215e479a4dd59e5a39242c18f249203240470685790af63dd2480ce731cf215dc73645718ae224026e0cdd51b8138be26684cb0105386603f92949c2706dc9ab4dc99b9215fc2c08f229c1f08dc0194e0d9efa160c7c24e059cf63e1c2bc8f8c9c073d4c2bf8e589bbb3db473b857d1ce1240670189011ce91a0e3418ddc8ae315c42ba85731cd5380e2bf85811eed34ae0698d2a9bdf03b404a4ddd9cfa15fc7c44533872621542994dd58ae215d47234dc99c8e15f47224dc19c9615fc79746838ae215d473b46798cf21a0a6dfc6090c1e1a5a6dbcac520e22e421e4c56f27f604a432c83c89b470f441ed83369b431b7488a4d9f976612ec5e84d9b953e4d3c5b34d9982520f1c19946838d0618622d1cddf1bda168c6e14d959ee23e442d18ec89afb384c54c8547153934463128d109a47111c22186949a2308bc23c4d0197ce53745f54cff88864cf265ecf5d259a3dba655c12903d20cca653c3b1069a0f9a626c7551f5931263b7932a988b3dbc91b8ec698432ddc5568a71167d14e6311854b097614e238cc7250e321c8a605c5470ddd301e38486c9220e4242396c6570192460a377c6390e4622a48328f9d113d1b7e7df83ba8c63426c1d189890ede230c31886df077513062b185470b09122e5c483a116a111f65c483a315790bce22c80cc8233130c25f8b9c80eb12a42528d22801f003c23e83d907ba0f3c03a838b09820e548e78661053a4c54027811909ea13c40ca83330a2a14646698c51019a122c8ca817f09c6401c3968cb70b02315208cc00f08fa0f641ee83cf00ea0e2c2608395239e4c5402794770a2a146466980cd272a00ac0ac84f902520bcc08c817f18b9046608c86b8898311f400783cf07ba0f647b9817502f205c46218c5d09ea1bbc75384c11eb5126e069921280eb145400783d907ba0f3c03a9315009e126c0ca818d28121464669449b801e11f41ec83dd079e01d41c58661072a0a74027849b09ea13c428c855919a631449518dc9091513060d685811891122e3778ca70402089c10f8db7189a1cf424580dd2031126e98a804f034a13e40a1812919a64a8c06691950ab2126c35c4075898213c427a8461001e0f3c1ee83d908fa01d40d086ef02ea05e46218d99035a39c488b8e189013187482392408e7f187483344c189821cfa3a4c6d90e911cfe00783cf0351130623e800f079e0f7427b81a702ea05e4230854f1c323aa42ba8da0892b187499a924088fb1984876800e858f0e7c0a942bf9fba546a054ced11b8a361c9fb8eda801f003c0bc8f61015108466a0850a8233302c6198c55184203642dd40a9801e060400784e1015204646bf91e71b69046600784df015211f42708119079a1bec7b9830726fa1cfc717880919b638da08cc47d01520844330800f09be13841f3819f180e0462108c447001e138426f8661034a0f3415f80df0233125426786ef023206b46be87b70f4e36542348ddb23ce366a054c47d001e138427b812909be1bec0548e311bea39a46bf8e3f19ca398407a804d026a084406d84210efd02a623e81290df602a215fc4e10cc20b1c6fd8d87195616ea054c447001e13840a184df0cc213dc27a805107ce066460380a9099e03c49508083197a080411182be8153118405442c788c23e8215fce270e7a301c16384c10153389c7b580a905760adc15f40a9988a4a140d690190f72) (ReplayFast.packedGroup 6 0x13dc77151a581b23a8c0259018822f01e4040807d18de08a41108e851d4638c46788edb01b23bd4096830f022e3bbc8d287ad023548e60ca8ef2822f04b476d8cf101b208a477a8079010201f46378ea30442080408b92e71b0d045e74280390096138c770842d1f8a1de43d687c7022e4adc6fd81710fc548de678808701b24a9c96e87e302fe3bc2918c0d91d46012c77a8085051a4b5c3c987d52462078c1878dbd1b8a13dc77787ed827652aa085c7ed021505566fd8ef30a460552915c4452541476e06c80d319e2473c69f40a7a3b6029a90fc57f1de132be6578d86a41f1e7498c520d81c2034c775801b1a7d482e217842324133bbc2788ee29a3305ec1f4490992123462903c6c322d136969978da49a13343467285791a11219632285bf10ca4f4267dc55119f548062ac8c7b07fd47f63659376822f03e41878116a3f70a24a8a51eb8cb6405a8f4cd3b061a346a8f2c37f070227da7e4c6e51e0d170620685c123753ed67da8fc907060dfc5174fb596f629541be8b00998f1c1c7da425f8c4a29ac9b9825e8a0b014428248378812156427346b18e1a20da292c6490b16113c3868625045e331c86586b1115214944ee50bb8b9e42ec9409312a3bf0e544a182c9046a18d419e82750386278a472d235081218cc84f927f0226139c223808309e202d44728613093a116467951d181a6038425a51cb8d761b0ca0651c3874a1b2ca0c51418a8e4142441c6d30d7107b60f69081075e220c717834f2281383e1728e0ea34f1afc7dd8383234d383e35f837f234e4c8a3cbc7972a3529ae31287208723190c1c8455385ce29aa0b0d08d02c2154c243c23b1c1d11ee243847b0c31440e35d9102a28b05348a251bf874638328dbc22d0f0528ee3128623147546be1d18aa0a33f05346245199872a31028c9c6c72325422e322908a8f07162c3258782813302649a15197a822221a0b3c27b0e0208a40b3476b8b7e1daa8c5c61d0ed5460e3128623148545f611890b0909f0cfc427515da9ee2cda8a8c64110114526320864717dd05b62258041097a20c40b684b4a28f1a74a35492f8cae24ba0b4c37102d145061689146a27f2e2c7f58b6ca26f534c5fb5117a9be2f0a88ac6c50c7e5132884cbb7097a2f5275fcb73097a2d9a6b8c6c30dd1059e6b8870081fb059c07e4cab8242052a03ac55f00e931261bf8ebe8e5b193c62445f785c617da269c0ef09a50f1e1e38caa85970b2c396428581be0a126b3c6c31acd03fe18d80fe8bbb196c2ee51078a9240ec841869d089a1a9ca0b852aa1ff1b1c9ec45fd8c3e4e7a2fac5f50bf917de1d293e08beb17dc2fa50bf806242fa239c54b08e522de31288b69eb7019c03684d69a5f03bc2218d2e826b04d47ad498f931e151c2a58980938f0e044e3509d80da019c268503f8f8623327d5d03f1f5642720fdc083290607ea6dfc4571b7d211625388449ea73d342c18f52a08b1aec82246818cee1a0287cc2db1c5d43de09781391b6929f61468a7c9c6b18a49c34e1d9c3a38d27a2cf451c0d38761868e1c9ddb01fc04083589c93123494b4e399dda3d4a6d9ce4917713036218842f1819349e68b8d271b6638e2879c61504f135c690e827b0b4a10ec03841699ae205a401950e38d8646dc37546678cce3dea86ec3b106b1359e3638d668e0b4ccc632870481a338540688ce4a18710f49d44f8b8aca158c5df46678cce3e2a7feca53056a2aba63fcc7f15290a4e32782929f1b2ccc5444f5997d215845ea4e91a11a412c6dfcdbf28b652326d4c2151b51396e36985170e05373601d80391d2134a62d794f8861334a41848dcc829714640a54daf958a3e345494d799e5e427a6a7c6c30d96353a6b3c6c5169935563708388930b05141bc4577a39615dc8614131930a04c2254c0d7095247026a7c6c916911df6a908502800701243db87bb0f4e000c3be4d259aaa12942548d4e80eb01d46924d5381d23ff209bc129076206a2098c1371af204c46b3449f9eb216bc24f4499885e10a472d42f3a02e0bcc24c807b21b9345e09d8d5284231b7410842f385e6126228ecd9b21e6130c5c5839f157d146e28e851b0105011e02480471a2d34ce02580471a65338e6718dae9c53403471440fd8a2e1b4c3d1816901f909562b08254a1bf15849e44d219a4239041468e1a8aef15e42bb8e44a19708bc38693bea08b16fca359045169d430e79385831c9519be157866ea15b16f4205937902a5425e227918098930e8c6248988a1170ad424a437789760dda844cb8d14ca0ea45608b55266e2fca814c5bf205141c635e90dea0d31c24327822d10f517e636186bb2aad161e2fc8586908b108c42245f9904617e2202c5e50809419e2f29289087e1c0a82ac5e5080e4a22827cab317be077c5a250478b16192c7f750418c4a2942817c6290d2d404e35d946a9f6b18947da5011a35e468c8cb8a3ea00f196c9ed4ffb8d763fb658a86bf17fd3f76227844d16b53f1e31082b5045a0982603c58b180d3eae82a8db68bbb07ac2ee90f89f431aec3734f99896e51ea7c8cacf00322c4a7c6ca8500322b027c4c019144d3e16a6a8bd29f0715545a3cb4723453dfe361941296672aac553801914f90fce5998bc6813f0fcc04f4f7d8772413a7bbc6331eed219643286688e1f202c32c870e9eef10249c34f718386)) (q (ReplayFast.packedGroup 6 0x38c40058885131a1ebc3d482f705f21f4482e8ed91d0a017c94081d71d4600ac0d791e12a3102a600b8d3f1c62002c0cd8ef30152361c09f815500360faa0aac0171a7e066c1858ef28153005c69f819b1de638c405484911c62002c0a1920c815302a481a8e30815338c400b8d3f031a0efc6fd40179c62005c6fd80a9031e3714069815502e632ba0aace31002e37ec054819702aa3bca054c0171bf602a46e281911de638c41f2817902a902a671880171bf6034c05483e4863f03cc9ac430b892238c200bc0171b8a38c409680ff81a6337200bc017033a3bcc1858e3102aa06747798e3109c2124200bc30b002e053405d8c771db606841468ea307ce03fc4419214861738c40698d871812361c04b8e3080bf091c13892a719e1005e7188993002e3714096878f0f6e48ba00bc0171c62264c0a68c770616017c0ce8ef3063e3b4407f8415092315e4777441589f21ae218fc78f0f6e4db4718405f8616005c71889930f1e1edc0a680d30176069c02f84ff029a31dc07f86b8861738c44c9878f0f6e034c18541e1861a043200bce3113261e3c3db81e11c62034c4c98017063e0c1c3c787b7028a38c40058359035a04ec28b8eee863f1e3c3db8e31061740d46c341e1a6da3b4202fced1027206b200bcea31c62264c3c787b701a606b471889930f26207402f8061027604cc0f08eef1b0e005c27183fb1dc1043609691c4802b12b44d1400b8016512400a400b821a3bbc0058dfb032e38c408bc5791de504360058dfb002a0434678817528fd043608b801509ee3714097811709e23bcc27b8dc51c6215ec77580d900f2020480793451abd02a60b88cae801738c40548461002a04e40058cb319e1002e00a833d0016371468c91e71b0d002e00584f7022d002e0548461002a0804777813d1c620c2c678800b02190c2e6598e3080171184246849102fa3bac7708d8701c23b7c005410da43e38c2054c079010202a40868ef2830b025c6c3410d9c6215ec18540a9821a02a46788e31022e0804315819b1dd637149059302821b38c40548cf101b200d400a813904024a1480c8d3f1c6201e4040900f1a561ee482e84d1030a0c7a054ce31002a0cf41008415094a05f408681811b0e3b6417b926d0152034c0cf8d3e894b38c404092970b91105600a8e311de610546e2810d02a910567798e31029a045c08a81a30c560fae2bd8eea830b12e477541179c62080400a8ee3030a33c408b804d094a036401a874e822f045c03c808107d60c2e2688eea821b04e40c0817d1db2361c17b926d01a6476c69f82470332043476d4185802a06146fd8ee302720cf410083e902f6361c01b80970f42207c4ab8eeb25ee23347704185861610540c2430b882a3b8c0bb830b1c61129621284211dde137c770430b99e2371400a833d094a3bcc0cb830b02e64ab46c344a581b2371425281931a7e12b497587930f564dec0b98d86894b00546e2833d0616336a20ac015067a3e0208bcee3002a0cf408b8415094a3e046fd44a59c62005409c8ef108c20cf410084a50afe3bbc4ae85bb1dc2138c6c344a59c62034c6b48d3e882b045c7788ee31c6210542ba8ef2882b005419e84611de237140978e31030a37ec20a8d3f033e0f9a20acdc50402034c68387a9185241744ae831f1dc24bdc67841859c62371400a833d030a3bcc0ca81971a7e0c2c208c0d319b5061671881558aea3bc208bce31022e33c401a84611dc6013400a8201027203640aa8eeb090a3b8421086371bf605cc3898d8682ab3b8c02684230c6e48446fd878f02aa4bac2bd92391a7d055677190e7094a48e208bc4611dc6005424684911dd63b84718813901c208044ae401580fa01e40408ed118de08841148ea31d0a3bd40d88e31002a045c0aa8eeb030a3b8c20a84610b92124477083ed07f2208440c87d1104a486c208827f2546439a20aceeb0452045c1108e8500f2020403e8c6f1d4610542e4cc291de1105610081771bf61054099817d1b0d1056070803900961de43b487c70f1e4b4c69f91cf02fa06041238d8725563b620c2ced11c62055477580e10452005408b82211d0a00e403c808100fa31bc751804b040206143bc87c707d63a1495f818102fa24621f5c5811de10616096813b1b8a13dc77741559da208a400a81171c620884742803900f2020403e8c6f1d46012c10092f71dc24a5c9018e4908c2123c33093f11de2237432b92a31a7e034c0aa933107d60fe42bf87c31dde1de427b812d1b89055677a8ee31b7a0fb42e4935507f1045e77a8431085a3bac97b8ee0802b3b44718822100f2020403e8c6f1d46012c1148ef519e2005408b81551de606740cb8dc51bf60614219842724110616100807901024c0c31b93451dd505567688e3104523bd42bc8eef02aa10b477084e3082a137c0c2441589c600547188cf101b2063c6578dc482ab0804768822900f2020403e8c6f1d46012c1108e85007238c467880d9002a406408bce3100c204b409d81331b8a3bbc6c3819d031e06642718ef31bf613dc69f8ee11dc636f491b84ad0f1a105200ace3119e203641108e85007201e4040807d18de3a8c0d882291dea080476d92311a7e045c6e2819b031a3bcc6fd80870af23bbc91e91a50266361c2718ee1246e1e243c287c90f624adc3f1817f1de200540aa523d884e) (q (ReplayFast.packedGroup 6 0x411c4e540b98a860ed41d883d1073a1d5c03380550042009428684df09c236842ac87131ace02e431785050b7a165a282c6bb1f42440c29e8623132d1406108865f1f9614142808637875618da282c6e300d2019c029804f00a201ac03689d90ec21b5c3a18c13139e19fc2df8d591d82378c7a5830f051a1412280c9750eae157c4fa801912aa140448289cf120e424445d8fbd0ea113e60ae84f88ea308c41d1801912aa24d4858814d09f11d3e4e58967074623fa39cc05500a21ad42844713832e060a32fcfcb0cbd1b06172872c8cff12fc4d9465f9252279232ac3950cfd18de0ad94648b0f015402893ed13a114164aa8905120d0fae00c8910842333ac7e585870c6e084402a804f0caa151c28283eb0a1a2fe42ac89968cab161c7e582110caa1414027805500a2159c48484e123ce344a32ac04f00aa3f2c10885870c6e151c1f5463780aa01444fa850b125218ae35a86e113ca255400c938b12e9161e02a80510a1624a48ff86b50dc226fc4e5894b00324e2c4b3421180aa231c4d989bb008a008c010802500a2172433091ff133a151c2b189290422141428589ab1342143436086bb212244a445e903b0b0e13022e4c9290ec1154e32690968a030154029865326b513e61d89464876f508c32a86d7009e01ac16883b721f50de63798378894b413439244918c86410a20ac56120410fae692896e877f3be477b857b1c650eee8d5872286170e0405442fb85ca154a145cb89161e0df453041ab85ce0e7c1188645210a16fc9e881df029a48cc43781150e660a540d542858c86112c25e84b484e3188c32687070a96159485788b1115220cc41e8f9d1e1e435482f8663071e0a2c352943c82d728241c08ace822f0554589811702d61ce20aac155295a2bfa126c2e70d960eea0aac155162a045c7d6415582aa2b6c2b185470ee22ba41268a75276a0e8c50a8729072a02dc3b38862849b1dc45749157049a28520aac155210e29d20aac92d02aa33ec57f4155822e3ea48d08b14822f055450a811728e62b6a0aac155075252b457f875d0eae2c4c58a824d8c4a0e3457a41558cc209343b0815502d63f42126c155022e0f1456d4155a062045ea568aff022e05542a28ae8841318fc25f93fd20ad045ea568aff02aa2ba4226811716261d443ae8b150752130c320902b030b158c42988bf049a14aa0aac11709ba2c4a08bc117295a151c57f4117822e2c540c294ad15fe045c58a81550eae0ea430e870b0462191457a844f097e06e42b78fdf160e4fac3c1840b175d05562b08af4822f045c1c08a1506f652b457f9075041229d41d1865f295a2bfc0aa9063029a218a104d4ad15fe455c3f24155a95a2bfc831903b211e2ba208bc1550eae0ea408b8185a28629d208bd4ad15fe151c92088b10c3a045a0aad4ad15fe2c546058af4822f2bd4118951081f71b84a928cf281cb3d4c72c40b183b240ca055c853117e227a054d4e90e41028605880a080b300cc2008e348087010c0728d48808734b402a8d5100a634ec012806b008634c40eb8247022e332c70a80591a2a02a46a683ed01f6082410280ab1aca002c2308469203e356a07dc0551aa2353421080511c2102a60298d3b0b26359410480a880b301ac01281d7048e014468d812d00b205546a6405980aa354407d8035250a0fb446687c3103a1de43c480590156347423681731ac1045e0218d3100d600940eb80551aa2014c69d80511a3609ac005820501be061468a811701f631cc6a6418580a2346c09680551aa24a1401b80a91a9a108480c40a980aa35440288d1b0b26300c6b2404380a2346c09680551aa2014c69d806900d600e410180a91a9a061408b8d151d0e010c12387a11332255c6ad411782fa045a0c2c0a91a9a014c69d80511a36332c12d8e871a2a0556272811789c635842bf8d5c8153014c69d82030072014468d812d00aa354494284210152332c70a825b1f361de4743846d20ba34546b092a702e63472054c1171a2a05bc02a8d51084201440298d3b040600e40548d431a364b6c06f800b07a6519208bc0531a76014468d80551aa201a4033806b00da3a1c1238c4f08c224c2072cd2d0152350c0298d3b00a2346c1e683d91a960a1400540a980a6014468d91e9015203948d68d1481cb02a4029805123d234ec1038d1b025e03940b78d2d1a3a4b0c68340fb884210946a684e31ab902a619e802500d602a469881d701ca09c413583e881cb34b4029805123d2346c70a8cda8153014468d812f05f20bd468a8d4902f605c40bf8d2d199634746b08f2d1a0e1ed43d485451a1d017e3e387fd068d010e17d89ae8037036481a8b5f0f71005e3d387b7201d002e71880171a7e002c777801b008637ea00dce31003633c406c800b1dde02a46e2812d01f24dbc9b4401b80163bbc718801b002e34fc02f91cf01ca002c7778e310afe3bc495180fb18b5017e0058eef1c62160c775848d243d010e0ca81168037160c775400b9c62002c77580a91b8a04b400d87b901c206b200dce31001630a4778801b02fa006c82e80171a7e38c40058eeb0af63bcc0ca84e312a5006e3ce80171a7e38c40058eeb0af63bcc0ca81851bf5002e71880a91b8a04b400b8d3f0016006c0a381491b0e3b4402f8edb0a02010a02fcd87002e34fc0c98dfb002e34fc07480a91b8a) (ReplayFast.packedGroup 6 0x136426e876080d300843ab8202807b185c95c40218042008c033806d1102135a013d09d0045008601e89cb00d627d42a3808f197e008c25b80690042009c494821113da0aac119850d0e7203ec4ad893d06f2513a155c561137508ce49489ed0d76151c10885bd00aa2fb42c2899710be21742048823090632f437386a70829084602a805326a631144e8408f80461564047899684073d6c011408f80ce01b49a2406b8046019c036910d0aba134201ec02300ce01b4a4f84d08047080c035808f13c2008c0108025004e269c326803c811f0844321803d807a168c2068203009e010c02a8637223230dc09681ad0f6e1e3c3d382330b0e0ed466d830d07a20f4c0058287268e02fc48688f7011e2262119c30f05564b5a108c03d040608442af804f0086015402980511376190431b8965076e51940a6823312924c1c490833d06a226ac35e907d0b7a16fc2dc89a084670e8444c8dd91cb208cc09680c0876f18dc4b283b1076a252447e801913561d6c4d9861d11da2482108c06700aa008402780510a9e26ec31b89652722475c1d883b5029a24aa101c03d00a61b5c10182110ade1d2c3a289a111fa25240ef83b91d71084601e820300aa013c02183b90b0d080e1ce940281730ad4005406b807a084405c806b01ae42f436d8637076e252447e839f12c9035e4dd80d70a0a23f206bc3a30c6e2592035c03d04224ce405c89bb042200f47a680551e86108c027804301ae014c75c80511bb213e405c8661008a0094035925708ce365c01b812b081e13244228843040a080c82e800b1d1a4c340eb826b19f9103e02a8f4300a23764211804f0086035c2078f5708d21e4c8e08e010a9627c47aa8535137a3f3c491446980a237643cf931888cf084401e8f4d00aa3d0c211804f008602e4330846908ce3cfc27184e51c7111a606b84c91082210c3c7905d23824c34700816f19f9119e23384691eaa05f467e44f981722a344d943a7874613e205cc03d081a013c02180550422161c14680b90a0a0e9c48345a3809e010c02a80510b4502e6108803d0171168e4b58dde81734ce4206804f008601542c3828d0a0a02e431b94390e9e243440388ce8b0f3d342538f4289f318dc4ba430b845a411a108c03d04220154027855f0a9e49544dd91ff0ac62672108c21106160ee401e8cad13e90c2e185832309f114060a9894103be23da27cc30b042226ec1da803d081a01545e683b129f51036027804300aa014c75e84a71d850c2e108839d007a01a403583b913da1aec1da863707620c2c16c839521ba0fa2108c03d195a08421d3c03d19590846494803d04220e7482f88bf0eea24a401e83a713ca103428086bd126910361ce803d24ae273c2e08629067a43bc4658055007a013c021804500a2420448380bd2232371c80c43a7807a495c49483a7139a18dc1d88153003225321d3c629073a417c45f8775125200f4027804300aa0e9c20683d12102240c1e983b10d3245ec4a8440d925200f42069081120510361ce905f117e1dd4877833d11921b2402a803d009e010c0228051017a44646e39019199e103488743a7873a417c45f8775007a1aec2e083a70a0213e401e804f008602f4877839d00aa01442c385bd237622ac2538de519b644622c3c03d009e010c05e805500a601442d1812f2232000c0d645018c9a013c021805512020f442de94c489f30e74314864d007a420446788b70c6e23da1d3c39d20be22f4411803d074e16f4a7243d19e0e129c78143a7807a1aec364804f0086014c02886e923760cf425382d91b5908460278043073a26ac4d9919d117e1dd492b86291342084444b83a711b6223447e828705b2002a1d3c647073a22dc4b29081074e23f445589488423495c4d088bb20f626cc4d586bb00aa014c2de8211214631142ac897e8423015402985bd1b2a26cc2a3854b032e2674846897e82cb424482f89a0807b08442b78501007a1c5c2e440b982ba519201ec03d0a02013c02887570ebe27b44d5864d017226fc1e8898709f225c40b28f6089f311cc13886bf02a90f464f6913d11c213e40ae895128ca4eac1d589708173151c1c690490dde18944c388e120d625c41bf8116807b140438b82110dc600f42b78760807b1404108803d07a214143ab855f004a013c02881a1029a05740ad80b9260e0f7c2ac86551eed02e635d8055004a36846b385870172151c29e458780aa014c027897b121a256ca7d89bb073e34d475984a71d6914f64b3894b263e23fa05ccfaf22d202e44b3824d12950f462828757009e01440d0815b07a11416029804f286d0f4635d87170abe013c02881a1029a05744c7850507a225ec90389668a0b1aec4cb920713010f4638b8051009e06840ae898f029a1aec2af8623214622a483280b9046246fc624893c8173243482888fe807b1d5c28082110abe0e741e883d707560ec40cb83b50172062428280b70a7a25ec486895b132e00f41bf893c8a7b1aec3618737117641ec29e8019215e251229ed0af12bd141635d8053009e0c2c361873711763ef483d850511ee13cc46a8c3122e9141600c91d511a50c2e4bd890d12b623ac1738625061502e61088501076a0ec41d5839d0eae02e42ac85430a021aec108855f0a0a1b0c8bf862312be00644a2450592f624344cb823122a6188c2a885871162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c466832589ee3212190cc3d0e323064183858f0b1a162c19083251902318c3a781e50fa61f543ce87c30f26025c9ac83fb185e003402e818d25ae303a3a7c20518da1d2e1ef8c928e8b0c1c600858f0b160c7463c82150e57079439547438b1a162c27b8c85084e104a38cc7430e3230f23a1c71318f21ce660082070e5747bc6314719860e1c2c600858f0b1a162c2718c8323de318c0f287d30f821f0c3db83fb00ba06b2389cc0106391c2e61e812d184a04cc60c813b191201842c6858b09ee138c64282a1190519be3268565096916c6320933e8b4707e491f883a8ad3474480c455b8aca152c07d869d2235155e45888bf228e420a2a6c4e708d7405c28442838896190c30f8833107a216443b847521aa0a0c248420387460ad410144538b7a19ba0b4d12d02d11146248888707231c2c2278390868b114422987628647158c261802282ab1afc35d815482c3151c38c403d82c22a5401e94f51525058601e8a930ab600f4549944315122a3c32081e7216e22fc191803d1526168c54385572262003c875403d807a2a3c30e81e70d76058454585470e3e22c445488591f3a552454a8a890a8e1aec12a9045215a2d3a0b0c1e7007a2a3c35d8161150e153485c93250abe2a54361944b117a208ca68416183ce00f454791530a96130c454846b1f3a054c54490b71fbe2a5201ec161007a2a2a0b0c1610ad22a5201ec1e7007a22bc41188b30ee616c454387130a1e144431188a920ca22c441985470d7623d44798a8924ce12ec20a8f0f0ac20fdc2c486a709b60364a1883fb0b7a29b43e183450dd11c4e5fc8a888b6300f4457882303ce1aec9ee855902a61b14a68403d8a8e079c35d915322ea2a1c4fd8409170202dc2ac803c82c3079c35d86c302c22a2c2b185b1117a40ec4119263150d05862d888bb20f6079c8a98a8714da3eec0b089fa8b63079c85b8a8883cf079c54790d91521079e0f38323a95a2a2a0f3c1e706462a4a0f3ca9103ce2a542d8861d1fd62a222d8ca910a86508454585470b6105860b08b8086471d6c54841e795120c8c95481e7151516c63ad8a9283cf2a3c25f86430d9e145c3aa875b0dfa2a4c53685bd0c3a151c935891e8383074c57881c103ce16c236bc1d3006519fe7af852c8cd712fc59242b98c8a130c2fe85850b120ae415b85110a1e406232fc20f19bd18de353852a8c57403408281828bb347d437b8e508b9b47742384217842e3d3a2e4c22900e1170e93a84452701170625d864d01f516e60ae88a08b47151422684c32055161e1c0822f04bd157632985d903d6459229ec101006514de21784331ecd14ce0a182108a5b193ca57451b86fa1b7a282c2af11291406200803289f30b9c1b244f38462312226ec13b2335008601088e48993008467d40598042016220dc0210835121e010920082c300840b041ed804207b2234c021090d05a6010816888cf0084697445d804243e20fdc02103f5103e0108d78881b008428d43ff80423cba1f5c02128d10f460108eb0876f008471743a7804239521ccc0211dc90de601083fe86db008422e436780424e22187c0210cd50aae0108cc0850300841404233804254ca108c02110d9068e010884882cb0084a964163804233ca0afc02102bd04de010938c81af00846c4408f8042058a041c02119cd01b60108e9e80d700846694069804231ea033c02118e10156010853680a700848024033804200ca028c0210105013e01088d6808b011468f8e1c808b338c6d8404380863d442c18f48808715e4a7540278a8e437a012cde71b6a160c6f240238c823992010c929004e008c02a8051004a0084315850a804f009404780250042013c0288637026e068c9c8814d073a0ed429e85630a8e28c2011c02300ce01b410840258046019c03684d700d6009c012814d0abe0084398804302ba065c02980d702b626744b280450a8e01a2029c0210c9a0094013806b008605342af8731032e14140ad81650e9e113c02983a1074623c498383510a8e4604481405380a613cc47b8739074a41644a041658042417c45d84831f7a01148a08966808b14140108367008a0db47e6822b1702233a022c05305c21aa482c915f0a79010e0a6855f004226cc0ae819702b6270c2828975089e241c1d389b70a650096010802300ce013c028806d034215ac31b839d076a0ec426b806b055600944948232804b24a4011806700da135c02a80251b4218dc2b5855f0042013c0b28043117a22ec46087f50ee6011418789410e5e2442187c04f00860084029805100322594462815311ee14042e09167017a370c71285c325b501160108023096e011446489bf135627344b8890312a2130439781df22ce02f4173880123c50aae011806700da135c035866100aa00946d0839d0abe008425b8053008a01441eb83d527261d7c0b28e9d1a9e22fc46087750ee608cc15588c9137e26ac4e6890312a2151c260844f22ce443c2c48d17107e109c2e642ab873a157c0108165117622f43fa82ab1282054c47b85f712290aae1ce80210e5e0faa119c95512ea00644f2406b8eba01aa108c3990e5644c426c4203a1924a3a07dcfc30cc5023e011806700da42e426840698ede230c40688550a59008601080690ebe080a034c02300ce01b403484d100463aa4010406980d20084011806700da) (ReplayFast.packedGroup 6 0x1672037ca5b146e47d47c44065816e09cc7e993f3087a01a2031c0b7090d00ee36183a3168e504a01bceb70612375c1868efe800b00dc6e9803b1b2603cc0958e4f000a4b9201dc06f01063ccc2718f1b0076108404b403b81063ccc0a380711c9e138479b85811e5603b422180510402138c78d803b00de001401b8dd3025a0124032881501221184031809789e23c82048c0831e66393c2708f370b023cac221929700e1020e03880bf1c9d01c667c80711bfe393c01b8ccd1ba501c60b98e4f1e6e01c42bf8f3280e301bc2718f1b1e6e33e423681891c9e036401b8dd3025a065465c8d4880df01c472740379c9e01bc79980370af23cea037c4f71e4201bc72780371e7615d479b84df1e36268c81f8826800b03640028cf880df020c6c98e4f006e3cec2bd85750af23cac79b8f33088639240378cf91a92063467f93851bfd020e727803700e33cec2ba85791e6e1384799406f806e3cec25684f71e4100de03880831b2600dc7278097024201ba038c0710282020c6c984f51e6613f47908425009a393c04b90e10afe03b479b81a3091a05dc79e8dff01ea02440058213279d02460a080ed03463cf46c98def0cbe3a22038c0831b2613d479984fd1e42393c09d8191033a066c6ff8f171a923cb407a91fb21c23b64038810b1e35020e0b284ff1c9e025c27a8f3301c6024409f813b032206740cd81291bfe3c5c6a490e11e5a47ec76c808301de0fac37e8eec82cb393c27a8f33017f05f405f40e380763c6c27280bf8afe3cda04bc0d303363522048c13f00df3bec27a8f3309fa3c84212804d1c9e04ec6c290e11db2020c80c82151e79001606f80d31db23524a9b80d31a92024406f8ed901c23cac0678c9508fe123c002406387da10841fc4031a0ba21ca002c299019900060008c2500c63064079800519124da43d48001184a018c9078c18800b018c018806f181e025c0028c83031633fa037c58d0b1e00046128063183203cc0378049012e301404287650f52221204bc00519064bdc0184063800a018c641406f800a320c01b8c1900c730f42718c8909ca01ba018cc3d190e16040028c83039a02fc6444005806232242c68005203900c60188c190002479c6124031800a16340188c91085a0fea018c0050b1a0fec03184290842321c6428031181e03a49c98c928063051c0418c6d088e0004612803102ca4a8463c8d5718c500c62c7858b01da30140188c63050e1e5c0f1403181da30140008c250e164bf4018929d1a520c1c13f82bf0235001661e88190f4e000461280051912038c60c81470376037c0708257012e31b46438c63185e119c0f08c78837730f43e187b900022e5c61240e3902a1e940008c250e160c9a002cc3d102a1e940008c25000a0c7c60c409781b205bc6024005903230f40028c2f187a05cc037c57f191500163d380011a0e3092000cc3d0002320c2c6858b000a323c2bc8c8909ee321421082a0800b001460c800119061c2c0c884fd185e321407a810a800b0004641858d0b16001464784f509fa3224642842b0541001661e85790aea32242708c8a800300146448001039900160378c2f000a025a037c001190e0794636858d0322063c0c68c8f09ee32046078c8505124c243cc806e800b00dc61e843f028607946368001190e038c38581bb000a02340438c0f180a30e4100901908460c920ddcc3d0002321c0dd8c0f033615ec64741bb8002321c0f28c6d0e1615ec8fd8c8f033a3202000cc3d0002322427a8c8f0aea02fe26f8c8a812f138c60c4001887a08940008037006a3064602813f01da0142000c001192210cc0f28c6d042630f419080be800330f40f28c6d012e300417c800118c606ec642831d0642082c1024321809a037c385858d0b1635ec3b4431d807208162c98c5683770fbc2d5859103750006102800085f30be461e41bba53a16bc0dd925f0c3108960f28c6d187a01e403e8201044a32449158c6300020be621280bf990a13f405f42258402037c38584330002318c10d8c79066220a496a400181be1c2c0008c0f033602fe2bc8c8e8003012c2c7858b050e078c3e087d50ed21e4c00080be83cb30f417c807118f210f40f28c890afe322c649848509a5079607781430a66020c6508201043e324463181e518ad01c6112807085f330f464382f90b06322217ccc3d0e9631e46438143087e0be464882271a7201b460780eb180a163427a84f7191e3214633879926110be60a180e1042a0be462b821f00a203ac602803506390be610a80390639079601c858b0e860c743e6882c839b321c2c18c3c80e310f40778070812f1c4c1908c63012e3224183858f0b1631e410381e50fa61f0c0e686e51905073663c832118c6081c183858f0b1607943e987c70b9630640e68c57012e32243ed884b06621caa0e6c58f05f207322e5c097191231e41908c63040e1c6464184e50b951c66183858f0b160c8463181e50fa61f0c04b8c890dcb163480e45cb991615fc61e43318b161b9410a84330b950c86195833118021ae218ec4f7190a01343858743084e4c0212bc0e101be321c63682190421025e38c8c19060e300461e832109be0c746458c790e72095c17c8c57012e1d14395c5931921025e3e9879d012e30bc0c88575191d0c86641832118f2320c39c83071802163c2c5872b0fa6)) (q (ReplayFast.packedGroup 6 0x2dcc321885f0c3a1b8c33086bb0e0e51ac458883310b21d8425f8491220a16f484f8b67099e112c0208475196a0fdc43b9289049110f65918adf10be187433086bf087a150c2ac855128d62d9c5be88b1115e1d0c226883310461174237907102120fdc9ea443d887a2dca22ec33f05c61d8c42f86bf0fde208c18194b9038616f490b443d8b6a2d9c42f854b0d8e11742de843d116216d45b388af104641c42868833067e0b8c02083f7251213bc08487628b6b1b1c925845c887b217c35f843c88bb190c42f861d067e1aec92d94b9055e228c44e885920f619a4668891f096e3afc49085430ca910f621e909f16cd10f6857885e8423051c108428da12a01ac23682a301061bca107cf870252048470286831cf606440ce819b09fa04ec7048f55250a35847b7808d084a39ec8fd800b25263e3c22e951504fe0a349488ec7087a491c6e680d32a2a406413f828d041e3b1c9238e9888bb39ec8fd9515001609fc14682db252611743438ec70b6a07f24adc35907cd255e38391608b1f3f2c2c742a19f960a8204bcfcb012d16c67e585b081233f2c048406f9f9601ba081cfcb020503b67e580ec85173f2c14549559f963ed24a9cfcb1f0925467e58ffa929b3f2c8a4494b9f9636ca4a4cfcb1a010dde7e58376928b3f2c6d749419f963fb249ecfcb211124d67e58f9083c73f2c0f149339f96391a498cfcb1d9d11f67e5847c89173f2c24546319f9618c2496cfcb1af90c767e5831c8a773f2c29d492b9f96308a494cfcb187d248e7e58ad492433f2c85349199f96521a48acfcb21a524467e590ce921b3f2c86b49099f96426a483cfcb136124167e589328ec33f2c3b049039f9626b247fcfcb13e523f67e589c091ef3f2c4f748f59f962d2a479cfcb164123c67e58b4291d73f2c55848e79f962ada472cfcb14ed238e7e58b7091c33f2c57b48dd9f96299246dcfcb1769235e7e58bd291ab3f2c5c648d39f962b72467cfcb17cd23367e58b7a91973f2c5ee48c99f962c3a463cfcb150923167e58b3891873f2c5ac489f9f962fca44bcfcb16a922167e58ac090eb3f2c5ff48739f962f22437cfcb155121b67e58ac490bf3f2c5c8484b9f962fda424cfcb16a121167e58bce90873f2c55e48419f962f5a416cfcb177120a67e58bfc904f3f2c53448259f96239a410cfcb11c5207e7e58b88903b3f2c5e048199f962faa40acfcb17c520367e58bee900f3f2c56747e79f962c5a3f2cfcb16011f8e7e58a168fb73f2c58447d59f962e6a3e9cfcb17611f467e58a9c8f9b3f2c5d247c19f962cb23dacfcb15d51ec67e58b648f533f2c5d547a59f9629023cfcfcb14091e667e58a548f2f3f2c525478d9f9628da3c2cfcb14b51e0e7e58a608ee3036c85247679ae6363c2c18d8c8ecb14fc30485988ec73f2c5c88a39234e2b7a3aece410b063c42045c4310866022a3adce5f23ee0f823a8c44f22c622c44549505198d0fbe3ad875107de1d6e3ad94ad14411d6e7e58a290ac6289c2a3875b144a1aec36183251046287c824926314391d6e3ad8a231452287c7e58a27209242d450e475b9f9628a451385470cca287a3a8ca23143e3f2c5138a090d7e4fd43a792a914411d3e2a3946b1162216441e861d0ac212fc9378b050d5625b213bc409213e15647e086570d121a2c13b8d6b250250923a5c22f08a11d167b287e68e8747b45b3473982ae04444c1430b8c4e0c2a2adc4bb0c9a156a395c55113aa0bb4175836c88c708b43ef84631f8d1c66094921c8e2f0e847db8fbf10e90c9e30f83268e274a0488f90588e1704a420d854c8493092451c47058c82465c33446e58b6e49640f88d408143056406580a08dbf159c23f465f90461fbca5c93970399115e22b82988bd30e0c08b45cb87060e2c00245ab875e45c22c8c26b1db902060888080838308dc17581c08b1f531c5fe458d881a13a22a0d143007914de0ac93ac89eb02dca8544f1a02e13ba262c645098913762e78ff70bc20e9a26bc26b043e4b2c76e8e1324ed134e222867509ad04f609e930e891f04cc9b792ae890f1aac35685f4890b1fd418a447f982e22fc84844439986110a236c60d28e9110e52b8561149910fe28a948888473e2c7ac442199862d142b08b3a87f336fc2a043ef8ade3df21f6c47304e10fae3138fa686f3038c02842c181aa0b0485092b28663187422786430ac22d3c25f8491096a12bc2c285890426035421384dc864f11342a284c327ca0612192c8af117a449a190c6611b950c7e11a82790c0e3b9a18ed305262e2ee2184c14705ba0be60718066808b146428a8066806f01146ba8581006d010e0218e5314be395a179c06b07c10afe8aa838485431d840024299a13e10243199073093a11149014257811a04eca8a422586fe0012102c0f31bc10806713901883cb01340258ebc83c73eac6db418b8e1a43420b6c64302d90596960818a810302dc0b24071810201c20e6c6bd133506ee06f800a8347109429b418ba5460bca0b5c40d0e09000e096800282cb15641bc412ba3d2350a085c75f05ba042c02785e904f5042e3af870082072bac5b286df153903b6081871701da0e0c1bf8a1a8207289c590837d159d03b60b58ac681c7101c1ff9430817f145420c93ec812f44dc5f9409194f22b141c18a068107040c9454037861200da038c40725f6) (ReplayFast.packedGroup 6 0x45a0e3c1c703e641bc08b825f052207e40e183730e12191415a862111f20e8c92691d91f82202c23188da86e70ad4322862120de23547dd88b110b219b44548f9d04be1c2411681eb02a6424499684a116dd0a4612f87dd0fbe16d44588fbb11a9097e1c1837d11a9071e0f9808f10ea41bc5c78381022e33444588859056a1914310866d1282161c0e18fc1221100c6384822d0c8a0ad43108fbb0d7e22c4890825f0fbe409442c86a50d92071c7e38293107619b4231803083e72a9c0f9906f007907ce0478ac3110a18841c68473155e527c54d408f86e6023c08b906f007a0b941e0408f86e6023c08b837d070613e2047c3b906e60ef408b866f038e1b6c32c85a31216157c1168645056a023c41d888920f63eec7e088db0bfa15b4467408f8db619642d181170b4208b432282b50c4216f49d881d903e6023c66888b10fbe409442c8fc7052219b444a8031a61a00c4752408f9f8222b446d85fd119e154404787648cdf045c15a862103f21f7c3f088b111223eec24888d68b47091c0e1928122b6168a1dec3bd056a0dcc310811709f233444588859092241bc5b744f9a0de23521dec22d056a188408b83bd113e235c10492a9119d0ef61168645056a188499186bf1162097c42c81c3092222547e08b9886e719bc1b986d90e0e1a041de86210dca1c341168645056a2d242c5815504be53cc0e188b108c63f0459543bd845a0ad43108659077a0554a7988b110b2124459b43bd873e0ef427c470786e60df408b46e591da045a340c37306b619bc11682b50c42091c3308897127a0e7c38784f886e70f145b7866f056a1884248888920f60f141b988d48cdf19bc01e83c587160f12337ca8305ce0f065538643110a0e043108155255229ac6888aaf116252dc92841eb83d619043218fdf17a907ae4548fe31f3a1884330824710b23f7c3b082a1001e0f041ad822f03d6045c624924d029a0e7422f81292836068421180bb0cde2f542da8aa68cdf216441e8491097e12d42278ffc83d73e74310841b0d0244142de92590b6e102c0f5866f09211a068ae8bd48cdf0abc1178fe30cde2d5c1da886712b625040a6812104aa06942b58be88cdf08bc7ce862129ee19bc239949f16550f0631086810922441415782b50b7a1c1c20d83c1171e2c7c2b28c9a8783196c96483c1205a032c3724707871600f2340cb6f17aa056c8378b3720a64254553466f9f3a53dc5a083910d4a424a304c22f0c4a3fbc2a4880b1162262435189dc8c0f1fbc8ef4225844a045a2dac2310746193c39a443d8b9e10f2292c6ab0505068e17383810a49022e606808b03463de2242c54b0a8e2c9a22ec2e31f76469c45791e709090ff630586090c0e47d4340922680ab015424e436d811e0db2162c08f05da0db2039c2c50ad601cc58c83b1285a0b165ae83fd16ce1ec42da8b630d860b14337845d0cc61bce45d86d7890641ec0b0445d87fa11745b3466f87fa158c5b3445d8c9a2d6a162cb5d07fa2d9c22e8563058911765ae85470f610b163d883fd16ce2d742da8b630d861aec19288230fde45a489586af06f62b4c1c18a2b058a01cc58c8ad3029a0ff45b387b10d761b0c22e8b61073a0b641f0833d0dd23db433742c588ba2d8451582d90f620ff45b38b5d0b6a2d8c36186bb064a208c8b4814d225614a40398b1907262b341d882c507c20b2c1a780e3074d1b3e0598b7e8cdf1bac181850d02121b3a162c45d16c20b641fe8b670f622d8c35d86c300e62c6409483b103420f845ad80bb25460cf43379199058a1ba2367c2d90c5e260c275840108d22dfc13a80af0dad16d622e8b6100e61bfc58c458d82ba1caa22bc5630a8e555a039c3fd16ce2d6c2b2845702a61ec484888bb20f622f441187f50d960c1c56986bf1f7628ac31a80731fee07540e9858d0a86555c3918b6106f60b6486c8b630bee52e401e85bd0cae5244497918500e2386461c458d87fa2d9c5ad856508ae054c3d89091117641ec5698fbb145601cc0e981d5038618d445e86bf117e21642da8b630de6165c20090d916c2187424886cf071a0abc1bd8b5d011e412c1b68c5f022202cc2c646f38f6216f42ef8b4f16c101ce1fe8b6716b6159422b81530f62424445d907b1f7628ac45e8823117e216490b85bd169e52e45b0807316c516d63d886bb10461fbc1838ad323520cfc838906d0605115e5ad85b50f622b4c35f86cf16c2115c3d886bf07fa2d9c32686cb0aca27a433185f10c4a22fc515883d0b9e50fc7cc892e8d9f0ff45b386cb0f6218744f445b588ba2d841bd84570cb60ff45b38b5b0c9a1ec456986bf07060b44515862f26ce02cc2378b63067e159448085bd0d2a520c268446f8ebe41da22ec3fd16ce2d6c3d8861d08b9115e22b83fd16ce1ec45b0861d16b611761c694ad16b9115e1fe8b67007a0e943658b5b0c9a40dc45e882308ae16f42ea8b6329722b4a22bc307087b18a42cc924727450ff61fe92a916b90ff62b783fd1efa2d8c5b08b5b0f621aec8a1874f00790ff61fe875316c10ff63aa83fd16ba3fcc01e87b115a61afc3a78b5a87fb1b3c8e643739f76045a174d47728f21b92124cb8f087a2e2a093c19b06663f5c95a4029805e00a40938c34847f090c11f837506e6184412282f105d20ff2020c0410a86198442f85470a962df422b8b668083))) (q (q (ReplayFast.packedGroup 6 0xf5c1e98e3f1bfa03fc6e78199033a350c78680d3011a04b40cb80c12382389c3c9881709ee3c0c00a84e31e01065e25684f71e0504b61e983d701fe373c71f819d1e1a15e478440ff87a60f5c6fe8e3f025a065c0cf80ff1a85065e1eb83d3022a005ca3e8cf4803705bc98c8d8a802f0ed41eb83d31c7e03641ec8f0700360b6c1b98f0d033a065c6e38dcf1bfa005c68343738aea15e47858f0909c214cc6c58e2725ce373a00dc0ef06e63c342ba85791e163c2427092cf1b16118400d43738912091c1b943d99c7e0f640cf819d1a86371c2504591843e1642244c19f032e06746a18dfd1b8e4d3442840958c2e18443058489012911ee23d900a893f34a42d7849f1cc65142337c3e300820f9a27cc56f22ed131e325910a87bb19846a942f191de0bc449f83a312b10bc647783a5073e25e2026c04d084a40642c442458756056c1c58375048a4e2c17882ef28e601621e1c3c301990f66786857b1c7d049e1ca8782808313e4263838b04020104168810b0e1e157c1bd8127110a1b0408b412785a20b64085855f024e280c1d1866e824f042c16882d91f26157c1ee83d9079e0dec31293b50e2e2a0c08b8fbb189222c40a687df024e04a40d044f98402131c1c5804105b60b4416c810b0ec61c3c2af83d9079e0dec27c8671128a1b8409490bb1aa919c636191890e5a1a6c49a44f98032157c33883ef09f21cb434dc2e11f6113e62b584f88ce31aec361855f0c4a4ed499089e90c8e3e3455186e12175131e1c5820100821c3c1ee83d9079e0dec2af810b05b20b4401e864f05b615ac26388d511a6238c2aa88bd200218a432f81eb11e5131e2638625145e302c51644c7a64208265bc838d16dd08061c5820100820b4416c87630e1e082451c8adf007a157c2b58b7316fa1c1c3a8420980820b6408582010ec6254416d82dd05a20f741ec83cf055e0dec80082090b0e070c98983ff08a3044c6554209940e297414781eb1451080602082db05a21d8c1ee83d9079e0abc1bd838b10be21b4800884b051e230c0f5c6e124f501063b1870f07ba0abc3d881eb04021d9402083950716209c42f822f108212444448483001e15ac40c84510d5632ec629857f082901061ca876303d61ec4100876504120dec35d94f3116221643b187650e1e157c1ee83d9055e1244526838b0ad601045e185870386131c23084c321b62fb42678fc8898f3f045ce42098ec60abc5ea838b09222e3c813811684031c3c3b183dd07b20abc1d488290d760e541c58a6317162c44117858703862f44414855f0ad62f942a3878b0ea2296455f8fc10836387c6cf8b53067e3c1a0f5c70f0f62157c1ec83cf06f607ac1d482010f2a21148378129288a554c1ca8555103e0b8414e878311764ee40d0420187160ea435d870f0ad61b0c3b1855f06f60e54104820118162db2100c0190d761b0c1008a590412151c605803b166a0f0620d8aa484132ef4528862513d10806848864711761a6c36b904083d71c3c3d8855f07ba0f64157837b072a0e2c3a5800f0ad607ac33882090d86512c2e285bf0b8e43d445f8859040218843c687e300de511c3cf42018046124425b84c71206241c702817f0401082632088dd11aa235c467862100620f0411782090fbb106c44f41eb8c82187499081170d7e334434d88b10d9221642488a4903d62f1a3a5c5bd0abe0abc1bd800f0ad64a4c3388ddd22a119c63a588dd0f2e512c25f8671117d1d2e32086212aa2221c7ce944b0cc6235446b88cf0d4a1d2a3d8c3dd07b21c023cdc4c3097e1f523cac84906f60e541c587830e2e207a3c5c8290c4a151c8b188b1182e2f423b2c61d0c420e54413476387ba3eb2240c48127411cae3ca872b21e91d4e6ec92ad1b2d1d0e71f8e77100239fa39acec900963c3473e8ec91a1a04e4103872b806a1c72387c3dd079e1cac0bc817f034a048438780672186011463e470f879e1cac0bc81a50242069c1ca83dd0ab21cd403584cf0e1d1cd607392251ce60b7c69c8c7d043e3272395c3dd0d0601148768c5c8e1f145463e470796fa151c42f421d843a233c2a288da8dcb054c3ed837d0f09129e7578d471e4e3c7c2538aa486ef0ddc42246818702344219ac11109d100862ac802083eb48a419a922703ea0bb412080c28cdf28d41b4811682c3215c45a81608cb3152c49445e9822200ca2d1c4af08164faa2b6c547090641eca50841489f3281c4fe879f181627fa246c183091a061a250c0e1035a1ee482e808509420302098c025026239c46bf8ce51a5a4c643cd87a10f1e1e2c97584a189764c32098c0250262310c9738da488e7248400c80ec84bf097c495446382264f12202c14504420d642028052877b24bc97b9366875b419422784150ac214bc355836107210da639788bb06fe471c4268368838f1aac353887a811f00c446e8661011e28fc0e38ffd0aa24aa42678a490ec20eb20e3c031038e280a047c03111ba0554501949f011e3ff20e3c8dd02aa023e3a78a48806300c40e382b5110a023c2f48004811f023c148c6610ec1071e04786610ec2091c0e3803105221984a80800a8063071c047837b0716117c1de8641022e0f0445b803100790f0644b946111a90a46330808f0ec20a421dec08f038e117c310887515862e3c9b8811686e748949484291800a0f8c1d581f384be) (ReplayFast.packedGroup 6 0x3fe0bb817d1bea04d46bf401381fe00541e783d7000a004c17a810d0762083409c8009077206b43dd87ff068e0d2c002839d075624842398a0b11a6097435d91fd12aa1544a6540ff821a0054009820d079e0f5c00282f5007204e400480ff2032241446883810756244a07fc41f002a0f3c1eb800500260bd408683b1041a04e400481ad0f761ffc1a3834b021e1b1c00a83cf07ae001417a83b9073a0abc1d5892108e6282c56c825d01fd043e0898066821b043414f8193019e0ec40cc819f021e07dc01591d6821f04340cc819301b2005400983cf07ae001417a812d19ae33b40878cd8825b54e4086c0d3076200541e783d7000a004c17a800907a6034461b8c15076a04bc69d812d1a3604ac74591f31a2a1ebc0b7810d1a3904be9658219052e49dc76e412d87ae06746b1818f1a3a00241da83ab259630541e7800501ee05f429f8d610a462552087c1e123e61eba07bc48d030e09bc912920480371f1c82e82f504b63ffc052401387620ed41eb80131d02005400483cf000a0eac00d800901ee48941eb819d1d3615ec9488e9681ef00541e783d7000a0b7416d80f7031e06640ce810e81ef0eac1eb80131d02002400a83cf000a006e6dd830d01d9004e1d583cf053607640098015027200241eb800507720e74157892101da1b2c00d810b03e611cc01e864f282608b47a0401b84320764157829d1dba0b7c6988ce901de02141278e972a2a15ec45c401387ae318400483cf000a0ee400d835b0026086414d83b103ee07f423981bd025e0236495811680270ec41eb8e81002a04e400483cf000a0f4c1f7830d1b76063c0cc819d1bee34c474d936d011a034c2bd80131d2e03ac08782db23f1006e004801507ae0ee41e9801b1d020ec41f7830d025a36ea00dc3b107a608641e7829b03b20f5c63080150272002400283b9073a0fbc0fb81fd037a03dc6c0812f02ce488c0c9813d0035059ea8b8a0a825f1b4435c412d833a0eac0c787011d36533422140f785ee0afc4fb8a1901e603dc82986cb213100261d5800881ff171474a401b800a34c417a838510221f2409691b5035e521469d4017800a385c17a838510221f2409691b5035e521471240138f7203fc82e80a519d100261648247002a0f3c1eb8005025e04e40048013002e0bd4106801b035a1ee43e381ce81ff083400282f50f721eec82e87c70ffe04b47ff91b5068e06bc0528ced060e521200dc013001204bc16983d701b2006c3eb8cd7033e479c02fccd50422342200dc2c92546004a00bc01701b203fa00bcdbb032637dc09c8cdc8027002400a812f02720b5c1698247079e0f5c002801b00be0c1c0098d31002e04f6069816f035a1e1c1ec4013a50a04e401c82f5041a0d1c3fd87fd1006044c3d387c700a204b420f80130ef6034c5c38d1a80bf006c1eb9285001200540978139048e0f3c00283d300be30b409e803905ea065c09580d32032107c0898068827b36ec7408d31061a104202fc2c905a6017c0fe412d85ea08340e4405f8036002416b82d3022602fc028401b80120054097813905b20b2412383cf07ae00141e9837300361ee40d68e151c4230da00dc307000a1e743e38c9f1ada360418682f5041a07246c181af03ed002600a812f05b20b5c16983cf07ae00140048307031e06640ce805f021e04b486082670036004c0d88df91a763b246c188e9135104b600a83cf07ae001416982d7025e0024183818f03320674087803905b2017c6169285027204fc0288515083e40640699282821f04e46988df7025a3a6c695813f0af612b40288e97086e3a4a02fc19d0332063c9688297035e006c74d857b10e2133c74b401b8272091c00282f5041a07243e387c90f96533443887b910221e840d68387021e034c70a8c370cb234540be8533041d002600a812f0272091c1e783d7000a0ee41e9800925a206bc00d82f5041a017c0e4401b8e02059a004c015025e04e412383cf07ae0014616800900361c446c04009802a0f5c616812f02720b5c1698247079e00141dc813f00a2107c004813d06921b8c0b3c3b1031e0674a6684211d3504f63ff87bb033206b40698d30801304e401c82f5068e1ff43e381c9236a002496280d3033234ea097c3d718aa385c097813d06520cbc35c413d802a0f3c1eb800505ea0b5c16482d3048e0f4c0c78199033a37d46968e7d087e389447d91b51afe1f143e7813f0f1e20bc02881670a2a12a420f94891cee39c497f813d1cfd10fea4281fd035e48b46bf813f087e0142097c01507ae385c10683cf000a0bd401c82d905ae0b24169824707720f4c1ce82af1b6a01240978489060e37c41868297290a06bc43881c90f8e1f243e587fd10221e841a58387070a249400c8d7f162229e457681130c8a187402884ab083e1ccc3bc88910989122600a83d71b6a04bc70b820d079e001417a8247068e1fec3fe87a70f8e07240098b8687b334c4a8e8ce886e704e41b982f5041a0d1c3fd87fd0f4e1f1c0e4801324422e1c6b643739b7634c46c080d3091d006e17a83470ffa1e743e3801a832f0d1c3fd87fd0f4e1f1c0e491b500262e1c6e1412d9bee34c435b8d8081ff4a8c674401b839246d400992b11b05005e70b8dbb1a62126c6fb401587a60f5c71f801719ea00540c9818f1a86371c6e780d3035a1ee43ce801a802b)) (q (ReplayFast.packedGroup 6 0x5cc0338dc9290612cc0c881fd006f00dc076401782e6381200ac0450f46006c02286b30dc21b7427f84e909d605dca8581590a6a0fc40ad82dd02ee150c16d82d1029a0b64085813107be19ec34585950116005c006895508e63f7400a401b808a0b64168810b0012402428186e12716006a01ac7e7126a234a00dc57700860034490847301da0e9401e40179a4e05cc6bb81950e7a1d9c6218047193e1e843ce8fc50f7240d46514015801a24844aa91810c8e193c48a91e502a5004e03f82dd01c500360f9808c80130ec4006819d0012004c00b826b07a60f5c0908069083e1cd410f82d702d60ee4a568423001a06741d58009002e09ac090806907720f5c10f83d305ae05ac28a94ad0026107c39a8199250a0054210841f06860d04395844518f9005e01a800d0012087c00b8533033a06641d58015079e0f5c00284f70a9e006c491833f04bd00d61e7800d031e005c004821f076a042c76e8025830613840c44017801a06741eb818f076a002410f83cf18fa03bc16f8017027e0de200bc183091a37ba009c29b065a491a006c0250012005c13582c9048e0f5c00a90f707a600d4068800d002633946968085014a1e243d5811a801b09ac1238b97001a336c183830d248e33b2006c7b920ba1edc3d380a5001a02145c38307248e04aa01ac0250012005c13582c9043e00541e783d7000a00d402d803901b21f5c1d8819f248e33b4186820500bd00e61eb8009002e09ac01a80dd00b6064c012826505ae0b2400a90f7043e0f3c00283d318aa004c6fa8e71040a03e46bf92ed019a084404e84d321e900d60c980250012005c13582c9048e00541eb83d3006a004c6728df501f24a9481e8b86806b00d466c8fa3242653846764035972e1ee482e87b70f4e0294953800d170e0ec418692471bf10096004801704d6091c1eb801521ee36d466b80d9035a1ee482e80a5254e02146d581931a35005e00a83d7004a00e46e18207009636d400b8cd701b200d41da90f70012087c1e78005035a1c743dc841f20ba1e740248d1b010a030498684b908c2379407793411bda10b49b58dda809336d40c98c51033e36ac6f589a91ada051c2bc8de680734a04004402580124a0400a8039040e085402d8025076a005c00483d71d9633b49a08ec3009234ec5cb80850f72417497a85931d7501261eb80150072081c1da82151d9631ac004821f01ce0b7c136867721c900e601283b5002e0f5c00a8009043e0f3c002803925de489416f8c5101de006c87b8307061a491c6768ec3094234ea01cc02500920ed400b83d7002a43dc004821f079e001416e8039060e0c349238ced006a03645cb871d0f72107c3ce8051124a360c0a38ec5085e10cc76193411d9500e61e783d700360012012c3d700120f3c00283d30026006e1d583b101d9005e1da8017001200541e783d7000a0f4c2c892a300360c1c923812b004a42a426b402581a600941868ec3172e1ee43ce89251b060c242c18ec4804b37940128581061237a46b6817705ee49b46d5401b8012164495183d7002e00541e78005003630ac26b92570736370c1038de5004a16041848de91ada05dc17b885b2441006e0048591002e0f5c00d809300724d049889430807330dc66d401b8b22006c26b8c37242600e424783091add00e661b92131e89006e60a849b1865005e1eb801521ee00241e98db500260ed42c892a3007234b400d816f1bea03e400a8b870f5a00241eb83d3002e4bb487a8593268239844098e70803700242c88015079e0f5c00d800480730f5c0048015079e00142c88309003735fc0798de1002f08541038e7f1c4a173c1cd4013860e40546f84009802a0f3c1eb800507720f4c004801318aa385c17a820d01fe0174030801719ca006c6bf83b1007203dc6da80f3244237c410c829b03ee0a5c0fe812f1dba00ac3298e71090210a4730403980260f5c1e983cf0772005400480ff00ba018400b8ce501d6015c0028e1705ea00e462a8e770e8610bc21584251ce2398473492cb2682025433a91eb08f503de00a83cf07ae004c1e9801b0772002407f805d00c2005c67280eb083e31540a1818f00d6014407b82271ce210c473f401b8762004c1eb83d3079e0ee400a800901fe0174030801719ca03ac20f8c550036043c6f88219053607dc14b81fd025e328476e802b0ca639c40a384810931043e1eb83cf001200141d580ec8037004c1eb83d3079e0ee400a800901fe0174030801719ca03ac02b841f000a385c17a8039027e01441138e7f0e86109c27b8e68802f385c106800505ea096c00d87fd068e0d2c1838017021b0d6c23940ff876200541e783d7000a004c70b82f518a600241dc83d3073a0abc07f87e31432282400b835b08e602340858a130c821874a7b88bf204a216433683b513ee52f48dc84a3141d03fe07f8015079e0f5c00280131c2e0bd41dc87e7100e1b2c12e8c5300120e7415783ab076a234c4729429126a193c7d388bf0216409442c828b237219b425188e081ff004c1eb8e17079e0014125801505ea00241dc839d055e0e0407f83ab076a2484076803d20a622fc8128293017a248a07fc3cf07ae00141c080131c2e096c672801505ea083400483ab122603fc73d810d28422552086c3cf07ae001438d83b90012248407686cb0026385c12e839d26ed) (q (ReplayFast.packedGroup 6 0x40ec045403f8e2a220c1778fe907560e2c01f40a58dc6023401580a506a2151c05a8623012a022c0669139008f011c03940cd8056079c8b68a80816b00ac04685470182031c05a837f157e302c55240c7811a44fc01540c1811a00ac5888feb15e502d601588ed129e2d4a031c39500c5029628b86d306a20d541da80a50182405c3be80b481830d5c1ef82cf046609ea05ac2a308da3c1444140a5876a0d5c1aa83510da602943d190070efa1424220828c814b196c1da8419086a01ac06480c7245211b46a08105024a068204fc38b047d0216042802a812b011c5d94093872a016a046d4ad013e294404683ab012a2f94049830700562bf41c1838b02b6421c1b8823f155a07fc7558bd8813f51cc0464095878a0236a56802b16ee0254046837b0702294404cc3b900e10236a56809501260c1c04688a91fc6450c6104095a95a2ddca568be5012600ac8b68afc812752b459f8093012a41bc5bb409597ca00ac57e837f011a22a47ce85b5155a106c5ec8fdb1779024e59f802b07662bf48378b7706fe00b2046c02b2902011c5d0408b808e2b9a042c047147901d62af91fe80730ee41c5815b007101861e08a5880bb0ec4a17405b87d200241f1404f9cea0dfc1c08a12808f011c38a909f1f8220dc0af851718d1011e3198fc1213e10242ac88370446111c27685170a3231d402886dd016a1274309845908aa058c1e5402b808a00ac1dc83b10b1e0ea428b88291092016c1ce83b51086193ca4e88bf103e09340a694ad102a0e4c42a82310012011c1bd88370fa6528c3558fef0c36189c3c190550e82015c027811309ca01440598188809f4304059804f1956014202bc5170da64aec2738e2902fa43ca023c02b073a011440f805b07720ed41d888291086203c424402b808a207c02e83a90056011c7ef9143101a210c01688490d9a0cfc464402da28615bc7d6812927ce340ca04809900f200b41ed83c8808f00ac02e83a9008a207c02d94ad102a20a42c78761054219bc4648127067a511c35e822f1086106c406894d108a11fc480862700ad00ae023837b00ba0ea4022858f0ade00ac145404780c20dec022828b008e01c62b7802a808f04a4183805d008a20a43b0893108fa262c16982d7008e1d4c0a28051096610dc072406180ba0ea402291430b1e1d842d5828a80bb018402f8829008a19bc1a8848b0a2e0394701805c80c3017c41486d3008a0184245847d02520d44aa985d903b22034033c5172065018628b805f1052011440f805b00c22324093924d0ede4c6c422406180c23c4c720875d0afe1e4478a406180be20a4a568815072620d442a8045103e016c03085430ab21ca43e988bd231e528c3f7814d06be1a8403381832576028c1fb837708e1019e0228109022605f4464828b20aa0a04034833d273a09ca030c045127238ec27381110226133c145840300c5017e3aa84f880bb133c2ac8f54808751cc021405ba95a20542b0884480af16f484f87d280970ec4199811f050101262e98070808b056ca3983ab0716010e121803f86ea3da40b4402d807e010c2bb802d1c8a3c9c2ba8f2502e63634022818d23ce3742022cd45215612b478e402d9eba1d2436c874d0cba15dc01f804312161d6c02593e7215601141ef8ff5077e34cc6d4804900590116021857712161d6c025804507c1012e0c686d90e9a18146648596808b00fc25f85770db21d3432e890b27ce42ac8a784a70af601d201fc57712161d2436c874d0cba45e43ad8043007e0f7c9ca83bf031a13dc0948ff51a6636a402280491e2235148748a7d1d5901262bb8d0501c215ec0b984df1b223ce42cf8ba2808b39347218e1b1a4230ea01fc577121645e43ad850d00860f8419e803f008a392c670857307522f1442286c50d763e92022cd0501c215ec0b98e6f1b223ce476b89a5042610c45d1403f8db21d3432e802b0aee242c8bc875b00863b4c7948e451e4e037c10985751e4a05cc26f8d8d17e23c64099842d007e26945d1403f8426037c04785bf133e4062016c0751c9500ae36c874d0c221814021890b005600b49f5901702ee39aa016c0470a3214541f08275044202cc028402b8db21d344858c41007e0114016802b05a6011c9f59017083a10ec97d40478a321454034404580861b643a68c41007e183c0e980450a320b4c16b806913a6367429e850a808b45e436c874d0c0a010c485850727d6040480b8033082e3ee42cb4043834e450c0d28129007245e460d9195078500e648790fc806f3ca479885831c99006e46688eb12aa46243f24015a29a0622009c041002a0114168801b0026019c95180370226149a01bc2db05ba014c0c1401b802a002416e81a102420be200ac2d105ba501c16e82db008a005400d83df007200dc27e8e0502e605dc09840398d1a1a1c33e84370d22014c2ac89692a1500de63e86830d1a1a1c33e84370ab21a4200dd4ad001249e400a804505b20b4416d82dd003613ec27e815b00723724021811300ce520c79a8389006d010e277814b086900e616e817302960be200dc00907c61a2c33d868524f2005402282d905b615c40088559013e18649cc9312802b002400b801524f21a3c33e86870d1a011408582db05ba12cc776869100a646ca00bc7572671005602282d905a20b6c004801b002a005c1ef815b0226) (ReplayFast.packedGroup 6 0x2dc439886f0c0a16fc156850b0a0e405c21c812c855b045409488c505ce0ab2179c4bf0c8620f442c912485bf0b7c8a1803105b2294a16fcfdf05b6450c01882df05b22922038c39500e10b7e16f850d05df18742a3856d0ac212fc8de42df889e450c930856f0c3a15b42b084bf1072168a05bc3b91f2d01962ac80b71be6044c03242dda196221a16dd14305420b661ca809885ab2b0c9b88b8e858f219416341b182aa1c8a04ec07305ca4d7a04dc09d2686026c0d842d3844e004a168cf6303410a8e0cd846d054600e4378401582520052165c1550e3d027604e9342857f1f042fb87a8853b089c37a800483a70ed417940638ab202dc6f981130222018c28f840309cd01562ac80b70c7648d47e084090222074c02a408f811e0a7206dc0db01be3392153c6bb0d7a234a07ed2a101fa53e2150c03111b90a7e1f7878d00322372047c08f128a0ad41f780190f190a7641382b510d90a6e10987ec8533004c19d429787ee3072149c1cd2972070c136428d915e038432f428b8816095213bc2c90675097e1c79400843f02bc0b1413d907a409409e810b0816440412f40c1805a03840e780510b32087c060427389d2044428084e684df145c41b426d8b7a05ca135d39925020832133c62329e10076153801c8117198404540998cc20262038c66100e10916122801c84cb198424f4017802e0072009c0130039097e863801c84bb10f400e42498cc2092212dc3bd0039093e1fe801c849b1b3c00e403f807e0072125c2770039090e26e801c847f198414c423387f20072113c6610541088637f801c805b00b400e42198b860072030c66100c108562ae801c842342ec00e420f9ed6007202cc059003907b60f6801c841b41fc00e4207a8620072102c88d00390806817801c83f707ec00e41ff881e00720fece91003907de330851c83e7444c00e41e7a7ba00720f0c3f50039073e1ff801c83933ba400e41c18cc23a9a0dec6611ce506c633c801c835f2dfc00e41a3aa8200720cfc3b700390676330893083330b2c00e41979a4600720c9c661278d064664b801c831f42cc00e418da91a00720c4d0cd003905ce989801c82d7520c00e4169a7e200720b3d3670039057ea4d801c8297436400e4147970200720a2d0c50039050e9d1801c827f0b5400e413da87e007209cd081003904d6a53801c826750e400e413191260072097d3df003904b6330938e82574d8400e4127a6a20072092c8810039048643f801c823721ac00e410f8cc217aa085c5cf003904162f1801c8203178400e40ff8bbe007207ec5d7003903de2ea801c81e71d7c00e40ef8d120072076c673003903ae32b801c81cf194c00e40e58c5e0072071c62d00390386314801c81bb198426c40d3899a0072068c75700390336265801c818f1a5c00e40c18d2a007205ac6930039027e34c801c812b3e7472e408d8a8e1ca2045cba902b60e2c1f1905b2916540c1f240858062280a041c5610ada418203fc6a5090d01961ca806480c318d40e0404f8c3e0c8a023c61f098900a63708028807f004c23740398656020a016c07f01c500ae226864f20c622ec241852b0d561a9c1f5402782664b9200ec03f0ade011c01c802b189a0ea435d8fdf010a450c016801d148e2cd45b694631549007601583a90d76450c046801d14022a0455a803d22e6068a00ec085011a00ac013804f0e4222c44548fe314e20074519404f809e00aa016c3b90056013c0164027811a00ac01383ee808f00fc1ca8098807f0234015803f07521d8435d80610182011c4ed89df16222d4c2a380c7297241c4288808b17160dfc8ac8005077622c44578041072a20cc3f7800b010a298c0e685ef04a6500404a408b807e0ea403080c1008e2c44015876102b63fa42e58a62808f00ac35d808d0116027ca7f85470ac6468c38f916906fe02140a68fe9008d027e04688a91f3a424c01586bb011a151c3d985ed166a006404f408b811a022c4548f9d264e1eca045c02b22a6022a030c03f011a00ac0668b110ac602d403040cd8056023401f854720de03345c5837f22b222bc3f788b110661d8400283b104020e54337800b010a298c19e89e3012a094c230844d1cf211d2066c02b011a41bc2b18061117640ec36b837f008d018604683a90ac61ecc85b90910c9e0182063c02b0d76023444e882320f6454c04a8563064903061d486c322de2d4a01fc5170dc60234015803f09ce150c06680c116221afc2ac871f176622c445988330ee62f446cf856124ce3c3c5fc8589085604ec28988470f76403a060c51709ce03342a180c10a2e139c2a184eb019a02340158feb02121afc38f88a91f3a031c1bf894f05ca125c089817f067a2e0c2b1872921220e7452c83e10bb601ac55240c780561afc2a1809f80561c7c4549065011a158c828814d013e031a066c543011a00ac2f685f10c4602140458095014a0dfca39855900e502962b180d0807f023401580a5007e03342f685f10c46022c04a85470ac6011c1bf80d1a2b21b5c45488bb20ca18dc33140cd807e0fdc046802b019a2e2c5888547247622c404a883324ce2f42066c517011a00ac066808d00561afc2a385630e3e22a47ce90911eca2962052c03f0149027e046802b0a8e158c38f88a91f3a42443948a59073a027a066c547018100fe07e803e816b))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb499188b110b22e744598773107a26444ca86e3295a0c7405340a580c20294022807300c22bb41bf809d044e1b8c99188b30ee622c442c883d13222654a568b9d014f0cc45d3409d813a0914039409d80c202741728aec813b0184576809d01e6029c07380e500c22cbc5db837f0cbe22bc05281b0814f018404e80f30d7e0dfc00980a714860e5406788af0362150c18e8537263a532c22d83390bd1033e1d8801306760d3c19e80e5072a1fbc17f81c302421fac05983a7039e065c2cd8f470965029e1bf8061045e1afc3408a6b1162053431282470762033c7ea8ba6810f0c1413194d901ea021c05340cf80c21b845ce8211182e2eb204ec061002602740998a43230608bc067923b115204c45d685b9173a4ff45d340cf80c202740998a4306b6033c6cd820f01cf0184597918306fe2edc146812c819f1afc4e380a5a95a0c7204ec6bf06fe01841ce83b5153e02a40028395230501ae07580f3072a08140b38219252d010e0ad804280c3011404e807300c201ac067841b0b7203dc07381030a8e04145cc8ae1172a1b0c895837f22d6191c29480a4820b151c605837f06ba154c08b410381ce05541b78b9f15c62e4c848837f13d222f43038a3a81ef158ca6740cf813a01cc030812907460e74067855f0ac606940ae8a98819f039c0398061074601ac537837f1536033c45d90b7152d033e36b94ad153101ae04e86d500c20e740948517124e0d44110901b2aa60cdc13e826508c6179461385e718ca1c2c03592bb02fa4f0a030c0e700e6027407b836900c21634571865904421994570406181ce01cc07b836900c2045c572919d117e216408180cf0c3a1daa067c073013a1b8407380f706d2045c8ce88bb20f604141bd806115ca191c45b8a0d02aa22fc3ba8859117a208c0938103019e4a24200812305da035c23480af035d048e0738073013a03dc1b4806115ca191c45b8a0d0dc2045c8ce88bb20f60414009837b02aa22fc3ba8859117a208c0938103019e4a242038fd90c2a09341cc4105822e1b0c073815503624d7449482e1111d033e287850d0d86245c48d809d0dc20c1c07385bd0dd2462c7cf90ef020a04040918051019e14c2081c0e700e6027407b8369022e049c286806115ca191c45b8a0d233a22ec83d86e1096e15f480981b106f6004c08185bd02523e7a081d28902060724200860d043d049e0738073013a03dc1b4806115ca191c45b8a0d022e46744608773117a208c36181550dce16f42df92192512100409384b7020618343088fd902c60b84057935d06f606ba093c6e101ce13042c28ae30a860b1444741038026049a030c0e700e6027407b83690e62045c8ce88bf1176216471b8a0d15c2040c1488b4f097e17e413e85bd196e150c494928900c21004924836c8207039c03980f706d22b8408b81550206150ca1089288207039c0398369233a22ec71b8a0d01ca193445f809d182238342f89427027a29ba07bc0f7013a01cc07385630aca040c5ca900311761cbc2dc8ae28207027403980e708362e6454b8f7f226a2b8207bc55f0e32027603980e7013a45b407b94ad15c503de03980e7013a45b407b856715c103de04e80730eda23043b988bf10b220f4073852122da006408b89171236196457083310295027604e807301ce2b241bf80f7090a2c9c3778b2481ef03dc2b28b2481ef039c35f837f06d21cb41ce8a7b164a193408180f70cc627a445e86250fde477c1f740f780261b0c3648b2b165203cc55d80f70319040e592864d01ce1afc891866b0d9233bc59485bd0ad60ba2073c10301cd05ae13e879b1e99040e3da82bf0442004c46d86c30d7a0bdc45f88bd0eea208c08180eb075e07d43d4864702d60cf46cc833b03b24a0413685a682d7040c3da82bf0442236c35e83af05ee22f441186c3002603ac0fa86eb1ae214342de84b3202e081a081c2f711763ef417a87b5057e088446d86c320de01cc3e88103074645f41bd814d05f205160b58013076204a41cc81a101d2051217cc2f711763ef483780730fa20e8c3da917d029a0bd415f822111b61b0c28d87a502060dec32788bd104622fc41e86bd00260b943d48c0707623a3c4508129067a1f340d087d51ae214a405d92a30b7a12d425b81c885ef0bd415f822111b615543ea42bfa0de01cc3da87310c820bdc46d82910d861af415f837b23121f441d7866f067a0be417a890085f316f42df91f50f510afe17b88db0d86190417a9083057e22fc286883d295a1f343ea879b27ae12ca17ac5650fa90afe17b88db0e620a443da86bd0d86420c45e88230dd60cf402d40e78f820be4398830911b6252ca3990870fa2193c82988bf10b20bd43da87c120a622f441187f50d960afca5c833f01ce16f49d3911085eb14ec3d282f50fa10c260a594ad0a2e0114184430d8dfa0f5438143098f820be43da87cd0d9640e445d8fbd117a1fd445f8775107a0b8c2b1864100e649343d28309022a0c4c19e8b83128616f43e888ab1eca1ea2184c6d30a12102c3ea879b24c90be602283a100e50bde28b901b06a21b541d881290966554c0ec85af20661ea217ac2b50f3619b205bc0b711c50ab67ce925d20a600f209cc0e3027106ee1f2866f1cf60dec19e81bb0b760c02096c1550e4101b6089806c821f111408740b785be1b642b78fdf2286) (ReplayFast.packedGroup 6 0x45c4a782e524760dfc45782270fde0e54042800f076a381433783211a160cf41ac8301083612cc08484f080630a44104836d00c20dc451a8031076a19040aa8559293e003408b8b7929e6089c2b188a70a8e22bc020873f0d521fbc0dd436d86da0dc684383ab0522022a1b6c36d295a2de21b6c54906d90826a39861d06e20184a4f820886e30554a39824704e22dba1b6c66516dd0726124924d03920fba16ac2d5022d072635e81c8805f15640a44017802e00ba068c01701a10b4e00b82d285ab005c16a429d802e0a720fbc01703ed092600b8248844f005c113408f802e023a0cec01703390a4600b8290806b005c01a4363802e1c1a086c0170219025e00b80968123005c0484361802e460a1afc017222d0d7600b894886ab005c4a24353802e31fa1a5c0171f190d2600b904e868f005c59941e3802e078a08cc01702310d0e00b845e863b005c18e4341802e331219cc01713f10cd600b8bfa8667005c4a3432f802e2482178c01705e10cb600b890c8657005c4da4329802e26e2191c01713cd0c6600b89ea8623005c4e4430f802e2712184c01712750c1600b89368607005c51c42f9802e2b4217bc01716990bd600b8ab885db005c59d42e3802e2f2a16fc01715550b7600b8b7285b7005c56142d9802e2f52163c017171d0b1600b8be8857f005c5fa42b9802e29e2155c01716450a6e00b8b7c8533005c4bc428d802e25da141c01716050a0600b8ab284ef005c5ef4265802e2d12131c0171785095600b88c28483005c43a423d802e21b210fc01710bd086600b884a841f005c4204207802e209a102c0171031080600b87e683eb005c57c41ef802e2c2a0f4c01715bd073e00b8a18839b005c53341cb802e281a0dcc017149906a600b8a5682cb005c52e41378a1605940d4406ba2ae01aa08fd4ad12a9035e15784910025032e0308081810213d2064c4491575012e06486350daa0d448338741072a0ec40258e8f05020b5c1a982eb081a1d12064c351075e09da02cc3af0026038407581b90552083406480cb03d207bc09b90bf00b2047c08980d72809029e1d780a6815b02b40bb82aa805b00b402841c985c60cfc36387ef0fea0734180831303960c420e0d49f00c1017602e891082430e541d182e505320cf406780b32826048445e88bb03861fbc7de8303228a38b2053c0a7053106e6120823d29da1ce401941ab8c461894030805507dd005e1dc8016832f0cfc0cb40998a962c748a940178132005a0cbc6c70327077c88841918a9612920c6d24b00c102662b783b9121602640078c4d1f2e18149f590170326165a0c5c2b5045e0bec1b2417d91ca0ad43f140998ade05f404c8dc10aee156413e417d8372026400240b780aa018204cc0b706f602620b3c37f15f502de1e2873102ce017c05b93ff12a905b611782310f3d02de2908167078a15bc6268fdf1f5a02dc00686e5097e113c2b085bf0d8a119420581b927d5059e1e28c4d22864aa40ad815512aa1d3c8f2812482b734dc49140b9807a02e43c64151897e018413e8cb50505052619a83d0827b44bc03041278d7e2bba092c0450079048e2ac854c820b382c7034103898610542b0852481ef156403040e79daa1564030827d09863b4a017c013072a3a3c1ca87e7044221d435e833d014e033c436824d0c2a08ec068802f02c5034611d82370c2e11a4200819125120c3c42585bd08161b1426340cf805a0e9a053c34f072a0ebc11a8135049a00b46374073961a016202fc07300be217ca5680a710ea0a440308819089a0c74261870d11ee23fc420827d0ac23dec65a8e710506214c430918f019e08c415c40cf80c2130c13e8cb50b622104386861f10da095c1da90d502d620e41b185ac814f018402f94ad10320c74039885f108216c413e8561098623dc47f861f014e033c2ff858b188e32942fe85b3109604ec2e880df201e32c414d87ba819f158422684c30e1a23dc141885310c2463c2c2858902a204ec06782310bfa21f406f82b70099033e386861f10da54541da816d21aa0fdc41c92bb0b5a05f40bf836306c233da053c56109861c3430f8f751952139c736828307ee04ec429816d1fce463c118950e814b2aec2b581c118f901ce28b800f00be0a44113807300b6248437d8e671a7901ce02f800f044e01cc490827d02920a440078061098632dc28a806906320f92039c05f001e0a4402d40578c6a4154034805680bf029402f40718896113440e405fa552450c030861f00be01cc2a088eb10de113416c8c4d054201c43cf40738f360184626858b0c3e02dc16d8865089616fc479818b110e1d6202fc79b2286018430f80a700e60e7402f82db1fbe0b1c47a40a79fbe239a039cfad0c8a09f43cd80610c3e1d5405b844b05b20ee47ef86e51932054c35888f480e30b74814406180c201c4416807301a20492039c07100c220b403980a58db63eb42b781290372141a039c06100e220b41e280730f820ee462688db22863f7c2b787d103561ea204ec4d1040101c604e8c4d02aa0f1403983b90ade4aa47ef8fad002e01c416f8dd503723b349f588b108161dd488a8b9f04aa2e5204ec04500e6027430e80611322265457693231162216405283951486003c5ce827d09222d3c15e82bb0b7a029c5db82910b8a3fe4a5d8666814f018404e804500e6)) (q (ReplayFast.packedGroup 6 0x1e343658c9b0a2e113c25f8621004622fc157883d10b212bc334840b0b7a1694493827b05462e0a02fc39522ae0b24030879b063e187c2268545014650044198184809f1484488802b0c82001c02783ef0f2e1b2c1d08c9b05ce113c25f8517107e0e4c45f88bd01762b3442c87f5095e102c493811506260c5c19e81d91706114c9a4404f8c8208bc02788e128be2312027c22f0c421484488802b0c821c24003844f0dbe071c02788f50da6196c1798853204604f2027c22f0c421904384844f038e12fc1da86cb0742326c8998899004613548c388bf06f6053415782510a860184a5a8187298636e42028c588057001c024802b118e049443786cb0ace525447288bf117620cc41e8fbd249a1e7c03180610c3e12f412f828480570124003802b0d4e1b2c36488c511ea50ac45d8483294604f2015c0490c8240dc45f902510b200ac02f806f1266492c027406f8c420ad424888c504b221ca02fc007048e018c027c061089a187c320903711821dcc45d8483117e216441985210e12013a015c0490c8240dc46087731176120c45f88591066148438480070056091c03180610c3e1134027c9110f3615141939187112a493c9e680fb0b1211d4081842d0d560adc09d8089120e1dc2015c6410a42012481b88bf000e20f4488912f223a018420582fd0a8a00ac3cb4049808a078a004c90902da0d92003c2910116017c003804911aa0024a4f88cf00aa0a8446e800d0c42523c117889711ae1b7c3ee40098522022c003804911aa017c0378805009e221400483a302d501be030861f0522022c003804911aa017c320870911ba08bca5688cf043a158c226818510ee1a7c03f404f80c2130c30f82910116001c02488d500be19043848395012620141f28885076208c4776948b112e0374a7b8cb5117e3fbc43b80c9119d0126148808b00be190438480070092024c19e804f073a0ec494780351dda522c45f86bd21c61434a56895319861f6402a8ddd02a1013e1488049072a0f9415780b705220124402805f0d86022c32080070c3e130c02788950046221c2af8f9d23fe4a3c46683a311d50126148808b00be001c05f80610986035c2de85bf021e002c05c808f012e0ed403792290cde0124415948b0b32037494691cf1f2902e6148808b017e14ec03084c301ae16f42df80f5020a017c36186410e12001c05c91f500de054c11782e5295a232c2b18545089a071c2fa40b9821e0a440458007021202e2087c291011602fc030805f0d860abc02082d3009e047a084c2910762022c05f853b00c2130c06b85bd0b7e03d4082805f0d86001c08781090f3d043e03084c30522017c1d191891e9a0dec0de83e482130184261805f0c82080ca56806100be1904003892d11d6158caa4844d00fe52d445f40f580be190400380f511a5041602f8641000e1af415380f5806a1f8c3ed91f50406239206bc0bf00c2130c29d805f0d860a44003924f0e0a222c443839d10463e74337944b2a920cf42af86e923fe1af43f240bf8522427c2de80bf117a208c06b837b00b60cf437680db8a1a20da06bc0bf117a3f047bb81b7213e088c94084090ab20a44045805f000e089c020800b01ae00d40be83b108360a94087939a81af208c2ac86c30d7a534205fd49f00be001c488944a80bf001c148808b001f017c84f8055106e0cbc007829c814b099414088ed050500c61f98152800f00c41488007017e0cf405280310522001c05f833d0c821aec30e837b00820f347669321001622bc2af88231ae255642e285c70a1a14442bc8ea10d0605e40c0817f020a06940d380db1afe03d490a83dd03ca1dfa05fc05b0cde0dec1ce91ca814b016c052889d113641ec7ce9013251e512c2a1839d0abe31741f284670d050296148805b044e001c01886bb0d86115c04595592796143405283b1033a0d341a781292836255416b8051017e059c0a940a58062001c35d86c308ae0a4404580a529be237c013c83700c1001e148808b0062035c1bd839500823b3400588af0fde062c19e810902ca0d4c0dd8e0f13c6479c1058129001e36d46f380df004e143c0038ba282cb042401880d706f63b3445788230d760a441ca804103160cf49e594ad001e106c25982e3051609da084c03101ae0dec7668291072a01040c588a901161874a458eed049204240e7822f295a0a0c0fa87d9097e32d41c8410982120a44045824901ae0dec1ca804103163bb4a45833500623b3445788230d760cf49e587f50fde002c70789e323ce059434082bd04a616ec6da8ce50b92388c7fc416587de059436394b9123a0c52084c2910116092406b804100160e5430e81bb02120fbc47681ca82130a44045824901ae0dec1ca804103160cf400581bb1c1e04240188ecd115e1fbc4f183350d761a0415e82530b76003c672818109d106ee0e782b50571062e0188ecd11523f8c457800b01160f9c1ce83b507620d4c0c581c9039d035e14880d70117421c1d5808a81af089c018832f037609241d8819d01ae454c05b40d78c3a22c442c80d705b906ee11380310d7618741bf805500c2152c85188a9295a0a0c1d681f480630554a568031058a0c64191861d0a8e1c7c45888b3107a21643b9833105b102165299049149100c60428061006205541f694ad1f16441c5df4085852200c430e81550ab2) (q (ReplayFast.packedGroup 6 0xae417a803911624c8a020c2b50c8a010c011832f005e151c84588090986063201bc023005e000c0f4803d0d7e1d3c16e401f8086008c1978003003e0c0c15581e906a600f435f803702a601044588cd08083077c2c5822d0c8a00bc30e87df204a3fbc60b8ff104c100de01780070ba244bc0308267116220cc3ef81f9038600da00fc02f0a8e010c011832f005e000c00380410d3e1afc0dd82f90572073c1998645051e182409e801e8083008c30e8003066a010c1978727116222a44598833107a21647f187730082271c01c801f005e008c0018007225e018423b82f100860cbc37181f70662422c16f4039845e00bc30e858b0c7e00e47f780f68083072c19c8988807318fc2c5802f0c3a08bca5a8fef089208fc0304037805e4c2c2ce829700c100bea568023005e000c30e8045005500be011806305061afc8378043065e06a40018281056a191414d861d2646011c8e98587211616f40e184c326160182001d4ad210e010c011832f0c3a012c35f8cd1116222bc45487df10b21fbc7f1800303520a6c131913b045e0b945a785bd005e118404381c3261500be0218023295a000c0d4861d210e0cbc0258cd1116221641318491057a12fc32188a91fc60a6c89d80470622001c28b827f00c209f4a2a8ca5188e15e412b802e8007421c0218023065e012c66888b110660ed40018041000e00dc1a085dd2452075c01c804d00c24cec1fb954a809b013c0034039800601041da8037068248a401180070a2e022408c4037804600dc0338118806f421c0218023065e012c66888a91fc609fc458883d20ca013416e81b9227652dc0a782e5045e0cac194854711661dcc42c88af076a18743368cef05760af42de803905da255c17185b705d207642af80370a5616242c28345027610cc3b4404d8a8e187432184bf0106113c1778561096a095c297404ba95a421c0218023065e18740e78305050607d42a38643097e020c227856d05de158424a80df1072217409d82bb009a12ba023c8af0fde22c43ef86bf0a9601842a38363045e0b946248f71010d00de0e28780805f187439288b110b220f40118643097e2d3c24884b5094a084c219844f02760c3c80c4003a10e010c011832f000e1b4c28b8005076a011c72d83df000615640508dc1005e0a8c914854c8007001c28b80471cb6421c0218023065e00141ef94ad076a1874030831d09861c94458883310b209f40738ce10aee00dc7918b85027606b415182130866000c6e84047808e52b4843804300460cbc00280070b7a1bdca6181d3055e0b3c16685db00da0c741a088088087001c025800720aa18d43a09473072a1b4c0218401008e01a402880b304f218543158468808f001c1ab84508087015c08992ba803f1874011815305ea07bc00f82f68057029414d40278a9602da011c02b073a008c93988bf10b2001c3698517061a16f49278026804752b401583ab07620ed402e861d004629fc58d894f159500e600383511cb500aea568039004600ac021804511b22c6c1d28124808700e4a56802b0046010ca5892731661010e01c94ad00ce00ac03084c300ba152c0118641000e22fc45e88bb106621643fa8fbd20f6493c44a9481215e247c2de837b0d3a1a8c5398acb1cb6010c02382b5067a0d5c4aa8ad70626015c7e680f907ee1732038d1af16d1019e13780068073421ca56800700ce01848ab8039059a0b3c038806d881a15648d984e700da396a038c04100460f7c4aa80048073001c28b80710abe421c033806122ae008c05094ad00ba1874320808b269211b401c808f03e200ba01cc1d9000e1b4c2d4840b00721422047ca4f02a622dc1d0822f167a04a40d0919f15f5022e038806700c2001c369819b011248a40914089814200ba038c00700ce018405085170ab2452c0a485a50ae248a499840398072220a033d4ad0c8201c442c850500cd01c602e854b004622c42ab90af0aca049a033c46104fa421ca568023000e20f442c924f0b7a019c1f083e5033a1be4038801128ee0ba42bb8883183e255474181be80e3001c37c805d0a96421ca5686d30c3a008c2af82a30a12102c17e812716d22cc41d091b080cf001c13d800707b6396a031c58d000d0176a5680230c82001c031906f07620d4409494452aa6233417081d900ce23ac02e806f84620e8c296867f117e053481282950341019e03183b1000e0d44aa981d9004604a4369841b00ce232a031c0230c8223c4488881d00e2018c8439157119a1e6408f946080c7008c4758063004623c43659083117e216441e806f11d62c140248641000e124445c85f103be12bc97188ca80c7008c00382b500c61e62038c02311e21b2c4889083117a1fd445f8859107a207447e806f0c821c24030827d0c3e124c03882850366493c15780bb01aa102c21385bd042602244758049160a0a1c43b86ad188e4b6c18b4089800e0ed48039349251a3fdc2cc406f804612fc40e84c30381017e20d88728047008c0038563220e09bc030404f8142145c0174023800e008c0258023009e001c1a883b100be113c00386d506a204a420d8517024615343a3853b0a8616f48e4818480bf1b54094841b0a2e554c0588872809f008c015c00706a20ec409485172aa62e0c77e8f6529f1008e015805f0a4224441da90870c82001c02788f311c6) (ReplayFast.packedGroup 6 0x10435d8013001600e4312822f14d622c445788a911661f7c4118fe30ee6011c0fa8305061201241f3833d295a0a0c2a393c924de535c35386eb009f143c2888b7480930e2c1bd839d07620cd41b240478006002435d8a6b11523f8c45787ef045e1894009800b00720b94624924d073a0f9c19e91a713c6082c3f480439c7a39f48f38e3d1b6a066c6964041800600fc009800905b2010c0aa8117008e00141ca838b039a0b1c312822f14d60b9423c88a9029a3f8c926839d034a04a40208048808f0dfc1c182c728e60732021c003007e0b640098009006e0b1c2b582c502aa045c1bf8005072a0734020c003045e18942a389dd1162305c09882be8073157c01f8009008200141ca838b02aa010c023856100720ec409481a502ba013414d82e5050500e6004803f0082010c0238561000a05541c583950abe0cd40268049000a0e2c1ca8009079a0ed401c8061217206a4312802a809b05340ae81a90d020a6a024c003007e004c1f38eed29160cf400481a503fa48542e481a9058a0a0c132818902861b1c22e820d0691011e001800507160e542af801303ea06e416e8fbb0c4a08bc4548c491fc60534926839d07ce06940a080e102525322021c041000a0e2c1ca855f007e00242b2856323fe29146258b6915de04a4312822f07624ef462440418006004c2af803f06f60f9402085650ac600dc1d891ff189501061bd855f001201042b08043008e0dfc2b080750505011e001803700260c0c14d8abb02ba185c1268232808700dc0048381295a0a6a020c009008206e41c181f480830024a3982dd06fe07d201cc0030026002c1ce80090c46152c01f81550e4e22a47ce88af10461fd401c83b50082049402191c305660b540f48335067e43fc8c991a725ce38fa021cb1f1efe0aaa020c9c70d520cd4a0982fa80730e740aa83b507de0ab418181cb066a02a201ac003006900260018043002600241d8813307ce329c01f80cf217e01ec20e84b3000600e400483b1002650ec6538041033e01842a283e707ca033c07483071ee604a40bc81711b4d010600180430012004c1d883e7007e04cc067807b194e42fc20e80e1018e18342598163018a05647b94035849e07b2004c00300820974001803f006e001c4a9804100920d543268035295a24440098d4f012e1cec45e88bb0fea3ef4023863100120dec049813f29163bb469e80530097000c02a84d109d6027c2c9815e808f001c46a85f711e500269268009021a2372020c003007e004c0758805076a0f9ca458eed008205a4114826b1f81010e001801302610106001801301d6027201fc003029500e60018007295a244401b881d119a19343f28039044223c436583a1293a22f445d87f51f7a49343cc80e500d6024c01f88eb067a064c4654039800652b401b87e5103a001c4888013119e0d7436185550d7a329c1d888bd07ce04cc411833d00361ba4135826c806f000c009838b07560f92019c00710de0e8c471402d96f2294c9da8aae80472de452987771681007e374808516de1ddc59b401d9986312c7c1864d16f2294ca308b40801f19343238bba800f001c007800301fe09ea007c00301e6001e00180e1000e20dc20485590a3249fc0ff819f2749001e0078033000e0954120801f040e0184313802d003a08f402480370432008c100403780060972011c58b0c96065c3fc8602803b000c00f824100460fdc00e8219005f1b7410840238006004c00381a3031e008c001801f0346038493f9398803b000c2d08061005a007c1038627001e00cc00382550d8e038401785bd0b2e166400e820f0c2e4efc4188036805f0184016801f040e189c0078033041e4efc418802f0c2e00de00f820700c2189c9338543263a0c72019c01f040e08b4117823d210e087a017c00300c200b400f82070c4e162c0078013000e0954107864920f216b440588690b4e22ac0ec823d041a421c1ce821f249a0802016c44b041d0076001801f040e102403084070432162c007800704aa03842c98ff7041e192400e823d009208b483c87f7032e0802007c70d001e0cb200ec003002607cc99e801c803f000c070801f005e004c1ca93af035e093413a80af03aa00b428c811309d609cc20081770066047408386b508d500be001810b000e097400180e10b2e0e5412d4023876a083200fc003072a08d4003825d0006001c12a8235047a086430882390402087c0f186170c2a052c12086bd067e213c0cb85bd0fe609a47de80d110f204449ba400f8992087a003c20f001e001c03080550006083c007800700c2079c001801f0dc20ec409480e3004204da00fc0030442005e20d8058801f1584a568204800f000c10780070c92194410c812f0479001e0018007002e081a003c20f0896001c837821f04020b943708247045e0df4313801f21aa02ec0079455253e202c0a6924d073a3dca007c003001d007e001862720de087c117824708961c3441c85ad001f162c1088218800f41bc10f820f0e1a52b410284b3089e1584205883700c2001c103822f0c4e003c0d988a51071003e32486510432106c11e4007802e000e0018023008a003a001c045005e000c0218023000e072c0e786bf0e9e06e2003c007003e0d440218023065e00bc30e80370b423d942868547072e1294261813c806f00dc00180230082)))) (q (q (ReplayFast.packedGroup 6 0x15845fc84bb1e1e463c2c480d90276548a006c003000a03cc0aa90af1162188c1ca906f05ba0b7c0fa823109e6411c0a6814505c5002e00180130ab2067c32a4001800600140798155076241bc004801304c60a6c14182810ca208c41bf82e500160e54013833b0002456419e88b1115e25f43f7806105fe070c032400b80060024837829b05060b94131800501e6055409483b1035201347dd81a1034a22c405d855f004220f486a80608013000c005839d001a008c030800900f201f400786e102520d341e38fe1042e554c07e8172801f000c311854b008a00140798011042a003c661801f003900460018623000a03cc2a582cb1152055402283430672004436188df0ac6113403f90690695004646c8955055a2c6a004c0030012008c030800d001601141ce80e10b321c4c008401f80060014079903b209242440184011800600140798cc30c46152c00982cb001e4a0413588a9003a050c7ce8b6b1cb9002600185bd00460184311854b001a011400280f30216002403b845102261464067833d02aa0b2c2758d4f116222bc1fb88331046499c00f40098006042c00280ef01da008c006800b008a0e740798013018200b44eb80f1018a0024008802507c2060c00181010216261485f841d0965004600180610a960014079837b07b640440f588a91986353c04a40098006008c030800d001605340ab8195002201cc0018045000a03cc661834311be00241af402d8006001407780ed018203cc00991cf005a05dc0c081a107c204a4a45402d8006473c00280ef01da0304030854b01e6004c01684e90a1a3dcc2ad815702ea02b40ad83e123e232347ec86fa805b000c00280f3002605ec0b783e105a200544c240238006001400cc5591f82102491a909f0256088c08980ef274a0142007c955071a056a006c0b70006002c1ce801306760e540728019000600140798155215e22a47ce9065048e09c41ca804500e2158c5b5918f1cba198c0a6864f028a0d2a005c0030026002c1bd800f076a530c00680e5003304d40cc940b0486086c0da825b25f50036007908700162554001800501e627c40468061117a15644118155001a1b0ca68400f8006002c1bd800f0032158c2a389f110c601840a685591b72061c08981fe8033000c00788bb20f6002c122800306f6004c00c80610102255200cc003000a03cc2a586230595003e04680188017002c01680450045002e001800f00161b2c00280f30026421c1da8cc30e6e22ec83d948100c2455c7e08f7703a209aa007c003005a0014079906f02aa008c20d836f001e4484311824b00c100b62b186f30119008e001800501e6055400c88bb20f606c45358027142228bc4ff944700590066001800501e652c45df8f7f1541002e00588a91f3a0234a588b308017000c0d5800501e604b2004c6c30d76151c8b44005800600240098039001601040028023003200d41f2813307ce0dec19e803f0b7a084c04f8037096e018404c854b0c46037c01d8191058614443de403f8d7635c4480889d0bda49a201bc00301c6004c04f80b5019a034c31e83a7264218941f74035801200e402080050046006435d839d233a22f445d882320f638dc8a98061006a0ec41f740358006004c0498147067a011c0c44023800a00fc0048225007200fc004837b072a055401188bb20f61b5ca408a6b00c2527c5294023808200e484894ad000a01040048039007e045c1b483a3073a05541ca837b06b600dc0218c0b004600d45ed4043800a002401c8041007e045c1b4839d06f605548c88b37006a2f1a01bcaa718162aba002c041007200fc0048043006e2dbc326800506f60e546058155146a2de43128a6b13d222a43658f9d163e418c1ce942e800b000c0208043007e00dc5b7801300120f94002839d296222ec83d8155001a42bc05b4043806e000c00480390082010c03086bb0026012402d809307ce0dec1ce919d117641ec36b8a6b293e28ba024c0090072010402180610d760cf40248555117a208c06d95588093000c00480390082010c03080e30d76004c02483e5000a0e748ce88bd104635c42de8189028e056a024c0030d760dec1ca8a2d0c4a29aca1988af007a208c08d80478b7a35c2021c0030d861aec009800b0a96188c85788df064a44a470688b11152208c1ce80450fbe3e741f2813307ce25844b1866306f628b419e85fb0c9e5564a6b804e8083000c020800500b6004c1f2803f006e0ec4197948b1dda04fc69e800300b604fc029801300950106001800900821aec009800b007200fc1bd83950716011c16e81e9060629ac4549065009200f41da83e7067a52b414d8363089e105429786af029a469c16880bb00850126001800900821aec53588b11066189414682dd0532004c0058039056208b4a88829b02ba4234030854b0a72446c787813b0a1e1c72023c009007201041bd8395008e018c3b781b90d760124118805d076a072a024c04900ad018e45a806280bb000c1ca837b002608ac2f985fb0c0208c439081cb116203ac154883d017612d486a84b70272018202bc00300260f9c19e8395008e073c172837b00160d941b58057072a011c0e782e506f6002402086bb0072017418087ef0fe222bc031c16122a607040d4405d8006004c00580390085015e00182890581011e001837b0012) (ReplayFast.packedGroup 5 0x15142b1800501e63f948c08855110a46dc44f400f800a0054030804500060014079800f002100560018018801f000c0038563000a03cc2a2844d0c4e003c45f88bb118220f424187732946463c35386ab20d2254c32685c103ba095c86a4011853e001a007c003000e158c00280f312a6000c003864d000a03cc2aa86630d96225a004c003000200140798009008a0d72004c00300020024003800501e6233c361906f002e006a004c0030002001c00280f3119e1b0ca39835d119a0ec400687e511d61af409040018012003c131800f000200240088547002a000c00280f328e607d416e801d12e60d1a00ac003000a03cca3982ed05ba00741cf83468023003c0008009008a151c01288af10461fbc1978003000a03cc17681f505260b62007c009001e00540118003089e15842a3800501e6055401288b1115220cc83290210a5e136c00f806106c200849e48045007a02448658010803f000c2a385611152419481086a7115e208c00280f302aa156400f94d105b5007e00185470ac222a483290210d4e001407993c9003e0732012c003000a03cc0d88045065d008e001800501e6004c123839502aa032c010c44f0ac2151c3118bf9097642bc04188b1115204ec41990651e1e38ac29740158006003c0008009000a03cc14082c504ca1aec00a81a928e6009c14d83bb06fe0a0a00ac0030012000431282450055003e001800100120cb400280f3210e0074007829b058a06a413286bb0d8e18941c08a6b045e22c4010806108964f0400a82768043000c00280f3058a1aec1c08a6b003f22bc4119262801f0004007801d80060ed400980e5072a0cec8ab81350332502c10d81b503f6090c70c81f2802b000c01740118ac21b5c41c844f0a8e2fe425d85391e1e526409d8257201e12c46bd87b6801f000c22785610a8e421c13f8009000a03cc007806106c22fe425d8be1010620e409d8155065e0b2c93790f11162136c12b883321aa12c478794990c92104c807881b0f7d003e00180e3076a004c7e0840924fe09aa000c003000a03cc000841b00b2003600180a68003000c09486e1076241bc004800501e600042a3800d065e06c44549065001e0184071855900221584227852f029a068400a92a307b6368c014833705d6026c1b3401191523f8c197812903720b740fa913b029a00840d2400f80060014079854720de003419781b111524194458883d0dc2003c0dc82df06160844171400f889a04a41d8856117f212ec8c7850d029a12cc0d0840b017612c2006c0030a8e001407981550762004c123833b069e0d3400580610c4642bc45888a9116620cc8328773001a)) (q (ReplayFast.packedGroup 3 0x151400b8775002206bc62f8c410c2a08dc11d8fd902c618ac18d81e10186054c43987db113e239c31c86c302410046001800d02520ec41ca801301664a8c1cc81a10a2a05dc0b784e8801f001400786e10252004400a80608033001c326864700be246200bc003000e001407988bf01561ecc46b4011800611342a283b120de001c2b1800501e6084402c8915002223743f1882510421e343c287970f3e1b0c172806f0b8202ac8c681db0276143c41e85688023001c48a844d0ac6189c008814d034202ec00b94a30d4e1aac0e3906902da00f200bc0070ac6214c42a883d0726435401940118006189c0038915089a) (q (ReplayFast.packedGroup 2 0xcb40008009001e001c2b19473001600740f18393159a20d43b9885500aa01842a29187231e136c001805500c200140799473048e001c1aa89530c9e12ec86a81b31f66077405e8425027606b43dc905d0f8621441fd84708017000c1ca800501e651cc003801307621b840068e8f00320d3c1a6800b00c2) (ReplayFast.packedGroup 0 0x295a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32746 : (runProg 6 (evenMask 217) (s32746,get4 s32746 0) p32746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h90 h96 h103 h106 h107 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5069,Z970,Z970⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5914,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u53 Z2735 53),(R Z7369 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3808,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,Z5218,Z1130,Z1130⟩,⟨Z1957,Z6533,Z1957,Z1957⟩,⟨Z2898,(R Z7500 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R Z5395 u90 90),Z1311,Z1311⟩,⟨(R u107 Z2235 107),(R Z6868 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3101 u122 122),(R Z7711 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u78 Z698 78),Z4484,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1509,Z5578,Z1509,Z1509⟩,⟨(R u48 Z2469 48),(R Z7094 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3357,(R Z7841 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5094,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R Z6168 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),(R Z7418 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z225,Z3861,Z225,Z225⟩,⟨Z1165,(R Z5260 u103 103),Z1165,Z1165⟩,⟨Z1979,Z6632,Z1979,Z1979⟩,⟨(R u57 Z2917 57),Z7576,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R (R Z4272 u90 90) u103 103),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨Z2295,(R Z6936 u80 80),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R Z7753 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4536 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1566,Z5683,Z1566,Z1566⟩,⟨Z2613,Z7160,Z2613,Z2613⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3689,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z5136,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z6316 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R Z7444 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1206 u32 32),Z5310,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,Z6704,Z2042,Z2042⟩,⟨Z2999,Z7621,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4316,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1403,Z5485,Z1403,Z1403⟩,⟨(R Z2347 u105 105),Z6986,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3246,Z7779,Z3246,Z3246⟩⟩,⟨⟨(R Z859 u113 113),Z4641,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u79 Z1593 79),(R Z5730 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2674,Z7223,Z2674,Z2674⟩,Z3479⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,Z5188,Z1100,Z1100⟩,⟨Z1924,(R Z6400 u64 64),Z1924,Z1924⟩,⟨Z2859,(R (R Z7467 u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),Z4180,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5352 u90 90) u103 103),Z1235,Z1235⟩,⟨(R u106 Z2175 106),(R Z6788 u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z7666 u64 64),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4377 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1455,Z5528,Z1455,Z1455⟩,⟨(R u48 Z2403 48),(R Z7033 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3311 u112 112),(R Z7817 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z938,Z4720,Z938,Z938⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5832,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u114 Z2704 114),Z7280,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R Z5073 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6020,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u117 Z2740 117),(R Z7394 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3827,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R Z5224 u103 103),Z1137,Z1137⟩,⟨Z1963,Z6549,Z1963,Z1963⟩,⟨Z2902,(R Z7530 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z440,Z4250,Z440,Z440⟩,⟨Z1346,(R Z5410 u90 90),Z1346,Z1346⟩,⟨(R u107 (R Z2239 u105 105) 107),(R Z6877 u64 64),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4505,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1528 96),Z5582,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7122,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3375,(R Z7847 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5101,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6224,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7428 u80 80),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z251,Z3873,Z251,Z251⟩,⟨Z1179,(R Z5266 u103 103),Z1179,Z1179⟩,⟨Z1986,Z6657,Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z7586,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z4302 u90 90),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2313,(R Z6942 u80 80),Z2313,Z2313⟩,⟨(R Z3205 u122 122),Z7757,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4542 u103 103),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1581 96),Z5698,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2639,(R Z7172 u64 64),Z2639,Z2639⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R Z5145 u103 103),Z1079,Z1079⟩,⟨Z1871,(R Z6328 u80 80),Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7449 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3962,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1210 96),(R Z5315 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2053,Z6725,Z2053,Z2053⟩,⟨(R u57 Z3010 57),(R Z7631 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4328 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),Z5500,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2356,(R Z7000 u64 64),Z2356,Z2356⟩,⟨Z3260,Z7784,Z3260,Z3260⟩⟩,⟨⟨Z885,Z4647,Z885,Z885⟩,⟨Z1597,(R Z5745 u103 103),Z1597,Z1597⟩,⟨(R Z2689 u50 50),Z7242,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R (R Z7473 u64 64) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R Z5360 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z6805 u64 64),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R Z3074 u64 64),Z7675,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4401,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1471,(R Z5534 u103 103),Z1471,Z1471⟩,⟨(R u107 Z2439 107),Z7042,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3323,(R Z7822 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z948,Z4726,Z948,Z948⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5836,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2709,(R Z7289 u64 64),Z2709,Z2709⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5080 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6077,Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z7405 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1152,Z5232,Z1152,Z1152⟩,⟨Z1968,Z6561,Z1968,Z1968⟩,⟨Z2906,Z7542,Z2906,Z2906⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4256 u90 90),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1363,(R Z5414 u90 90),Z1363,Z1363⟩,⟨(R u48 Z2261 48),Z6895,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7735,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4509,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1535,Z5586,Z1535,Z1535⟩,⟨(R u114 Z2598 114),Z7134,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3384,(R Z7852 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5110,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z6284,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7433 u64 64) u80 80),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3877,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1183,Z5290,Z1183,Z1183⟩,⟨Z1999,Z6665,Z1999,Z1999⟩,⟨(R u57 Z2929 57),Z7595,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4306 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,(R Z5456 u103 103),Z1387,Z1387⟩,⟨Z2320,(R Z6958 u64 64),Z2320,Z2320⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R Z4547 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5703,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2657,(R Z7193 u80 80),Z2657,Z2657⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5168,Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z6344 u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),(R Z7455 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4127 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R Z5326 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6740,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3027 121),(R Z7642 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z619,Z4360,Z619,Z619⟩,⟨(R u96 Z1427 96),Z5504,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7021 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u96 Z3294 96),Z7788,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u114 Z894 114),Z4708,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1636 96),(R Z5749 u103 103),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u114 Z2694 114),Z7251,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R (R Z5197 u90 90) u103 103),Z1119,Z1119⟩,⟨Z1946,Z6471,Z1946,Z1946⟩,⟨(R Z2885 u64 64),(R (R Z7478 u64 64) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),Z4196,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1280 121),(R (R Z5368 u90 90) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),(R Z6828 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3085,(R Z7684 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z684 78),Z4412,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,(R Z5540 u103 103),Z1495,Z1495⟩,⟨(R u48 Z2455 48),(R Z7071 u80 80),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3335,(R Z7831 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z956,Z4730,Z956,Z956⟩,⟨(R u65 Z1692 65),Z5865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z7303 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5087 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u107 Z1799 107),Z6129,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7412 u80 80),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5250,Z1158,Z1158⟩,⟨Z1973,Z6577,Z1973,Z1973⟩,⟨Z2910,(R Z7563 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4266 u90 90),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6914,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3175,Z7742,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4521 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5660 u103 103),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7146,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5114,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z6304 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z7439 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1192,Z5306,Z1192,Z1192⟩,⟨Z2031,Z6680,Z2031,Z2031⟩,⟨(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122),(R Z7604 u64 64),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4310 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1392,(R Z5462 u103 103),Z1392,Z1392⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,⟨(R Z3235 u64 64),Z7766,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4551 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5707,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2663 u113 113),Z7205,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1091,Z5183,Z1091,Z1091⟩,⟨(R u117 Z1907 117),Z6365,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R (R Z7460 u64 64) u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4146 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),(R Z5336 u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2082 u112 112),(R Z6778 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7651 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4367,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1444 u90 90),Z5508,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7025,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3301,Z7797,Z3301,Z3301⟩⟩,⟨⟨Z917,Z4716,Z917,Z917⟩,⟨(R u96 Z1643 96),Z5828,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2699,(R Z7264 u64 64),Z2699,Z2699⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R Z5207 u90 90),Z1126,Z1126⟩,⟨Z1950,Z6493,Z1950,Z1950⟩,⟨Z2893,(R Z7483 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z5372 u90 90) u103 103),Z1302,Z1302⟩,⟨(R u107 Z2225 107),(R Z6847 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3097,Z7694,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z688 78),Z4419,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1499,Z5563,Z1499,Z1499⟩,⟨(R u48 Z2461 48),(R Z7077 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨Z966,Z5058,Z966,Z966⟩,⟨(R Z1734 u42 42),Z5869,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),(R Z7331 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z5070,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1749 106),(R Z5972 u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2736 53),(R Z7382 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3809,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1132,Z5219,Z1132,Z1132⟩,⟨Z1959,Z6537,Z1959,Z1959⟩,⟨Z2899,Z7506,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z427 65),Z4244,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,(R Z5396 u90 90),Z1312,Z1312⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6870,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨(R Z3102 u122 122),(R Z7717 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4498,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1518,Z5579,Z1518,Z1518⟩,⟨(R u48 Z2472 48),(R Z7106 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3359,(R Z7842 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5098,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z6176 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z7420 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3862,Z228,Z228⟩,⟨Z1176,(R Z5263 u103 103),Z1176,Z1176⟩,⟨Z1981,Z6644,Z1981,Z1981⟩,⟨(R u57 Z2918 57),(R Z7577 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4284 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1374,Z5430,Z1374,Z1374⟩,⟨Z2299,(R Z6939 u80 80),Z2299,Z2299⟩,⟨(R Z3181 u64 64),Z7754,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4538 u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1568,Z5684,Z1568,Z1568⟩,⟨Z2623,(R Z7162 u64 64),Z2623,Z2623⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5137,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6320 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),(R Z7446 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3886,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1207 u32 32),Z5311,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2044 48),(R Z6708 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3000 57),(R Z7622 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4322,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1404,Z5486,Z1404,Z1404⟩,⟨Z2348,(R Z6991 u64 64),Z2348,Z2348⟩,⟨Z3247,(R Z7781 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨Z1594,(R Z5731 u103 103),Z1594,Z1594⟩,⟨Z2675,(R Z7226 u64 64),Z2675,Z2675⟩,Z3483⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,Z5189,Z1101,Z1101⟩,⟨Z1928,Z6409,Z1928,Z1928⟩,⟨Z2872,(R Z7468 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z353 4),Z4181,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z5355 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2177 106),(R Z6790 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,(R Z7672 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z634 78),(R Z4379 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1461,Z5529,Z1461,Z1461⟩,⟨(R u48 Z2404 48),(R Z7035 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩,⟨⟨Z940,Z4722,Z940,Z940⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5833,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u114 Z2705 114),Z7281,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5074 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,(R Z6028 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7396 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3828,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1143,Z5227,Z1143,Z1143⟩,⟨Z1964,Z6553,Z1964,Z1964⟩,⟨Z2903,Z7533,Z2903,Z2903⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4251,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1347,(R Z5411 u90 90),Z1347,Z1347⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6880 u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7729 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4506,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5583,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7848 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R Z6232 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z7429 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3874,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1180,(R Z5267 u103 103),Z1180,Z1180⟩,⟨Z1990,Z6660,Z1990,Z1990⟩,⟨(R u57 Z2926 57),Z7588,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4303 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,Z5451,Z1381,Z1381⟩,⟨Z2316,(R Z6943 u80 80),Z2316,Z2316⟩,⟨(R Z3206 u122 122),(R Z7758 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4544 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5700,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2645,(R Z7187 u64 64),Z2645,Z2645⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,(R Z5146 u103 103),Z1081,Z1081⟩,⟨(R u53 Z1874 53),(R Z6332 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7450 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3966,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1212,(R Z5319 u90 90),Z1212,Z1212⟩,⟨Z2068,(R Z6730 u64 64),Z2068,Z2068⟩,⟨(R u57 Z3012 57),(R Z7632 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4340,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1420 u32 32),Z5501,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2362 48),(R Z7008 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,Z7785,Z3261,Z3261⟩⟩,⟨⟨(R Z887 u50 50),Z4648,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u79 Z1598 79),(R Z5746 u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2690 u50 50),Z7243,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨Z1939,(R Z6448 u64 64),Z1939,Z1939⟩,⟨(R Z2881 u64 64),(R Z7474 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4188,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z5361 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6812,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R Z3075 u64 64),(R Z7677 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4403,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1472,(R Z5537 u103 103),Z1472,Z1472⟩,⟨(R u107 (R u79 Z2440 79) 107),Z7048,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3325,Z7825,Z3325,Z3325⟩⟩,⟨⟨Z950,Z4727,Z950,Z950⟩,⟨Z1659,Z5837,Z1659,Z1659⟩,⟨Z2717,(R Z7291 u64 64),Z2717,Z2717⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5084 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1789 u43 43),Z6080,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2749 117),(R Z7408 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5233,Z1153,Z1153⟩,⟨Z1969,(R Z6565 u64 64),Z1969,Z1969⟩,⟨Z2907,(R Z7551 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4259 u90 90),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1364,(R Z5415 u90 90),Z1364,Z1364⟩,⟨(R (R Z2266 u42 42) u43 43),Z6898,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7736,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u78 Z1536 78),(R Z5655 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u114 Z2602 114),(R Z7136 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5111,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),(R Z6292 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7434 u80 80),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3878,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1185,Z5291,Z1185,Z1185⟩,⟨Z2000,Z6668,Z2000,Z2000⟩,⟨(R u121 Z2935 121),Z7598,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4307 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,(R Z5459 u103 103),Z1388,Z1388⟩,⟨Z2321,Z6961,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7762 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z833,(R Z4548 u103 103),Z833,Z833⟩,⟨(R u96 Z1586 96),Z5704,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2658,(R Z7197 u80 80),Z2658,Z2658⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5169,Z1088,Z1088⟩,⟨(R u53 Z1891 53),(R (R Z6345 u64 64) u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2833 117),(R Z7456 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4132,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R Z5328 u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2079 u103 103),Z6742,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 (R u107 Z3028 107) 121),Z7646,(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4362,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨(R u78 Z2383 78),Z7022,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3295,(R Z7790 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u114 Z897 114),Z4710,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1637 96),(R Z5750 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u114 Z2695 114),(R Z7256 u64 64),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3794,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R Z5200 u90 90),Z1123,Z1123⟩,⟨Z1947,Z6472,Z1947,Z1947⟩,⟨Z2890,(R Z7479 u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z389 1),Z4197,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R (R Z5369 u90 90) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2221 107),Z6833,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3087,(R Z7686 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z685 78),Z4414,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1496,(R Z5541 u103 103),Z1496,Z1496⟩,⟨(R u48 Z2456 48),(R Z7072 u80 80),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R Z7832 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z958,Z4731,Z958,Z958⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z7304 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5088,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u107 Z1805 107),Z6145,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2753,(R Z7413 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),Z3858,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,Z5255,Z1160,Z1160⟩,⟨Z1974,Z6593,Z1974,Z1974⟩,⟨Z2911,(R Z7565 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z4267 u90 90),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1369,Z5423,Z1369,Z1369⟩,⟨(R u107 Z2276 107),(R Z6916 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3177,(R Z7747 u64 64),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),(R Z4522 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1546 78),(R Z5661 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7151 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5130,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z6308 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z7441 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1195,Z5307,Z1195,Z1195⟩,⟨(R u48 Z2032 48),(R Z6685 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2947 57),(R Z7611 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4311 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,(R Z5463 u103 103),Z1393,Z1393⟩,⟨(R Z2342 u105 105),(R Z6970 u64 64),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3237,(R Z7767 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z849 65),(R Z4552 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R Z5727 u103 103),Z1590,Z1590⟩,⟨(R Z2665 u113 113),(R Z7214 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,Z5185,Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z6377,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),(R Z7463 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4148 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z5337 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2100 57),(R Z6781 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3038 121),(R Z7659 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4368,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1447,(R Z5521 u103 103),Z1447,Z1447⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7026 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u96 Z3303 96),(R Z7807 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z924,Z4717,Z924,Z924⟩,⟨(R u96 Z1645 96),Z5829,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2700,(R Z7271 u64 64),Z2700,Z2700⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨Z1951,Z6509,Z1951,Z1951⟩,⟨Z2894,(R (R Z7485 u64 64) u80 80),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z405 1),(R Z4210 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1305,(R Z5392 u90 90),Z1305,Z1305⟩,⟨(R u107 Z2232 107),Z6850,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3098,(R Z7696 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z695 78),Z4420,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,Z5564,Z1500,Z1500⟩,⟨(R u48 Z2463 48),(R Z7078 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,(R Z7836 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z967,Z5059,Z967,Z967⟩,⟨(R (R Z1736 u42 42) u50 50),Z5870,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u53 Z2729 53),(R Z7342 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z5071,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1750 114),Z5989,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2737 117),(R Z7387 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z5220,Z1134,Z1134⟩,⟨Z1961,Z6541,Z1961,Z1961⟩,⟨Z2900,(R Z7511 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5408 u90 90),Z1313,Z1313⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6871,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R Z3104 u122 122),Z7720,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4502,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5580,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R u48 Z2475 48) u64 64),Z7112,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3372,Z7843,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5099,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6193,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3866,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1177,(R Z5264 u103 103),Z1177,Z1177⟩,⟨Z1982,Z6653,Z1982,Z1982⟩,⟨(R u57 Z2920 57),Z7582,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R Z4294 u90 90),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1375,(R Z5443 u103 103),Z1375,Z1375⟩,⟨Z2302,(R Z6940 u80 80),Z2302,Z2302⟩,⟨(R Z3182 u64 64),Z7755,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4539 u103 103),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1571,Z5685,Z1571,Z1571⟩,⟨Z2634,(R Z7166 u64 64),Z2634,Z2634⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨(R u117 Z1069 117),(R Z5140 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6324 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R Z7447 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z309 79),Z3918,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R Z1208 u32 32),Z5312,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,(R Z6716 u80 80),Z2046,Z2046⟩,⟨(R u57 Z3001 57),(R Z7626 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4324,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,Z5487,Z1409,Z1409⟩,⟨(R u48 Z2350 48),Z6995,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7782,Z3258,Z3258⟩⟩,⟨⟨Z869,Z4645,Z869,Z869⟩,⟨(R u79 Z1595 79),(R Z5743 u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2683,(R Z7237 u64 64),Z2683,Z2683⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,Z5190,Z1103,Z1103⟩,⟨Z1931,Z6425,Z1931,Z1931⟩,⟨Z2875,(R Z7470 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z361 68),Z4182,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z5358 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),(R (R Z6792 u64 64) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3072,Z7673,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z635 78),(R Z4380 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1469,Z5530,Z1469,Z1469⟩,⟨(R u48 Z2409 48),(R Z7036 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,Z7819,Z3319,Z3319⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨(R u96 (R Z1656 u80 80) 96),Z5834,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u114 Z2706 114),(R Z7282 u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5076 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,(R Z6044 u80 80),Z1771,Z1771⟩,⟨(R u117 Z2743 117),(R Z7397 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨Z1965,Z6556,Z1965,Z1965⟩,⟨Z2904,(R Z7538 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z464 u42 42),Z4252,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1349,(R Z5412 u90 90),Z1349,Z1349⟩,⟨Z2242,(R Z6882 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7731 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4507,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1530 96),Z5584,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7131,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,(R Z7850 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5104 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z6236 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),(R Z7430 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3875,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1181,Z5288,Z1181,Z1181⟩,⟨Z1995,Z6661,Z1995,Z1995⟩,⟨(R u57 Z2927 57),Z7591,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4304 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2318,(R (R Z6945 u64 64) u80 80),Z2318,Z2318⟩,⟨Z3208,Z7759,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4545 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1583 96),Z5701,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2646,(R Z7189 u80 80),Z2646,Z2646⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z5147 u103 103),Z1082,Z1082⟩,⟨(R u53 Z1879 53),(R Z6336 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z7451 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4122,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1213 96),(R Z5324 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,⟨(R u57 Z3014 57),Z7637,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,Z4352,Z599,Z599⟩,⟨(R u96 Z1425 96),Z5502,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2379 106),(R Z7015 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3263,(R Z7786 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z888 u50 50),Z4700,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1633 96),(R Z5747 u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2692 u50 50),Z7244,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z5194 u90 90),Z1115,Z1115⟩,⟨Z1942,Z6453,Z1942,Z1942⟩,⟨(R Z2883 u64 64),(R Z7475 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4190 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R Z5362 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z6817 u64 64),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R Z3077 u64 64),Z7678,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z644,Z4406,Z644,Z644⟩,⟨Z1473,(R Z5538 u103 103),Z1473,Z1473⟩,⟨(R u79 Z2443 79),(R Z7052 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,Z7827,Z3331,Z3331⟩⟩,⟨⟨Z952,Z4728,Z952,Z952⟩,⟨(R u1 Z1663 1),Z5863,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z7292 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5085 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1790 u43 43),(R Z6100 u64 64),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2750 117),(R Z7409 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,Z5234,Z1155,Z1155⟩,⟨Z1971,(R Z6568 u64 64),Z1971,Z1971⟩,⟨Z2908,Z7554,Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4260 u90 90),Z493,Z493⟩,⟨Z1365,(R Z5416 u90 90),Z1365,Z1365⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z6900 u64 64),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7737,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4511,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5658 u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u114 Z2605 114),Z7139,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z5112,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z6296 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7435 u80 80),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3879,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨Z2001,(R Z6669 u64 64),Z2001,Z2001⟩,⟨(R u121 Z2938 121),Z7599,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4308 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,(R Z5460 u103 103),Z1389,Z1389⟩,⟨Z2325,Z6962,Z2325,Z2325⟩,⟨(R Z3233 u64 64),Z7763,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4549 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5705,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2660 u113 113),(R (R Z7201 u64 64) u80 80),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1089,Z5170,Z1089,Z1089⟩,⟨(R u117 Z1903 117),(R (R Z6348 u64 64) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2834 117),(R Z7457 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4136,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5329 u90 90) u103 103),Z1221,Z1221⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6747 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z3029 121),Z7648,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4364,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1438 96),Z5506,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u78 Z2384 78),Z7023,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u96 Z3297 96),(R Z7793 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u114 Z903 114),Z4712,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1639 96),(R Z5751 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2697,Z7259,Z2697,Z2697⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3795,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,(R Z5205 u90 90),Z1124,Z1124⟩,⟨Z1948,Z6484,Z1948,Z1948⟩,⟨Z2891,(R Z7480 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z392 1),Z4199,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R (R Z5370 u90 90) u103 103),Z1299,Z1299⟩,⟨(R u107 Z2222 107),(R Z6838 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3095,(R Z7687 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z686 78),Z4416,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z5561,Z1497,Z1497⟩,⟨(R u48 Z2458 48),(R Z7074 u80 80),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3339,Z7833,Z3339,Z3339⟩⟩,⟨⟨Z961,Z4732,Z961,Z961⟩,⟨(R (R Z1706 u105 105) u113 113),Z5867,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u53 Z2726 53),(R (R Z7306 u64 64) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5090,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u103 103),Z6148,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7414 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3859,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5256,Z1161,Z1161⟩,⟨Z1975,Z6608,Z1975,Z1975⟩,⟨(R u57 Z2914 57),Z7567,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4268 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨(R u107 Z2278 107),(R Z6931 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3178,Z7748,Z3178,Z3178⟩⟩,⟨⟨(R u79 Z750 79),(R Z4524 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1553,(R Z5662 u103 103),Z1553,Z1553⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7155,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z5134,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z6309 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R Z7442 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1198,Z5308,Z1198,Z1198⟩,⟨Z2033,Z6692,Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z7617 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4312 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5483,Z1394,Z1394⟩,⟨(R Z2344 u105 105),Z6976,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3243,(R Z7768 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z851 65),Z4632,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1591 79),(R Z5728 u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2666,Z7220,Z2666,Z2666⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3759,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1094,Z5186,Z1094,Z1094⟩,⟨(R u117 Z1917 117),Z6379,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),(R Z7464 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4174,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z5338 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2102 57),(R Z6785 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7661,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4374,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1450,Z5524,Z1450,Z1450⟩,⟨(R u78 Z2394 78),(R Z7030 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u96 Z3305 96),(R Z7814 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z928,Z4718,Z928,Z928⟩,⟨(R u96 Z1647 96),Z5830,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2701,Z7275,Z2701,Z2701⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z5211 u103 103),Z1128,Z1128⟩,⟨Z1952,Z6512,Z1952,Z1952⟩,⟨Z2895,(R (R Z7487 u64 64) u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R Z4212 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1308,(R Z5393 u90 90),Z1308,Z1308⟩,⟨(R u107 Z2233 107),(R Z6855 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u122 122),Z7699,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4470 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1505,Z5565,Z1505,Z1505⟩,⟨(R u48 Z2465 48),(R Z7079 u80 80),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3353,Z7837,Z3353,Z3353⟩⟩,⟨⟨Z968,(R Z5062 u103 103),Z968,Z968⟩,⟨(R (R Z1738 u42 42) u50 50),Z5871,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u53 Z2731 53),(R Z7352 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z5072,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6008,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u117 Z2739 117),(R Z7391 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,Z5223,Z1135,Z1135⟩,⟨Z1962,Z6545,Z1962,Z1962⟩,⟨Z2901,Z7522,Z2901,Z2901⟩⟩,⟨⟨(R Z436 u105 105),Z4248,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1341,(R Z5409 u90 90),Z1341,Z1341⟩,⟨(R u107 (R Z2238 u105 105) 107),(R Z6873 u64 64),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4504,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5581,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7117 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3373,(R Z7845 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5100,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6212,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7424 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3868,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1178,(R Z5265 u103 103),Z1178,Z1178⟩,⟨Z1984,Z6656,Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z7584,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4298 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1377,Z5446,Z1377,Z1377⟩,⟨Z2308,(R Z6941 u80 80),Z2308,Z2308⟩,⟨Z3183,Z7756,Z3183,Z3183⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4540 u103 103),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1580 96),Z5686,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2635,(R Z7169 u64 64),Z2635,Z2635⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z5144 u103 103),Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z6325 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z7448 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z310,(R Z3930 u103 103),Z310,Z310⟩,⟨Z1209,(R Z5313 u90 90),Z1209,Z1209⟩,⟨(R u48 Z2050 48),Z6719,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3003 57),(R Z7629 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4326 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z5499,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2351 48),Z6998,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3259,Z7783,Z3259,Z3259⟩⟩,⟨⟨Z875,Z4646,Z875,Z875⟩,⟨(R u79 Z1596 79),(R Z5744 u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2684,Z7238,Z2684,Z2684⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,Z5191,Z1105,Z1105⟩,⟨Z1935,Z6428,Z1935,Z1935⟩,⟨Z2878,(R Z7471 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),Z4183,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z5359 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6800,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R Z3073 u64 64),Z7674,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4392,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨Z2415,(R Z7038 u80 80),Z2415,Z2415⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩,⟨⟨Z945,Z4725,Z945,Z945⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5835,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u114 Z2707 114),(R Z7286 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z5077 u90 90) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1787 u43 43),Z6061,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2744 117),(R Z7400 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3830,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1151,Z5231,Z1151,Z1151⟩,⟨Z1966,Z6557,Z1966,Z1966⟩,⟨Z2905,Z7540,Z2905,Z2905⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4254 u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1358,(R Z5413 u90 90),Z1358,Z1358⟩,⟨(R u48 Z2259 48),(R Z6883 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7733,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1534 78),Z5585,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7132,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z7851 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5107,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6253,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2783 117),(R Z7431 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3876,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1182,Z5289,Z1182,Z1182⟩,⟨Z1998,Z6664,Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z7594,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4305 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1386,Z5453,Z1386,Z1386⟩,⟨Z2319,Z6953,Z2319,Z2319⟩,⟨(R Z3209 u122 122),Z7760,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z811,(R Z4546 u103 103),Z811,Z811⟩,⟨(R u96 Z1584 96),Z5702,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2649,(R Z7191 u80 80),Z2649,Z2649⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨(R u53 Z1885 53),(R Z6340 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R (R Z7452 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,⟨(R u96 Z1216 96),(R Z5325 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6734,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z3026 121),Z7641,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z618,Z4354,Z618,Z618⟩,⟨(R u96 Z1426 96),Z5503,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2380 106),Z7018,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3292,Z7787,Z3292,Z3292⟩⟩,⟨⟨(R Z890 u50 50),Z4704,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1634 96),(R Z5748 u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u114 Z2693 114),(R Z7247 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3792,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R Z5196 u90 90),Z1118,Z1118⟩,⟨Z1945,Z6469,Z1945,Z1945⟩,⟨(R Z2884 u64 64),(R Z7476 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4195,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R (R Z5365 u90 90) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6823,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3078 u64 64),(R Z7681 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4408,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1474,(R Z5539 u103 103),Z1474,Z1474⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z7067 u64 64),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3333,(R Z7829 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z954,Z4729,Z954,Z954⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z7302 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5086 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u107 Z1793 107),(R Z6112 u80 80),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2751 117),(R (R Z7410 u64 64) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R Z5247 u103 103),Z1156,Z1156⟩,⟨Z1972,Z6573,Z1972,Z1972⟩,⟨Z2909,(R Z7556 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z514 u15 15),(R Z4265 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1367,(R Z5417 u90 90),Z1367,Z1367⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6907,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z3158,(R Z7740 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z747 79),Z4512,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1541 96),(R Z5659 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7144 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5113,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z6300 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z7438 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3880,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1189,Z5305,Z1189,Z1189⟩,⟨Z2030,(R Z6672 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z7601,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4309 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,(R Z5461 u103 103),Z1390,Z1390⟩,⟨Z2330,Z6964,Z2330,Z2330⟩,⟨(R Z3234 u64 64),(R Z7765 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4550 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1588 96),Z5706,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2661 u113 113),Z7204,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,Z5171,Z1090,Z1090⟩,⟨(R u117 Z1905 117),Z6361,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2836 117),(R Z7458 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4142,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R Z5332 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6763 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z3036 121),Z7649,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4366,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1439 96),Z5507,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2391 106),Z7024,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u96 Z3299 96),(R Z7795 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R Z911 u90 90),Z4714,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u96 Z1641 96),(R Z5752 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2698,Z7261,Z2698,Z2698⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z5206 u90 90),Z1125,Z1125⟩,⟨Z1949,(R Z6492 u64 64),Z1949,Z1949⟩,⟨Z2892,(R (R Z7482 u64 64) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z395 1),Z4200,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1300,(R (R Z5371 u90 90) u103 103),Z1300,Z1300⟩,⟨(R u107 Z2224 107),Z6839,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3096,Z7691,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z687 78),Z4417,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1498,Z5562,Z1498,Z1498⟩,⟨(R u48 Z2459 48),(R Z7076 u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3341,Z7834,Z3341,Z3341⟩⟩,⟨⟨Z964,(R Z5057 u90 90),Z964,Z964⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R u53 Z2727 53),(R Z7319 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z5091 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R u53 Z2756 53),(R Z7417 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,Z5257,Z1163,Z1163⟩,⟨Z1976,Z6620,Z1976,Z1976⟩,⟨(R u57 Z2916 57),Z7575,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4270 u90 90) u103 103),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1372,Z5428,Z1372,Z1372⟩,⟨(R u106 Z2282 106),(R Z6934 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7751,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4535 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1564,Z5682,Z1564,Z1564⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7159,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5135,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z6312 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),(R (R Z7443 u64 64) u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3884,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),Z5309,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2038 48),(R Z6700 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2953 57),Z7618,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4315,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,Z5484,Z1398,Z1398⟩,⟨(R Z2346 u105 105),(R Z6981 u64 64),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3245,(R Z7775 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z854 65),Z4640,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,(R Z5729 u103 103),Z1592,Z1592⟩,⟨Z2671,Z7221,Z2671,Z2671⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3760,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,Z5187,Z1098,Z1098⟩,⟨(R Z1919 u103 103),Z6392,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2857 u103 103),(R Z7465 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z351 4),Z4178,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1231,(R Z5339 u90 90),Z1231,Z1231⟩,⟨(R u106 Z2173 106),(R Z6787 u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3040 121),Z7662,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4376,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1453,Z5527,Z1453,Z1453⟩,⟨Z2401,Z7031,Z2401,Z2401⟩,⟨(R u96 Z3308 96),(R Z7816 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z935,Z4719,Z935,Z935⟩,⟨(R u96 Z1650 96),Z5831,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u114 Z2703 114),(R Z7277 u64 64),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨Z1954,Z6524,Z1954,Z1954⟩,⟨Z2897,(R (R Z7488 u64 64) u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,(R Z5394 u90 90),Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R Z6862 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3100 u122 122),Z7701,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4472 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1507,Z5577,Z1507,Z1507⟩,⟨(R u48 Z2467 48),(R (R Z7081 u64 64) u80 80),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3355,(R Z7839 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z969,Z5065,Z969,Z969⟩,⟨(R u106 Z1743 106),Z5872,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),(R Z7361 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32746 ok32746)
