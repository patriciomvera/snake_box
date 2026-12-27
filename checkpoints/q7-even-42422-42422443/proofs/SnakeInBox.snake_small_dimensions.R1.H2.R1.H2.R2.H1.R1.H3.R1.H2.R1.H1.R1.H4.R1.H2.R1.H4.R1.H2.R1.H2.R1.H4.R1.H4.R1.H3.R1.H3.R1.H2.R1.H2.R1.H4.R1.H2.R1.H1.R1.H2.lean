import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s34612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8560145022098342395936) (lf 90117)) (node (lf 1433647) (lf 136350046027828) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 102262098280506) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131109) (lf 972880880249536572) (lf 8121131109) (lf 8121131109))) (node (node (lf 1155085) (lf 125351036813317) (lf 7010609521500759752752) (lf 1155085)) (node (lf 16577257623) (lf 1035923578652311596) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605901) (lf 9150566958536455831630) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975724) (lf 7674638245168773726220) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1270064576834265098) (lf 1026922978682372154) (lf 1153029269363392572) (lf 1270064576834265098)) (node (lf 4228358177) (lf 138546787516460) (lf 4228358177) (lf 4228358177)) (node (lf 135805726957799) (lf 9372081023002843512934) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244321) (lf 8191291195521168441358) (lf 3244321) (lf 3244321))) (node (node (lf 125355601207458) (lf 125351842578437) (lf 125355601207458) (lf 125355601207458)) (node (lf 15638077641) (lf 1116994970222805044) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 792721501991600160) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 6789122479731647971354) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 3473791) (lf 1044923081460252704) (lf 1597579)) (node (lf 105015105904783) (lf 1035940075085283404) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586627) (lf 9150620990736868098106) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1044959921273897028) (lf 8523800663) (lf 8523800663))) (node (node (lf 96217938927759) (lf 927837185984806917) (lf 1153025970023153712) (lf 96217938927759)) (node (lf 1531963) (lf 918836583665713196) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 1026940568519524438) (lf 140202699612367) (lf 140202699612367)) (node (lf 140203773386943) (lf 1153029266142167052) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684845197) (lf 112157702848517) (lf 8560181067388035842110) (lf 12684845197)) (node (lf 14161600707) (lf 8043618181331607306286) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1022424876948422668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506477) (lf 6936696430122569564182) (lf 3506477) (lf 3506477))) (node (node (lf 15503581351) (lf 1135033558256893957) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1135020364117164084) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1022418281489170468) (lf 7584211047) (lf 7584211047)) (node (lf 3342681) (lf 1153024869035114522) (lf 3342681) (lf 3342681)))) (node (node (node (lf 139269) (lf 112160790339660) (lf 8191201135623248773156) (lf 139269)) (node (lf 7583703057) (lf 10604118102) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1035940071327055948) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 1022439175700070488) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 1153049059767681072) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 1135019264605519916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122060287901856) (lf 1135043453861691478) (lf 122060287901856) (lf 122060287901856)) (node (lf 3482023) (lf 1153003977508569102) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 1117005966346223694) (lf 8560226107782356140102) (lf 105014031999119)) (node (lf 1026932878649893058) (lf 9298086850338686091310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117020816129425608) (lf 1022424877082640398) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227961) (lf 7305703369191469744150) (lf 3227961) (lf 3227961))) (node (node (lf 15637749927) (lf 10603626540) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1135032458745249844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992464) (lf 1044959919260631078) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391845) (lf 7010555469509138186272) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646761) (lf 138549069406332) (lf 8191246172719034187814) (lf 1646761)) (node (lf 93091568025198314593337380) (lf 1117019162029260902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 9371981929517390020684) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 6789077436038792790028) (lf 1007707) (lf 1007707))) (node (node (lf 3422773267) (lf 136347495333893) (lf 1153030368606601272) (lf 3422773267)) (node (lf 8523341883) (lf 1026940568519524396) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 9372081016405773746266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 7674638246268285353998) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 138547525812310) (lf 140751984623704) (lf 11208532131)) (node (lf 5436416071) (lf 9371972905825460846638) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1022435872735952918) (lf 614443) (lf 614443)) (node (lf 3547567) (lf 8191201127926667378710) (lf 3547567) (lf 3547567))) (node (node (lf 11745452171) (lf 95668115521582) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945543) (lf 8486421110491804434490) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 140754334122032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3375473) (lf 8560118000500578123808) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 8191237162221244547104) (lf 90119)) (node (lf 34637770711055) (lf 927843788423544890) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 8412697184591615311930) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 999902478013808700) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887797121270128132100) (lf 7516553221) (lf 7969840213335401267248) (lf 9887797121270128132100)) (node (lf 1107986675349635222) (lf 1144009971319816236) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909938767) (lf 9150611994532729618510) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 6936804511016068513804) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1116994970222804999) (lf 1153030368875036732) (lf 12550627467)) (node (lf 4094107697) (lf 837765192095268910) (lf 4094107697) (lf 4094107697)) (node (lf 135805189808295) (lf 138001326563388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 1153040261392826382) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1117018060974129252) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 112155958018100) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1022420480244023328) (lf 7584194605) (lf 7584194605)) (node (lf 3490127) (lf 6789194537325686030362) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 113258757996549) (lf 6936768495413189017636) (lf 303109)) (node (lf 8781505959783715651750) (lf 1144026466142371916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1135009369001164858) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 124807858061382) (lf 2040055) (lf 2040055))) (node (node (lf 6420178585566483398790) (lf 1026916379263352837) (lf 1153029268558086192) (lf 6420178585566483398790)) (node (lf 94905178124558541550665770) (lf 1026922976333217836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530023070) (lf 1035953265466703958) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9445881521099197104318) (lf 1153049057351761932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103364831690892) (lf 1135019264605519877) (lf 140750239793214) (lf 103364831690892)) (node (lf 97926681079912863791333380) (lf 9150422825756193669166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 124803965747212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440943) (lf 720658409925640214) (lf 3440943) (lf 3440943))) (node (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7516897332) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 1022425978070679588) (lf 8523735143) (lf 8523735143)) (node (lf 3473755) (lf 1153035864151556122) (lf 3473755) (lf 3473755)))) (node (node (node (lf 204817) (lf 10604306518) (lf 1153030367264423972) (lf 204817)) (node (lf 11879694480) (lf 1026940572411920474) (lf 11879694480) (lf 11879694480)) (node (lf 103367511432038939215052822) (lf 1144026463994560588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185305) (lf 127558583386204) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956877) (lf 112159246352436) (lf 8560136028093227171896) (lf 9731956877)) (node (lf 8389107771) (lf 1026933971449659436) (lf 8389107771) (lf 8389107771)) (node (lf 1859683) (lf 1026940569324912730) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 6789122473134578204686) (lf 3211529) (lf 3211529))) (node (node (lf 7010483411371519295630) (lf 1144027563506122757) (lf 999907975236386886) (lf 7010483411371519295630)) (node (lf 56630687948871) (lf 1035923578652639278) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129196200) (lf 124804099964942) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359035) (lf 6936804516513626652694) (lf 3359035) (lf 3359035))) (node (node (lf 12416589993) (lf 10603905068) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1135033558256894004) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 1022420481317765168) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3539301) (lf 792721501521838112) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1812045835) (lf 95666571690028) (lf 1153040263003439142) (lf 1812045835)) (node (lf 12819308723) (lf 138549069316208) (lf 12819308723) (lf 12819308723)) (node (lf 51133398212635) (lf 9298276018015710412876) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056411) (lf 7231844329804901122060) (lf 2056411) (lf 2056411))) (node (node (lf 1252047977019793414) (lf 138546787024903) (lf 1153035866164822072) (lf 1252047977019793414)) (node (lf 12819325087) (lf 1135026961187029036) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644005) (lf 9371981942711529554020) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 7231970431693979353102) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 119854284357637) (lf 140753058463836) (lf 12013854883)) (node (lf 5973286981) (lf 1116988373153480750) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 1022407285701640218) (lf 2056429) (lf 2056429)) (node (lf 3260741) (lf 7969885235038023893014) (lf 3260741) (lf 3260741))) (node (node (lf 26941055131661) (lf 95668115734574) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 9371864826031473524794) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 1022431476971077688) (lf 2007219) (lf 2007219)) (node (lf 3482023) (lf 7674692299359418548256) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 891800693324169248) (lf 548875)) (node (lf 91277957943850287122169870) (lf 1035930179480633402) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 9298140900131284402234) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 140750105632828) (lf 16980549861) (lf 16980549861))) (node (node (lf 112159850864778) (lf 136347495268359) (lf 1153024870511509552) (lf 112159850864778)) (node (lf 3825639465) (lf 5771788332) (lf 3825639465) (lf 3825639465)) (node (lf 1576312102422495310) (lf 9298194954321929224270) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 14093884496544365527102) (lf 8560117989505461846028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073901723) (lf 1135009369739460666) (lf 1153040264479834172) (lf 120409073901723)) (node (lf 1441185969646010416) (lf 1026916379263402030) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076843046387410583718) (lf 1022405085738827788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 1153043559927758862) (lf 3260711) (lf 3260711))) (node (node (lf 10847144907794660253702) (lf 1144039658134208517) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 112157702848564) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 1022431475360464928) (lf 8389501005) (lf 8389501005)) (node (lf 3260753) (lf 8191147086930162090010) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 138547525812229) (lf 8560081973902582349860) (lf 188423)) (node (lf 8781505959233624260750) (lf 1035941174596911182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 9372080998813587701818) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 140752723689542) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574514024582) (lf 95665028186119) (lf 936845485690978352) (lf 7600842271574514024582)) (node (lf 94905178124557991190806554) (lf 1135009369000722476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248805073) (lf 1144039658134208598) (lf 17248805073) (lf 17248805073)) (node (lf 17249067257) (lf 6789077437138304417806) (lf 17249067257) (lf 17249067257))) (node (node (lf 105014166282391) (lf 1144026464598868044) (lf 8560181070686570725444) (lf 105014166282391)) (node (lf 13490495683) (lf 918829989012013102) (lf 13490495683) (lf 13490495683)) (node (lf 108807751456828358694338600) (lf 1022399588314824718) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277107) (lf 6789140491931134230550) (lf 3277107) (lf 3277107))) (node (node (lf 3825541157) (lf 1135043453861691397) (lf 3825541157) (lf 3825541157)) (node (lf 59929625468941) (lf 1026940568519524404) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119)) (node (lf 3195229) (lf 7674584212968361459744) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598041) (lf 125354929872996) (lf 1153049058962374692) (lf 598041)) (node (lf 3959857203) (lf 1135026963469008986) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 9298140910026889052236) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 140752723886174) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805715085) (lf 119852807651335) (lf 855785090444673080) (lf 10805715085)) (node (lf 4094074925) (lf 1144027563506122796) (lf 4094074925) (lf 4094074925)) (node (lf 811043) (lf 1035947768579670106) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 8560009904213916385294) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843072142) (lf 125351037157381) (lf 1153049061244076102) (lf 8191210140627843072142)) (node (lf 127007486173379) (lf 8412697177994545545262) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007725) (lf 1022405086409916438) (lf 1007725) (lf 1007725)) (node (lf 3506491) (lf 7969822184643240591382) (lf 3506491) (lf 3506491))) (node (node (lf 3154485291) (lf 10604118060) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 139646433361972) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 1022431476434206768) (lf 958547) (lf 958547)) (node (lf 3457383) (lf 6936804522011184791584) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10403029131) (lf 102263641554988) (lf 7010591507102250238000) (lf 10403029131)) (node (lf 16577454265) (lf 1144052854421438588) (lf 16577454265) (lf 16577454265)) (node (lf 104576584816600607743361050) (lf 1035941170838683726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68726792364093) (lf 8560009903114404757516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5972893719) (lf 918836587625283642) (lf 1153049060304551992) (lf 5972893719)) (node (lf 140200551866527) (lf 1117018059967332396) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 9298276031209849946212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 1153029266276384782) (lf 3326231) (lf 3326231))) (node (node (lf 55528357404707) (lf 1117012563415990362) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047159881) (lf 9372080992216517935150) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 1022424877887946778) (lf 2056431) (lf 2056431)) (node (lf 3211591) (lf 7969930271034297679894) (lf 3211591) (lf 3211591))) (node (node (lf 33538393350157) (lf 102265185058868) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 8486430117691059191866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 140752723574840) (lf 2056419) (lf 2056419)) (node (lf 3391859) (lf 8560136014899087638560) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 8191291205416773091360) (lf 1138823)) (node (lf 105015240155303) (lf 1144016570537721914) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 9150611983537613340730) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 1022431477776384068) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961593089371192508422) (lf 139646432804869) (lf 7969849220534656024624) (lf 9961593089371192508422)) (node (lf 8120639513) (lf 7516618796) (lf 8120639513) (lf 8120639513)) (node (lf 14967070879) (lf 1144027563506401358) (lf 14967070879) (lf 14967070879)) (node (lf 141304358887647) (lf 1153024868095590412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797005) (lf 112155958018053) (lf 1153049060572987452) (lf 10805797005)) (node (lf 1597507) (lf 1144009971319865390) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1022418279878557708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309867) (lf 6051252714582900473878) (lf 3309867) (lf 3309867))) (node (node (lf 15503532199) (lf 126451354222599) (lf 15503532199) (lf 15503532199)) (node (lf 14698537163) (lf 981897974504865844) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 1044959918857977888) (lf 15906676941) (lf 15906676941)) (node (lf 3178841) (lf 1153022670011826202) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 10603626501) (lf 7674674287159932289060) (lf 1237127)) (node (lf 62125695688749) (lf 1144027565653999694) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154915823812) (lf 9150512914241415659596) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466033208) (lf 1022439175163199568) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 1153040263674527792) (lf 3288473615)) (node (lf 9224227824150620029098) (lf 981896874993221676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564335777) (lf 1144040757645852758) (lf 14564335777) (lf 14564335777)) (node (lf 3187075) (lf 7969669057857863204878) (lf 3187075) (lf 3187075))) (node (node (lf 122606218076311) (lf 1026933973798649934) (lf 1153049061109858372) (lf 122606218076311)) (node (lf 13758963909) (lf 927837186521940014) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 1022413881966198798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473717) (lf 6789194535126662774806) (lf 3473717) (lf 3473717))) (node (node (lf 7046897705) (lf 1144050653854679160) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1144034160575987764) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 846767996055027750) (lf 17114718415) (lf 17114718415)) (node (lf 3277151) (lf 8560036935707285307424) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1384583) (lf 136350046027781) (lf 1153018272770555942) (lf 1384583)) (node (lf 1466531) (lf 1117018062517633124) (lf 1466531) (lf 1466531)) (node (lf 1777865) (lf 9150611993433217990732) (lf 1777865) (lf 1777865)) (node (lf 9445854497302006923448) (lf 7674485122781442850828) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14027071633) (lf 126450682724357) (lf 8560172056890246201400) (lf 14027071633)) (node (lf 16980091067) (lf 7516897324) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1135026961187209306) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 7674593210272011567118) (lf 3293453) (lf 3293453))) (node (node (lf 1319071) (lf 9060614230) (lf 140751447752784) (lf 1319071)) (node (lf 1035941177416278150) (lf 8486529190285791756334) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 909387) (lf 1022420479572934678) (lf 909387) (lf 909387)) (node (lf 3408193) (lf 7305757412386998288406) (lf 3408193) (lf 3408193))) (node (node (lf 3959808043) (lf 95668115243054) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 7600977394952135344186) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 1022439173015715888) (lf 974899) (lf 974899)) (node (lf 3391851) (lf 7674674284960909033504) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13624270987) (lf 5771722757) (lf 828759094633889840) (lf 13624270987)) (node (lf 12819259543) (lf 927837185984806956) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868826) (lf 1144027563506188366) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050138345532) (lf 1153011673955860492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 102263641784378) (lf 1153025970828460092) (lf 1269787)) (node (lf 140200551768223) (lf 1117019159478976556) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 1135033558256975974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277083) (lf 8191246159524894654478) (lf 3277083) (lf 3277083))) (node (node (lf 88253503491431971867082756) (lf 1144034161180262490) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 981886979388424244) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1044959918455324698) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 140747555438614) (lf 3342663) (lf 3342663))) (node (node (lf 90673421184014633310388236) (lf 119857371365428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125265038) (lf 9371873833230728282170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1728691) (lf 891816086956720188) (lf 1728691) (lf 1728691)) (node (lf 3252619) (lf 7674701306558673305632) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 1153025968949411872) (lf 155653)) (node (lf 26941189349391) (lf 138549069316148) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 1116994970223034426) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131061) (lf 1022435875286089788) (lf 8121131061) (lf 8121131061))) (node (node (lf 9887652990688889487364) (lf 125353386082348) (lf 7231970450385677025328) (lf 9887652990688889487364)) (node (lf 855785096216887446) (lf 95665028186156) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 191321265094732) (lf 9298140911126400680014) (lf 191321265094732) (lf 191321265094732)) (node (lf 1153060609606975676) (lf 792710506405560332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10671579275) (lf 102262098051077) (lf 7674737350748855124028) (lf 10671579275)) (node (lf 4228325425) (lf 139646433361964) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777095) (lf 1135043453861691504) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 8560226076996030562318) (lf 3277089) (lf 3277089))) (node (node (lf 125355601207458) (lf 125353386180708) (lf 125355601207458) (lf 125355601207458)) (node (lf 15638143177) (lf 1135009369000722484) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 1022413883174158368) (lf 7584194661) (lf 7584194661)) (node (lf 3408207) (lf 6936696432321592819738) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1153043561135718432) (lf 1597603)) (node (lf 105015105872015) (lf 112160790151244) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586579) (lf 9298194943326812946490) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 140752723673156) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198713999) (lf 927837185984806919) (lf 7674728336952530599984) (lf 113811198713999)) (node (lf 33539064422427) (lf 927843783054671916) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245034143) (lf 119854284357718) (lf 122610245034143) (lf 122610245034143)) (node (lf 9445881521099734106334) (lf 8560226075896518934540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319053) (lf 112159246647372) (lf 1153030369009254462) (lf 1319053)) (node (lf 8338874188302428700867) (lf 8412553062806469427246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1022425976460066828) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 7231844335302459260950) (lf 3522861) (lf 3522861))) (node (node (lf 8486285992611741450374) (lf 1135033558256893959) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140427) (lf 1144027563506122804) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523751535) (lf 846766896543399972) (lf 8523751535) (lf 8523751535)) (node (lf 3359067) (lf 7674728324857902694426) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204805) (lf 113260301967438) (lf 1153024869706203172) (lf 204805)) (node (lf 91882494582086001678942224) (lf 136350046027862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 112157702930508) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283609) (lf 1044959922616074328) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3288604689) (lf 102258474123269) (lf 7010609525898806263864) (lf 3288604689)) (node (lf 1548349) (lf 1144026463994478636) (lf 1548349) (lf 1548349)) (node (lf 140752388292768) (lf 1144050653250650198) (lf 140752388292768) (lf 140752388292768)) (node (lf 3514795) (lf 1153006176531857422) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 1135020364117164037) (lf 1153035867104346182) (lf 122606218043535)) (node (lf 1630279) (lf 9371873826633658515502) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 1022425976594284558) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277113) (lf 7674638250666331865110) (lf 3277113) (lf 3277113))) (node (node (lf 11879653541) (lf 102265185058860) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 1144039658134208564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 140752723427366) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424613) (lf 7231916398394055458848) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109962438246534) (lf 139648580960261) (lf 1153030367398641702) (lf 109962438246534)) (node (lf 11363716799950966136882) (lf 1135033560538775654) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52233044189267) (lf 1117004865827897420) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007675) (lf 6051252709085342334988) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 136347495333895) (lf 936849883737489464) (lf 1237015)) (node (lf 8523341871) (lf 1035947767908483116) (lf 8523341871) (lf 8523341871)) (node (lf 107598382910851810972958756) (lf 1035953266137808996) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260687) (lf 1153018271159943182) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 139646433148933) (lf 1153049062452035672) (lf 11476967587)) (node (lf 5973286983) (lf 1035923579323858990) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 124804636835862) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178821) (lf 1153024868766679062) (lf 3178821) (lf 3178821))) (node (node (lf 12550758563) (lf 981880386882322478) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 918836586081779770) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 846777891659677752) (lf 2023669) (lf 2023669)) (node (lf 3408241) (lf 1153022670414479392) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 3375485) (lf 8560172043696106668064) (lf 548871)) (node (lf 91276186993368266130636814) (lf 102265185288250) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716465226540187664) (lf 8486484160886587736122) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980582645) (lf 1022439173821022268) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797121270329483268) (lf 7516553223) (lf 846773493143404592) (lf 9887797121270329483268)) (node (lf 1107989974287171734) (lf 102258474123308) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451415) (lf 9298185947122674466894) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 7010591487311040937996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111115) (lf 1116994971229945914) (lf 8191291220809935880252) (lf 14698111115)) (node (lf 4094107681) (lf 918829986595897390) (lf 4094107681) (lf 4094107681)) (node (lf 9076870068535266394310) (lf 1022395190134030348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 999877188910809102) (lf 3162407) (lf 3162407))) (node (node (lf 10846892702916925472774) (lf 1135032458745249797) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996939) (lf 981896874993221684) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 1022421579755667488) (lf 8389501029) (lf 8389501029)) (node (lf 3178833) (lf 7010555466210603302938) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 9060401157) (lf 7010555471708161441828) (lf 565253)) (node (lf 8781442908838841073806) (lf 113260301566030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1144016568390123578) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 999907975571947590) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600770206283894702214) (lf 1035923578652311557) (lf 7674737344151785357360) (lf 7600770206283894702214)) (node (lf 94905178124558541550665754) (lf 1035930175722176556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967054545) (lf 125351842578518) (lf 14967054545) (lf 14967054545)) (node (lf 9408965512754617893054) (lf 5903633721598635327502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357615255) (lf 1135019264605519879) (lf 1153043563148984382) (lf 88521357615255)) (node (lf 11953940559313576148996) (lf 9297996778346138517550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 1022439170599796748) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 8191075027137100775446) (lf 3457327) (lf 3457327))) (node (node (lf 3825541159) (lf 138546787516421) (lf 3825541159) (lf 3825541159)) (node (lf 59929625501773) (lf 136347495612468) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927759) (lf 1022431475628900388) (lf 7449927759) (lf 7449927759)) (node (lf 3490139) (lf 1153043560733065242) (lf 3490139) (lf 3490139)))) (node (node (node (lf 335889) (lf 119857371734106) (lf 8560226089090658467876) (lf 335889)) (node (lf 97318457376912) (lf 1035947771666677850) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038389123694614) (lf 8486484170782192386124) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185273) (lf 17181728860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805715087) (lf 113258757996596) (lf 1153024871048380472) (lf 10805715087)) (node (lf 33539064504365) (lf 113257214492716) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 9150612001129799385178) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7231844330904412749838) (lf 3227913) (lf 3227913))) (node (node (lf 8191075032088930599054) (lf 1144027564110495822) (lf 140750776664134) (lf 8191075032088930599054)) (node (lf 98530627489893313900199942) (lf 95665028513838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020815994978472) (lf 1044959917650018318) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391803) (lf 7231952421693516349462) (lf 3391803) (lf 3391803))) (node (node (lf 15637815465) (lf 119857371365420) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 1144040757645852724) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312604388730732592) (lf 846773495223779376) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3359079) (lf 8191147090228696973344) (lf 3359079) (lf 3359079)))) (node (node (node (lf 5033271307) (lf 3490021381) (lf 999890383050342438) (lf 5033271307)) (node (lf 12416606375) (lf 139648580960368) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825608357357961290) (lf 9372062994310682837068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 7674566187574735667212) (lf 2056379) (lf 2056379))) (node (node (lf 10604437638) (lf 138547525812276) (lf 8191327247407931654200) (lf 10604437638)) (node (lf 17114325179) (lf 1144034160575987756) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 1117018059967430756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 7674692289463813898254) (lf 3211543) (lf 3211543))) (node (node (lf 12013887651) (lf 119854284357639) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 1135002771931398190) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1022418280818081818) (lf 1941707) (lf 1941707)) (node (lf 3293509) (lf 8191246163922941165590) (lf 3293509) (lf 3293509))) (node (node (lf 33538124898341) (lf 1116988375703683118) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439694991) (lf 927843783591706682) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 1022435875017654328) (lf 2023651) (lf 2023651)) (node (lf 3506545) (lf 7969840204539308245024) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 8191246169420499304480) (lf 286739)) (node (lf 91277957943850287122137102) (lf 102265185501242) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 9371927876426256826426) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 140750105829436) (lf 2072821) (lf 2072821))) (node (node (lf 1171471) (lf 136348502523948) (lf 7231979457584931782704) (lf 1171471)) (node (lf 3825639449) (lf 119852807651372) (lf 3825639449) (lf 3825639449)) (node (lf 1576329145188302926) (lf 9371981930616901648462) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 115457101795695841518534718) (lf 1153022669072302092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868939) (lf 1144016568994218042) (lf 999902477678247996) (lf 120409073868939)) (node (lf 1441185969646010400) (lf 95665028235310) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076870067985174806694) (lf 1022407284762116108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 1153049057485979662) (lf 3309863) (lf 3309863))) (node (node (lf 10847144907794593103878) (lf 1144039658134208519) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 1117004865827602484) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 1022435873407041568) (lf 8389500973) (lf 8389500973)) (node (lf 3342673) (lf 1153018271965249562) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 10604306476) (lf 1153018272636338212) (lf 319495)) (node (lf 1450033) (lf 113260301779022) (lf 1450033) (lf 1450033)) (node (lf 1777861) (lf 927853679196356684) (lf 1777861) (lf 1777861)) (node (lf 66527500640313) (lf 1022435876628267088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 95666572230702) (lf 8191291214212866113584) (lf 1187857)) (node (lf 105016045559987) (lf 1144016568389681196) (lf 105016045559987) (lf 105016045559987)) (node (lf 14966988961) (lf 126451354222678) (lf 14966988961) (lf 14966988961)) (node (lf 17249050873) (lf 6936651389728249266190) (lf 17249050873) (lf 17249050873))) (node (node (lf 122606352326807) (lf 113258758062158) (lf 8560226106682844512324) (lf 122606352326807)) (node (lf 13758931139) (lf 9150503890549486485550) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 1022405085873045518) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))) (node (node (lf 7046766629) (lf 1135043454599921784) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 119854284357684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 140752723410980) (lf 17114718439) (lf 17114718439)) (node (lf 3244381) (lf 8560027928508030550048) (lf 3244381) (lf 3244381)))) (node (node (node (lf 598057) (lf 126454441500774) (lf 6789194543922755797030) (lf 598057)) (node (lf 3959840803) (lf 1144034162723766362) (lf 3959840803) (lf 3959840803)) (node (lf 1549287205854838808) (lf 9371927886321861476428) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445854497302812360888) (lf 140753059471464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456909) (lf 119855827861556) (lf 8191210153817619808312) (lf 11879456909)) (node (lf 8389107765) (lf 119852807929900) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 9298194960918998990938) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 1153009475066789902) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140077751713934) (lf 125351037157383) (lf 8191327260602071187536) (lf 8191210140077751713934)) (node (lf 927851487757353094) (lf 981880383795314734) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893003) (lf 1022407285433204758) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 8191183113528157863958) (lf 3522875) (lf 3522875))) (node (node (lf 3020251171) (lf 136350046027820) (lf 3020251171) (lf 3020251171)) (node (lf 44535523106831) (lf 1135043453861691444) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1022435874480783408) (lf 958515) (lf 958515)) (node (lf 3309929) (lf 7010591498306157215776) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11476770955) (lf 112155286667269) (lf 7231952435987167510576) (lf 11476770955)) (node (lf 12416508055) (lf 95661001654316) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825607806998102042) (lf 113257214558286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 6493992581253686394892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825475609) (lf 927843783054671877) (lf 7674701321951836094524) (lf 3825475609)) (node (lf 12819226783) (lf 1135032458745249836) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 9372063007504822370404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162395) (lf 7674737325460087685134) (lf 3162395) (lf 3162395))) (node (node (lf 29140078370853) (lf 1135026961187028997) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 918836583665713204) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1022425977399590938) (lf 1958091) (lf 1958091)) (node (lf 3227975) (lf 8191291199919214952470) (lf 3227975) (lf 3227975))) (node (node (lf 33538124849165) (lf 112160789856308) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 927843785336537146) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056403) (lf 855787289937690684) (lf 2056403) (lf 2056403)) (node (lf 3424627) (lf 1153024869437767712) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 8560226086891635212320) (lf 1335431)) (node (lf 97318524477583) (lf 927853684028194892) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 9298185936127558189114) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1022435875822960708) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723237347941498886) (lf 139647037456428) (lf 855780692398161968) (lf 81605370723237347941498886)) (node (lf 11511308765289616048152) (lf 136347495333932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587343) (lf 9298276019115222040654) (lf 17114587343) (lf 17114587343)) (node (lf 141304358887615) (lf 7231979437793722482700) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894363) (lf 112155958018055) (lf 7674737351848366751806) (lf 12684894363)) (node (lf 4765294659) (lf 7527109347266800336942) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 846753702403866636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375405) (lf 6125039690877872898070) (lf 3375405) (lf 3375405))) (node (node (lf 11745419427) (lf 126452897808486) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 1026933971449659444) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 140752723378208) (lf 16980484301) (lf 16980484301)) (node (lf 3227993) (lf 7231970438291049119770) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 10603626503) (lf 828752497564123172) (lf 1368199)) (node (lf 7583703087) (lf 119857371365462) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 9298086866831360507980) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543862660726840) (lf 1044959922079203408) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5435957263) (lf 1135002771930857477) (lf 999895880608481328) (lf 5435957263)) (node (lf 9224227824150620029082) (lf 1026932871938015276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248755873) (lf 136347495825494) (lf 17248755873) (lf 17248755873)) (node (lf 3195139) (lf 675618015605342222) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031887) (lf 1035941173053407310) (lf 7969930297422576746566) (lf 105014032031887)) (node (lf 125907840344261) (lf 8043708253324154880046) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915945) (lf 1022418280012775438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522869) (lf 6936768487716607623190) (lf 3522869) (lf 3522869))) (node (node (lf 11342766245) (lf 1144052852273938437) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1035953265466703924) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 1022425978204897318) (lf 17114718383) (lf 17114718383)) (node (lf 3318163) (lf 1153012774809681952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 136350046150776) (lf 8560118003799113007142) (lf 1646727)) (node (lf 12550824099) (lf 1135032461027147876) (lf 12550824099) (lf 12550824099)) (node (lf 2040025) (lf 9371972922318135263308) (lf 2040025) (lf 2040025)) (node (lf 9445854496202495295672) (lf 1152999579327774732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14027202705) (lf 126452897726516) (lf 1153029269094957112) (lf 14027202705)) (node (lf 16912982202) (lf 136347495612460) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 1144034160576168026) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 8191102044336818536462) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 136347495612421) (lf 8560289163674697580624) (lf 1319057)) (node (lf 1035941177349128326) (lf 1026916380069101614) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909355) (lf 1022424877619511318) (lf 909355) (lf 909355)) (node (lf 3440961) (lf 7674692293861860409366) (lf 3440961) (lf 3440961))) (node (node (lf 90067113590792198824411146) (lf 837765198806204462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 918836584336949306) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 1044959919931719728) (lf 811091) (lf 811091)) (node (lf 3457387) (lf 7969822190140798730272) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11476885643) (lf 9060401196) (lf 8191183127821809025072) (lf 11476885643)) (node (lf 12013854871) (lf 95663283355692) (lf 12013854871) (lf 12013854871)) (node (lf 1126021967331803290) (lf 8412697195586731589710) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852565098911132447113276) (lf 6789194529629104635916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1270046982567772170) (lf 981886979388424197) (lf 7674728343549600366652) (lf 1270046982567772170)) (node (lf 1144019321196232862) (lf 1135033558256893996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798886) (lf 1144040757645934694) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293467) (lf 8560181040999756775438) (lf 3293467) (lf 3293467))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703877) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 1026922976333217844) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 140752723329050) (lf 2056363) (lf 2056363)) (node (lf 3375437) (lf 8560289131788860375062) (lf 3375437) (lf 3375437))) (node (node (lf 90673421238059478307651596) (lf 125354929586228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 981886979388653626) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056518695862450) (lf 1022425979681292348) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3375481) (lf 7969849211738563002400) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7674728328156437577760) (lf 286725)) (node (lf 26941189316623) (lf 139648580960308) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1135009369000951866) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566565) (lf 103360737542204) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797105876965343236) (lf 126450682658821) (lf 7305757426680649449520) (lf 9887797105876965343236)) (node (lf 1107989974287270054) (lf 1116988373152940076) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 191323345494092) (lf 8486529207877977800782) (lf 191323345494092) (lf 191323345494092)) (node (lf 1153060609606910140) (lf 8191147079233580695564) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550660251) (lf 102263641997370) (lf 7969885255928744820796) (lf 12550660251)) (node (lf 4228325409) (lf 1144050653250650156) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 1144050653250650224) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 1153035863346249742) (lf 3326241) (lf 3326241))) (node (node (lf 15302172834) (lf 1117018059967332357) (lf 15302172834) (lf 15302172834)) (node (lf 1663051) (lf 1144016568389681204) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1022418281220735008) (lf 8389533805) (lf 8389533805)) (node (lf 3440975) (lf 7231844337501482516506) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106663500660870) (lf 3539327) (lf 1153049058693939232) (lf 106663500660870)) (node (lf 131404458745999) (lf 1117004868378099788) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794259) (lf 9371981919621785370682) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 1022431477910601798) (lf 17114800375) (lf 17114800375))) (node (node (lf 96217938911371) (lf 927837189810274350) (lf 882802290162434096) (lf 96217938911371)) (node (lf 34638576050203) (lf 102260353220652) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 1117012562409111638) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106302) (lf 1153035863212032012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1548449) (lf 1117004865827602437) (lf 1153035866567475262) (lf 1548449)) (node (lf 1613893) (lf 8486340039101441851438) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022431474018287628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 7674566193072293806102) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 119852807929908) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1022420480512458788) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 8560172040397571784730) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335877) (lf 10603905029) (lf 882795693092667428) (lf 335877)) (node (lf 97318457376912) (lf 138549069316182) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151174) (lf 1117004865827684428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283577) (lf 140752723837016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5436088337) (lf 102263641554996) (lf 7674692312553558081592) (lf 5436088337)) (node (lf 4094124085) (lf 113255469662252) (lf 4094124085) (lf 4094124085)) (node (lf 140752388227232) (lf 1144052852273938518) (lf 140752388227232) (lf 140752388227232)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592727) (lf 1135020364117164039) (lf 8191327255104513048646) (lf 122608365592727)) (node (lf 56630151028807) (lf 981880382318886958) (lf 56630151028807) (lf 56630151028807)) (node (lf 1049465172316979368) (lf 1022431474152505358) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309881) (lf 8560081966206000955414) (lf 3309881) (lf 3309881))) (node (node (lf 12416524453) (lf 112160789856300) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 126451354222644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111225344864161882050265136) (lf 1022418282294476848) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3457381) (lf 7674638256163890004000) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 139648580960263) (lf 8191291208715307974694) (lf 1138699)) (node (lf 11363716799950764785700) (lf 1144040759793533030) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52233044189259) (lf 1135019264605814860) (lf 52233044189259) (lf 52233044189259)) (node (lf 2072827) (lf 6493974566855176880140) (lf 2072827) (lf 2072827))) (node (node (lf 1252013892092182534) (lf 136348502523956) (lf 8191291218610912624696) (lf 1252013892092182534)) (node (lf 69823216705583) (lf 119854284357676) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 9150621013826612281444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 6936804512115580141582) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 139647037456470) (lf 1044957166320730204) (lf 12013838499)) (node (lf 7047028807) (lf 9150620984139798331438) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1022439171270885398) (lf 1958125) (lf 1958125)) (node (lf 3195205) (lf 855766398747000854) (lf 3195205) (lf 3195205))) (node (node (lf 12550758539) (lf 1026916383156109358) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 9150503897146556252218) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 1022420481854636088) (lf 2007267) (lf 2007267)) (node (lf 3441009) (lf 7010609512704666730528) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 1153029267484344352) (lf 155659)) (node (lf 91277957943850287122169894) (lf 981886983952089146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 981886980865081402) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712114405) (lf 1044938474623098940) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472331) (lf 9060614188) (lf 8191201142220318539824) (lf 13758472331)) (node (lf 1107989973884518550) (lf 112155286732844) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451407) (lf 9371972923417646891086) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 7231952416195958210572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373275) (lf 1135009369000722437) (lf 1153035866433257532) (lf 14698373275)) (node (lf 4094042145) (lf 95663283404846) (lf 4094042145) (lf 4094042145)) (node (lf 9076870068535266394278) (lf 1022399588180606988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 140747018567694) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 1135032458745249799) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1026932871938015284) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 1022424878290599968) (lf 7315693645) (lf 7315693645)) (node (lf 3211601) (lf 7231916395095520575514) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 9060614149) (lf 7231916400593078714404) (lf 1105927)) (node (lf 8781505959783715651726) (lf 981897979068366926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777875) (lf 9298276008120105762874) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 1022439174492110918) (lf 2089207) (lf 2089207))) (node (node (lf 7600842263877932630150) (lf 1035923580867362862) (lf 8191246178216592326704) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 102262098051116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248805081) (lf 1117018059967332438) (lf 17248805081) (lf 17248805081)) (node (lf 141304359002361) (lf 6124994650483552600078) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88521357615247) (lf 1135019265344110668) (lf 1153049060707205182) (lf 88521357615247)) (node (lf 11953940561512599404548) (lf 9371783754641110941742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 1044959917515800588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522863) (lf 8560009908611962896406) (lf 3522863) (lf 3522863))) (node (node (lf 7046766631) (lf 138547525812336) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 138546787303476) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 1022435873675477028) (lf 8523735119) (lf 8523735119)) (node (lf 3539291) (lf 1153049058291286042) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598033) (lf 125354929586181) (lf 1153035864822644772) (lf 598033)) (node (lf 11879645328) (lf 119857371545690) (lf 11879645328) (lf 11879645328)) (node (lf 1777753) (lf 981896876469731404) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 1044959923018727518) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456911) (lf 9060401204) (lf 7674701319752812838968) (lf 11879456911)) (node (lf 68723570860085) (lf 1117005965339246636) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 9298185953719744233562) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 7674566188674247294990) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 119852807929863) (lf 8560289158177139441734) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 1116988373153267758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 140752723230734) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 7305739397988488773654) (lf 3440955) (lf 3440955))) (node (node (lf 15637881001) (lf 125354929586220) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784587) (lf 136347495825460) (lf 52232238784587) (lf 52232238784587)) (node (lf 974965) (lf 1022424879364341808) (lf 974965) (lf 974965)) (node (lf 3408231) (lf 8560081971703559094304) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1812062219) (lf 3490021383) (lf 1153049059096592422) (lf 1812062219)) (node (lf 12416606359) (lf 1135043456143425656) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825608357357961242) (lf 9372081008709192351820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 720652912367501324) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 139646432870407) (lf 1044936275599786040) (lf 2214797335)) (node (lf 105015911243935) (lf 1035953265466703916) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 1135032458745348196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 1153024868229808142) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 119855828041818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1144009971320356910) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 846761398985261082) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 8560181045397803286550) (lf 3342661) (lf 3342661))) (node (node (lf 33538393350181) (lf 1135002774213197870) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439662223) (lf 8043708259921224646714) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023635) (lf 124806918537272) (lf 2023635) (lf 2023635)) (node (lf 3539313) (lf 846764697050382368) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 8560181050895361425440) (lf 548883)) (node (lf 105015240155307) (lf 1116994972773449786) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 8486529196882861523002) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 140754334220348) (lf 2007269) (lf 2007269))) (node (node (lf 43433863553039) (lf 138546786959365) (lf 7305766433879904206896) (lf 43433863553039)) (node (lf 8120639541) (lf 125351036878892) (lf 8120639541) (lf 8120639541)) (node (lf 14967070927) (lf 1117005965339525198) (lf 14967070927) (lf 14967070927)) (node (lf 141304358953183) (lf 7010609501709550452748) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 981886983952621706) (lf 927853678659469317) (lf 140750105575484) (lf 981886983952621706)) (node (lf 1441185969645944864) (lf 1116988373152989230) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1908841) (lf 1022408384273760268) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 5903651740395191353366) (lf 3326247) (lf 3326247))) (node (node (lf 11745435815) (lf 1144039658738401380) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 1135019264605519924) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 124805307924512) (lf 7315497005) (lf 7315497005)) (node (lf 3424599) (lf 7010591495007622332442) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 95668115193863) (lf 6936804524210208047140) (lf 581639)) (node (lf 26941189365801) (lf 1117005967889727566) (lf 26941189365801) (lf 26941189365801)) (node (lf 2007257) (lf 8043708269816829296716) (lf 2007257) (lf 2007257)) (node (lf 13872496543863466164312) (lf 124808529150032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1140973581) (lf 1116988373152940037) (lf 8560226095687728234544) (lf 1140973581)) (node (lf 103916399583387) (lf 927853678659469356) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248805025) (lf 1117019159478976598) (lf 17248805025) (lf 17248805025)) (node (lf 141304291885304) (lf 7305586271203111387150) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 105014166282383) (lf 981897977524863054) (lf 1153035866970128452) (lf 105014166282383)) (node (lf 125907840311491) (lf 9298077843139431333934) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1022407284896333838) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391797) (lf 8191102048734865047574) (lf 3391797) (lf 3391797))) (node (node (lf 3825606697) (lf 1144050653250650117) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 1117012562409111604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 1022413883576811558) (lf 16040911055) (lf 16040911055)) (node (lf 3342685) (lf 1153011675298037792) (lf 3342685) (lf 3342685)))) (node (node (node (lf 79791760605869320014184452) (lf 10604118021) (lf 7305703377987562766374) (lf 79791760605869320014184452)) (node (lf 11289668610479358230546) (lf 1035953269224816740) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12691900403601495359512) (lf 8486529206778466173004) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812229816) (lf 5534662810227242549260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14026940557) (lf 125351036878853) (lf 1153025970560024632) (lf 14026940557)) (node (lf 8389107757) (lf 125351037157420) (lf 8389107757) (lf 8389107757)) (node (lf 1892579) (lf 9371981937213971415130) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 1153011674090078222) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 125353386082390) (lf 999913472794525776) (lf 1318945)) (node (lf 8486430125394151096454) (lf 9150566940944269787182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1022408384944848918) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 8560117995003019984918) (lf 3350935) (lf 3350935))) (node (node (lf 3959791659) (lf 138549069316140) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 1144050653250650164) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 124806381666352) (lf 974947) (lf 974947)) (node (lf 3342697) (lf 7231952427191074488352) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624254603) (lf 113254932512773) (lf 7674674293757002055728) (lf 13624254603)) (node (lf 16577405079) (lf 837765192095219756) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066907) (lf 1117005965339312206) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347516) (lf 7231862344203410636812) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972959257) (lf 927843783054671879) (lf 7969849227131725791292) (lf 5972959257)) (node (lf 17114325167) (lf 1144039658134208556) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 9372081021903331885156) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 7969885230639977381902) (lf 3195163) (lf 3195163))) (node (node (lf 55528894308389) (lf 1135026961925505114) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 927843783054671924) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 1022431474957811738) (lf 1958059) (lf 1958059)) (node (lf 3260743) (lf 8560226081394077073430) (lf 3260743) (lf 3260743))) (node (node (lf 90671650296583557193433100) (lf 113260301500468) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781587041621250719886) (lf 9150512904345811009594) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 882808887701962812) (lf 1859795) (lf 1859795)) (node (lf 3473779) (lf 7231979448788838760480) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1153035864554209312) (lf 1597575)) (node (lf 105015240155279) (lf 112160789938252) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 9371972912422530613306) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 124807723843652) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105863934074886) (lf 95666571739182) (lf 8191210149419573297200) (lf 9961593105863934074886)) (node (lf 16711622825) (lf 138546787024940) (lf 16711622825) (lf 16711622825)) (node (lf 14966972575) (lf 9372062995410194464846) (lf 14966972575) (lf 14966972575)) (node (lf 141304358756543) (lf 7674728317161321299980) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269901) (lf 112159246434380) (lf 891817185998585918) (lf 1269901)) (node (lf 13356277955) (lf 7600896323561772761134) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1022420478901846028) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440941) (lf 6493974572352735019030) (lf 3440941) (lf 3440941))) (node (node (lf 127005338427555) (lf 1117019159478976517) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504387) (lf 113257214492724) (lf 14698504387) (lf 14698504387)) (node (lf 138554371768524) (lf 1022408385884373028) (lf 138554371768524) (lf 138554371768524)) (node (lf 3277145) (lf 7674692296060883664922) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 10604306484) (lf 8560118002699601379364) (lf 1630343)) (node (lf 7583703085) (lf 125354929586262) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 981896874993303628) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496542763149099064) (lf 140752723771472) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214731789) (lf 1135002771930857479) (lf 140749300269104) (lf 2214731789)) (node (lf 9224227824150619963546) (lf 112157702848556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248690337) (lf 138546787516502) (lf 17248690337) (lf 17248690337)) (node (lf 3416479) (lf 8191029986742780477454) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 113258758275150) (lf 936857580318883910) (lf 122606218076303)) (node (lf 15369576645) (lf 927837188266770478) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 846754801915494414) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 7010555464011580047382) (lf 3178809) (lf 3178809))) (node (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 125351842578484) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 1022431475763118118) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 6789194540624220913696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 138549069316101) (lf 1153022670817132582) (lf 1384593)) (node (lf 31339638579237) (lf 1144039660281905252) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885001) (lf 1035940071998275660) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 5903633720499123699724) (lf 1024123) (lf 1024123))) (node (node (lf 7674638256168252850316) (lf 7516618757) (lf 7969885253729721565240) (lf 7674638256168252850316)) (node (lf 1564735) (lf 138546787303468) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 9298276025712291807322) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 1153012773601722382) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 136348502523990) (lf 1153043564356943952) (lf 2617548835)) (node (lf 1646665) (lf 9150611976940543574062) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022425977131155478) (lf 811051) (lf 811051)) (node (lf 3473729) (lf 7969840199041750106134) (lf 3473729) (lf 3473729))) (node (node (lf 11745452195) (lf 918829992099020846) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 8043699252721969889338) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 1044931878828441648) (lf 811059) (lf 811059)) (node (lf 3506539) (lf 828750298540867616) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13624369291) (lf 119852807585797) (lf 8560118009296671146032) (lf 13624369291)) (node (lf 12819161239) (lf 981880382318559276) (lf 12819161239) (lf 12819161239)) (node (lf 1126020317460381850) (lf 8486484171881704013902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719037) (lf 7010555458514021908492) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1270064574753816586) (lf 981886982408585274) (lf 882808887232200764) (lf 1270064574753816586)) (node (lf 4228358201) (lf 1144040757645852716) (lf 4228358201) (lf 4228358201)) (node (lf 108202919607636519910162470) (lf 9298276032309361573990) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3178785) (lf 1153030365788028942) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414891845003001860) (lf 1035953265466703879) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 1035930175722176564) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1022407286104293408) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 1153049058022850582) (lf 3457357) (lf 3457357))) (node (node (lf 90673421238057828838834188) (lf 126454441230388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1026922976333447226) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 936852083230507068) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 855771896305139744) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 882793494069411872) (lf 548869)) (node (lf 25841409253391) (lf 918836589168787514) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 1144016568389910586) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566517) (lf 124807186972732) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017446539126980612) (lf 126452897726508) (lf 7674692308155511570480) (lf 81000834017446539126980612)) (node (lf 1107989974287270038) (lf 1135002771930857516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 1026933972255146062) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 1153018271025725452) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698143899) (lf 1116994970222804997) (lf 8191246184813662093372) (lf 14698143899)) (node (lf 4228259873) (lf 1144052852273938476) (lf 4228259873) (lf 4228259873)) (node (lf 131407143297191) (lf 1144052852273938544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 8191327224318187470862) (lf 3195173) (lf 3195173))) (node (node (lf 15302197413) (lf 1117018059967332359) (lf 15302197413) (lf 15302197413)) (node (lf 5302231115) (lf 927853678659469364) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 846764697520144416) (lf 7584194637) (lf 7584194637)) (node (lf 3457359) (lf 7674566195271317061658) (lf 3457359) (lf 3457359)))) (node (node (node (lf 106501) (lf 9060122629) (lf 8560036937906308562980) (lf 106501)) (node (lf 7010555477762724118670) (lf 1135019266887614540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 1116994970223247418) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 1022435875957178438) (lf 16712130791) (lf 16712130791))) (node (node (lf 113811198828687) (lf 95666572017710) (lf 8560172052492199690288) (lf 113811198828687)) (node (lf 32439015923739) (lf 981886979388424236) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699514015) (lf 1135026961187029078) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099733975230) (lf 140746884349964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1548429) (lf 1117004865827602439) (lf 999903577189875774) (lf 1548429)) (node (lf 11953832472922519257092) (lf 837765195719196718) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 1022435872064864268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 7969714098252183502870) (lf 3408175) (lf 3408175))) (node (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 125351037157428) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1022424878559035428) (lf 7584210991) (lf 7584210991)) (node (lf 3440987) (lf 8560226083593100328986) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598021) (lf 10603905031) (lf 1153029267752779812) (lf 598021)) (node (lf 11879694504) (lf 139648580960342) (lf 11879694504) (lf 11879694504)) (node (lf 103367511432038939215151126) (lf 1135019264605601868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 124809468690524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5436219409) (lf 112155286732807) (lf 8191201146618365050936) (lf 5436219409)) (node (lf 4094124077) (lf 981897974504865836) (lf 4094124077) (lf 4094124077)) (node (lf 140751985574048) (lf 8486529214475047567450) (lf 140751985574048) (lf 140751985574048)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592719) (lf 1135020364855738446) (lf 1153040265150922822) (lf 122608365592719)) (node (lf 56630687899719) (lf 1026916379263680558) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150634525732254580904) (lf 1022435872199081998) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326265) (lf 1153018271696814102) (lf 3326265) (lf 3326265))) (node (node (lf 15637749925) (lf 113260301500460) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 1117019159478976564) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510795824) (lf 846773493613166640) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506533) (lf 7969786161343779700768) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1006739467) (lf 139648581034110) (lf 1153035864956862502) (lf 1006739467)) (node (lf 11363716799950966136868) (lf 136350046027888) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52233044189211) (lf 1144026463994773580) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 6789122472035066576908) (lf 2089211) (lf 2089211))) (node (node (lf 10256777027746147745798) (lf 138546787024901) (lf 8560226100085774745656) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 1117012562409111596) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 9298194966416557129828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326223) (lf 1153022669206519822) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 140752387293276) (lf 11476983971)) (node (lf 5436416069) (lf 9298194936729743179822) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1022405086678351898) (lf 1941731) (lf 1941731)) (node (lf 3227973) (lf 7674737329858134196246) (lf 3227973) (lf 3227973))) (node (node (lf 33538393350187) (lf 1035923582410866734) (lf 33538393350187) (lf 33538393350187)) (node (lf 122609439695047) (lf 9298077849736501100602) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007251) (lf 1022425979412856888) (lf 2007251) (lf 2007251)) (node (lf 3457393) (lf 7231970441589584003104) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 7674737335355692335136) (lf 286731)) (node (lf 91277957880799342247591950) (lf 1026922980225876026) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027448525) (lf 9150566947541339553850) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 1044959920737026108) (lf 2040053) (lf 2040053))) (node (node (lf 13758505101) (lf 136347495268357) (lf 8560136023695180660784) (lf 13758505101)) (node (lf 1515577) (lf 113254932578348) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 1035941171509903438) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 7674674273965792755724) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008776331) (lf 1135009369000722439) (lf 8191327249606954909756) (lf 102815008776331)) (node (lf 3825606689) (lf 981880382318608430) (lf 3825606689) (lf 3825606689)) (node (lf 8781695141208057757862) (lf 1022401787203895308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 8560289127390813863950) (lf 3227943) (lf 3227943))) (node (node (lf 10847144904496058220550) (lf 1135032459483644004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1035940071326974004) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 1022425977802244128) (lf 7315693613) (lf 7315693613)) (node (lf 3244369) (lf 7674638252865355120666) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 136348502523909) (lf 8191147092427720228900) (lf 122887)) (node (lf 8781505959783715618958) (lf 1026933975342153806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728709) (lf 9372062984415078187066) (lf 1728709) (lf 1728709)) (node (lf 2023655) (lf 1044959921408114758) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581174406) (lf 95665028186117) (lf 1153030368069730352) (lf 7600842271574581174406)) (node (lf 94905178115550791936065562) (lf 1116994970222805036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967054497) (lf 1135032458745249878) (lf 14967054497) (lf 14967054497)) (node (lf 17249067261) (lf 6493929531958414721038) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357582479) (lf 1144026463994478597) (lf 7674737355146901635140) (lf 88521357582479)) (node (lf 11953940561512800755716) (lf 918829987267182638) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 140752723214348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 1153009475603660822) (lf 3309873) (lf 3309873))) (node (node (lf 3288670245) (lf 139647037456496) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 139646433148980) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 124805576359972) (lf 8523735087) (lf 8523735087)) (node (lf 3178845) (lf 6789140497428692369440) (lf 3178845) (lf 3178845)))) (node (node (node (lf 335897) (lf 125354929586183) (lf 1044925280483508260) (lf 335897)) (node (lf 1466419) (lf 1117012564959494234) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 9150566957436944203852) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 140752387334238) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14026940559) (lf 119852807651333) (lf 7969849224932702535736) (lf 14026940559)) (node (lf 68723570860077) (lf 1135020364117164076) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 9371972930014716657754) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 8191075022739054264334) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104910) (lf 119855827861590) (lf 1153043563685855302) (lf 8191210140627843104910)) (node (lf 98531217821732469624815622) (lf 1135002771931185198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 140754333843470) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 7674674279463350894614) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 126454441230380) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 138546787516468) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 1022425978875985968) (lf 958563) (lf 958563)) (node (lf 3424615) (lf 1153018272367902752) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9597722763) (lf 9060122668) (lf 6936804530807277813808) (lf 9597722763)) (node (lf 12819308695) (lf 1144050655398183032) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825608357357895706) (lf 1026933971449725006) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 8191075021639542636556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410071) (lf 139647037456436) (lf 140749837140024) (lf 3825410071)) (node (lf 140200551866543) (lf 125351842578476) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 1144039658134306916) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 1153025967741452302) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 1117012562409111557) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 9372062977818008420398) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 1022420479841370138) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 1153030366324899862) (lf 3162439) (lf 3162439))) (node (node (lf 26941055082509) (lf 1144009973467955246) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 8412643141396086767674) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 1044959920468590648) (lf 2023603) (lf 2023603)) (node (lf 3359091) (lf 8191201133424225517600) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 936836689597956128) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 1135009371282964538) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 1026922977138868282) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1022425980218163268) (lf 2023543) (lf 2023543))) (node (node (lf 9961448974183116652550) (lf 138547525812268) (lf 7674701315354766327856) (lf 9961448974183116652550)) (node (lf 8120639529) (lf 126450682724396) (lf 8120639529) (lf 8120639529)) (node (lf 17114587355) (lf 1135020364117442638) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953151) (lf 8191201122429109239820) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319067) (lf 927853682484691020) (lf 1153043563014766652) (lf 1319067)) (node (lf 1441184869865881632) (lf 1135002771930906670) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 1022413881831981068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260715) (lf 6936669408524805292054) (lf 3260715) (lf 3260715))) (node (node (lf 127005338443943) (lf 126451354222597) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 1144026463994478644) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 1022439171941974048) (lf 16980484325) (lf 16980484325)) (node (lf 3473751) (lf 7674674281662374150170) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171591) (lf 95668115922990) (lf 7231952429390097743908) (lf 1171591)) (node (lf 3288719405) (lf 1135020366399242318) (lf 3288719405) (lf 3288719405)) (node (lf 2007237) (lf 927853680941187148) (lf 2007237) (lf 2007237)) (node (lf 13872496543863466164280) (lf 999913473130086480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731791) (lf 1116988373152940039) (lf 1153035865627951152) (lf 2214731791)) (node (lf 105015911276699) (lf 112155958018092) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248755921) (lf 1135033558256894038) (lf 17248755921) (lf 17248755921)) (node (lf 3162371) (lf 7674521152677973508110) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031895) (lf 1026933971449659397) (lf 140750642446404) (lf 105014032031895)) (node (lf 15369543875) (lf 9371864819434403758126) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659625) (lf 1022408384407977998) (lf 128108608659625) (lf 128108608659625)) (node (lf 3424565) (lf 1153012774138593302) (lf 3424565) (lf 3424565))) (node (node (lf 7046832169) (lf 1144050653250650119) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 1135026961187029044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 1022418281623388198) (lf 16040911023) (lf 16040911023)) (node (lf 3162463) (lf 6789149504627947126816) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1187975) (lf 10604306544) (lf 8560081975002093977638) (lf 1187975)) (node (lf 1532083) (lf 125354929684580) (lf 1532083) (lf 1532083)) (node (lf 1549304248486395928) (lf 1026932872743518284) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9187586568371679461560) (lf 5903597691702104670220) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879587985) (lf 125353386082356) (lf 7674728341350577111096) (lf 11879587985)) (node (lf 68723570810925) (lf 126450683002924) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 1117012562409291866) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 6494001589552452780046) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 126452897726550) (lf 1044949469739319376) (lf 158331889188880)) (node (lf 1035937878814244998) (lf 9298140893534214635566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 846759199962005526) (lf 909411) (lf 909411)) (node (lf 3375425) (lf 1153022669743390742) (lf 3375425) (lf 3375425))) (node (node (lf 3020251147) (lf 139648580960300) (lf 3020251147) (lf 3020251147)) (node (lf 52232104534031) (lf 1144052852273938484) (lf 52232104534031) (lf 52232104534031)) (node (lf 974931) (lf 999895880944042032) (lf 974931) (lf 974931)) (node (lf 3359083) (lf 7305739403486046912544) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10403045515) (lf 113258757996588) (lf 7969822198936891752496) (lf 10403045515)) (node (lf 12819259559) (lf 918829986595848236) (lf 12819259559) (lf 12819259559)) (node (lf 1126021967331868874) (lf 1135020364117229646) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050675216444) (lf 8191093036038052151308) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5973155865) (lf 927843786880041018) (lf 8191210156016643063868) (lf 5973155865)) (node (lf 17114325151) (lf 126451354222636) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 1117019159479058534) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244315) (lf 891790797719519246) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 1144034160575987717) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 102260353220660) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1022435873004388378) (lf 1859787) (lf 1859787)) (node (lf 3293511) (lf 999881586957320214) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307651620) (lf 10603905076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 9298086856935755857978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859763) (lf 1022424880169648188) (lf 1859763) (lf 1859763)) (node (lf 3539315) (lf 7305766425083811184672) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 999887084515459104) (lf 1335435)) (node (lf 131403519221903) (lf 1026932875830526028) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151171) (lf 1035930176393625658) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 1022439174357893188) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593105863866925062) (lf 837765197262700590) (lf 8560145030894435418160) (lf 9961593105863866925062)) (node (lf 16644513960) (lf 139646432870444) (lf 16644513960) (lf 16644513960)) (node (lf 17114587295) (lf 9372081009808703979598) (lf 17114587295) (lf 17114587295)) (node (lf 140204310257855) (lf 8560172032700990390284) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1548443) (lf 1026932871938015237) (lf 8191246185913173721150) (lf 1548443)) (node (lf 13624729795) (lf 837765193974366254) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 1022421578413490188) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457325) (lf 6789122477532624715798) (lf 3457325) (lf 3457325))) (node (node (lf 15503515811) (lf 1117019160485757030) (lf 15503515811) (lf 15503515811)) (node (lf 14698504331) (lf 1117005965339246644) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1022413883442593828) (lf 1957999) (lf 1957999)) (node (lf 3293529) (lf 8191201130125690634266) (lf 3293529) (lf 3293529)))) (node (node (node (lf 204807) (lf 102265185689658) (lf 7231970443788607258660) (lf 204807)) (node (lf 7583703081) (lf 126454441230422) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 1026932871938097228) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956299961) (lf 124809066020952) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473613) (lf 1135002772669693998) (lf 1153043562209460272) (lf 3288473613)) (node (lf 9224218816401005428890) (lf 1117004865827602476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752388292816) (lf 139646433362006) (lf 140752388292816) (lf 140752388292816)) (node (lf 3449251) (lf 8559964868217642598414) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592731) (lf 1117005965339246597) (lf 8191291226307494019142) (lf 122608365592731)) (node (lf 15369609413) (lf 9150512897748741242926) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899561) (lf 1022420479036063758) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 7231916392896497319958) (lf 3211577) (lf 3211577))) (node (node (lf 12416524455) (lf 95668115193900) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1117018059967332404) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129454063665) (lf 1022435873809694758) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375461) (lf 6936768493214165762080) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 138549069316103) (lf 1153024869840420902) (lf 1646737)) (node (lf 33538930286629) (lf 126454441312358) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 9150621000632472748108) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 6493929530858903093260) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 9060614196) (lf 8191246182614638837816) (lf 1812127763)) (node (lf 4228341807) (lf 139646433148972) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 9372063002007264231514) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 6936768483318561112078) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 138546787303429) (lf 1153049061915164752) (lf 3422871587)) (node (lf 4899528773) (lf 9298185929530488422446) (lf 4899528773) (lf 4899528773)) (node (lf 1007659) (lf 1022431474689376278) (lf 1007659) (lf 1007659)) (node (lf 3522881) (lf 846759199492243478) (lf 3522881) (lf 3522881))) (node (node (lf 12550791339) (lf 927837191353778222) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 8412634134196832010298) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 140752723509296) (lf 679987) (lf 679987)) (node (lf 3285391) (lf 8191183119025716002848) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7453250302387237781643) (lf 119855827861548) (lf 1153022671488221232) (lf 7453250302387237781643)) (node (lf 16577454231) (lf 1026916379263352876) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956382669815962) (lf 981897975981359182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 7231916387398939181068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1270064576834265106) (lf 1026922976333217797) (lf 8191237177614407335996) (lf 1270064576834265106)) (node (lf 4228358193) (lf 136347495825452) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 9372063008604333998182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 936826793993306126) (lf 3211553) (lf 3211553))) (node (node (lf 11275640994) (lf 1035953267681312868) (lf 11275640994) (lf 11275640994)) (node (lf 14564335817) (lf 102262098051124) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 1022408385615937568) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490125) (lf 6493974574551758274586) (lf 3490125) (lf 3490125))) (node (node (lf 90673421238059478307602444) (lf 10604118068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843434573) (lf 1035930175722405946) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389599349) (lf 1022431477239513148) (lf 8389599349) (lf 8389599349)) (node (lf 3424633) (lf 8191210140623480274976) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p34612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b2396c8e509ea1cb417482570cd6068c0b391ec8e5b083c0de81c1242a1cb41748b150c3e168c32f866b031237740e7856d0af215f454d8239213e48345d58517090e122c5df8bb509da04442f3847e9bbb095c33591ec8e5b029c0ef82ed045913be0ef822c841f47bc2778bd5242a083c5e9872d0b262a6a3a5d1e910311cb62b2856f23de07040dd820f17a61b142778bd51bba19742cf868d10321b1c405867505aa2a6a362c5fd0c0a13b45df44ef841e2f4c8f781bb038206fc0de8061031216cc5e385bb162a2f342dc8b9f0aea15c4472862d09de0b7411d82df1702280412b82c1050e044409c8bb517560d642448349215913be5e685850b662f1c2dd8b150b722e7c32e859f0aea15c42b7856511ca08ec3a58b8105d6095c15c909f20564284161851709de1a645df9093213a13b48f185fd212a19d41ec881723e61b14396474b8cba0b240ec820d0e4a1c9c36386bd10161d2c33a85d30551083e1078a9a8e5316f45cf420fa3de083c3948bd51bbb187c0cc8bc68e53083c2d99205178d083e8f781bb038247f45df858f099606f42cf818924022f542dc85bb0b662e7c5e68b15178e074411c920f1bba13ec3e587cd0f9e1b1c35e86bf0fc21f6439485c50ac60f3c1075201979a197c8f781bb038247f45df858f0b3e08f490a868d1032208436386c10fc21cac2e192010a2e2c540cb8bc6a42b0b8c0ca8b14a417197c905521390021f3a900c59f031247ee54d91f783a208e410651ef831247bc0b091fb176a480458a819d0b7a16ec5cf8bd5091a47da8fcd1f909f5483e28a851723fa2efa8fbcbcd178e187c266859f0d16207c35f87cf09f6145c5df861523ed48068fd8bb50cc247bc0b0859f0312483c5ea85b90b662e7c5e3838d242a480426692132317462c2b15215979a16cc2c2858317a62efc30891f6a42713343e68bab0c4648461a484fe8f2f1f443f48796a41f47ec5da866123de0624903920f090e12345cf85b5178e2f3411d82e3099a167c2b9868d1032207c41086c70d7e1b043f087cf0e5613fc10682130686155404983f307fa171a907d1ef241e481e30f9206a41f47ec5da8a9b031219842cf920b83a20b8c905520d8d264794106520b8d262084360872b046e0832904c2e9057147ee8f791fb240f067c5e351fba3f648163118baaa3ef15bc2b291f6a3f713d48f781610ade15948fd8bbf240a15241be861509e547ee8fd8bd3179a1614266859f0312145c30284fb0f961b1c3df87e1101613842c2865d0b3e19d42e181ed153548168f781610ade159430a84eca3f713348f7816902c2167c0c491fb09f614548fe8bbf2407145c5e651fd8ade15948fe520183a22a6a8fdc7cf0d7e207c2cf85730ae215bc2b284250c2617ec23b86810d2a121c5ea868b8cbe1a2a8fbc4ed232213ca8f7cbab23ee47bc2db8bc70b762f5430f865f099a16f45cf859f03120d248fd51f98cbe47e28ffc6130d0147f630884eca3f713fc8fcc7cf0d7e207c34551f7a3de16ec5ea85bd23ea2e7a8f7c8e5034616d42d98b9f17aa47bc8fac48f175547be58a91ef175547ce2cf823b042547c612b91eca3df16cc5ea865f179a167c0c4862123de0b7434988210d821cac50082dd05d247d28f7c5b317aa188432f8bcd0b3e06248f7825717020764172869310421b0439591f2a3df28042d98bd50c42197c5e6859f23de1a4c40e88210d7a1b043d2872b23e247d65c081d923e708ec10651f18b6a2e7c2d98bd5091e197c2ba85710582044407c8bb5083a0e3423951ef8aea15c41728b8123db041416051eb8f4647a640d880aa3cf1fa439551e58e561fa441044ef8a2a0c9426e84ef177d1d0e02a87430d9b1f7c36651e3863a0d528efc1bb23bd040640486fe81ff040400680fea2db18bc8b64fcda3c63ef40dc8fcca3c706d40db8fe0a3c31354283857ea3bf05840c051dd807a0c7c1c78352a0174774805836720350f9e1f3831f06a547761b7836b2009476e1b98375077d476601d81bf00c5475e01e837900c5475681285bf2039474e7e5869d1f9d474626a86670c5617ea8e7c3810c961522383c8090e0d1dbe403876ea39b105403151cb82b2127c26151c98702018a8e3d1c50cf6202c36387490fde0aa42ae85e0a38b153c2aa85e105521fcc400874ca387116c26151c1884a46a63348495235146fe2de83faa37b206c3a451bb8d7a20728b7d16f08fd465626586090b1e46528dcc56d057146de26984eaa36b0aec15e85e90ada1a1a8d9c42508f146c6334839308f946be32f85ad071a1a2c2eb846aa35b209418a875f8d8a1d7a8d5c6790aaa0aa28d4c39908ed469e269833f09e54696303859305ae19d28d1c66b2343095c15c519f8cbe467a8ccc65f23321b1c40591930e961af440e919f8d1e1a442e6854d0ce9464e15585d32325467640e919b901e1d2a8ccc65f0e92206415585d90d1d465e12882a8a32b05dc2725193855a155433a519186fa15228c7c257057d46362b1881d2317203c3ec51898bfe164433a51878c3a461630182950c71460e11b85af05c60c4434691818eae45fe40d8818a2fb164c16a8678a2f7184c343517985ce0ae28bbc6c3104545d623e85f9057d45ce212847ca2e311f48b7c429004945b626a85b70342144a8b5c62d0d55150e0ec81d5150915062a080610a85) (ReplayFast.packedGroup 6 0x459c7c88fab08d248145e984811726393c8f8859f0ae615bc2b2866105862a6c2c986750ac617f430281d1177e2c5419f85b7077e13cc27584152437071c2a451f1a4360b9c90d81df0cd647c4500521ba4e62f5458a921b24ed49e63ec880f0f0549de0eb824905c644aa3a2c7bb0e8949d620e8446a4e7075c335862d0d4549c633582ef0d51498e363871aa4b717bc15c524b8b461a2a902c2d9240948f63ed8562a40b075c92d51f9884a11da362c10d0d8947d632e86210d1d108e33585f904b6108c23f51138cd6444c23c51b38cd6043423d84790afa444e2fc82c083af075c5da810d03ae1b145da480d8d7a20326ecc3ff0b8d1b1633591b2856b19841c485912409075e3308249153647e45c983890b2a075c8fa911283af2a6c8fc8b930b2a198415a80f90d8a2f54913866b0aca15b46ec82d90b2e2f3415f8bbf0b46075c11e85ef243e206436387e10b86145428b923ca2272f4c2409113058619e440586c70f4648ae931846aa227092416a9112a3f3198415a80f90d8a2f5454d922723f2166c35a5227849219ac26984d50af217dc5df8bc7057e163c30f85a905860b643458bd310321814906c6c7101619d28fcca9b0d8a2f5415a80f90cc21f5c8fc920d17a6164c16a9227243d4836124866b05b22f34343920d0bd242ec15f81df048d47e63628bd50fae0ad407c86610cd611a46ec82d9179a1a1c90f85890bd2184440e82bf177e1af40e784cb0fb2158a6ecc6c50d691f5e335859f0b5a16bc5cf8b15071e077c2bf46c5856a03e433082490d5e2f345e9922b0b0a3e7c58a823b23f212042348b931536091c16a81d11bb2375c2b187d70d8e1c6c3f0880b03ee170c910867502de145436251f9856a2f3407c8f9f162a08ec124824721753e7e33581df05de16ec35585ef05810ad67cf91f917aa2f34124920d14020ad4925526f814e0fda936c33f077d47e63448f9f23f249ae33686b4a4d304149215235a46a1e527cfc661049219ac9348bd51f3e2f4c8bd8bcd0b36168c5c9921f0712207435e87a524c93e7e1248a9b05aa3e7c7c8c10514010ad60ef82b5048e3e42934cbcd241a1abc5e9824924ce2a6c12382d52119499e33581df05de16ec15c85ef0d5549962399263883a2eaa930c81b0f4548ae335859f0b42169c5e38b150c560bbc355446f8cc211bc23685592455487e124921f0d15497e32f8690a4bb0b6492dc66b24b3184c341525785de091a92ac2e71629494e2d68690a36b19ac8da5251862a493e406880f0eb1493632e8819103a1b1c35e880b0f4a11bc23685530ba219ca925c105248949260f2810f03d5491e08281eb85d219ac0f552458cd60bc40f552098cd6095c90452438cd6095c17482baa483109c01252398cd60bc43554249a47207940f1857d090e19ac4728249176a04348b7424984922f5491fc48b1755092691c85750cd60bac243916a848f092402e8246a47b14345e35239a472280291dc10d176948e6335921b23e148de3f085c6a46b200440f523387360e5c01252318cbe19cc917c74b245b197c30f85a90d1913fe26684fea44f1d2c33c522585de1a9290ac2f50d4906ee0e081bb09d9481e26a84d9034548068c6868aa3f71b1c3eb85628f57158c405881b0fad1b0e36187aaa3f30b645e951f58c2619ac90a51bb8b221204246865f237619cc40586c70f4620648d751bb891a0e342d6865f0b9a1744345820f08d51cb640787a483af075c35fc161037605fa264c39f08470e740124391872a0e44012420fa3761e920ebc1890e5a075c0ef8a9b162a168c32f91f505c61a448f291f683af2a6c39685a30cd6083c0c488e5244a2e4c8fa9227176a075c211857f072a0e44264868b240e0092264c1890e5a48948fa8423244e2ed40eb838d0b12168c32f881d0d7a1f6435f85630992074430f92008d7f206436387e10b12132c35f44c990321b1c3f0872d244a2e4c9138bb503ae19ac107818923ea108c2bf8391072a0e342c485a309921afe5df861509da145435c44c98b46207435e87d90b12197c2b181d1162a207c35f87cf031223942648bc7033a009235cc23d0b85132628b84fa8847168c26484d309aa2efc5e3861f0a2e47e20f3d213103d075e5c991f50b12168c32f866b03ae079c210c69105ba07ae12b82c083cf166c5e988190d8e202c16a922083af2e4c2cd8bd30b322efc30284cb071a47d42c485a30cbe238c47080f9245a1b1c3df87e11016488416191fb103a1af43d287d908e6158c210842303ae074c0f381eb002e171c27286b708021ae43b18326a3f7197c33591fb0d2148b632f87a3103211cc915c5d70d15489e0869226a453135c26c8024a443166c2cc8bd324422efa913d22517260e4c3359172a44b16242d183ff047a171c3f086c71032488c5d55201a4022f1a911c621091e1a2a3bec7e90ef947ee16e91a08e5b2e7c3968bc723f64802910c6050ce947ee8fd921f8c422eaa90ec80d101e1f8a8fdc2e30b46197c0c4868d10421b0439591faa4370ba45005219a2fe1f8290bc3890cbe481290ac2d90d0d483e2e1920d847a2a6a902c81d0d7a1e9440c86c71016120433985d108d548060d08b14a3fb168c8f9c65f0d1947be11e85c68e5b1cb450051ed821a2e4c2408bb48e5b1cb484fc257212b19ac17481df23d9377626986110b2e)) (q (ReplayFast.packedGroup 6 0x144626a85108a1f1354287450d89aa1432285c4d50a150ae633582b8857719ac15d42bd8cd60af215fc66b057d469632e91a489e7134c27946878cca1a1a342c6650d091a063328680a57f197495f52b98cba4ae25d5c669175548ee334923aa40f00ec9034e7983e207b473c46b78d6e005a965c30f20494b26964823b047a2a1a964cb6b046e2c02190c35709ae0c842fd52c78af215dc03f9228a58b3fcc865830f212145de2d484fa8f13197c2d683dd0d2645dc3c452c38bca17ac328407980f202aa960c037007608aa95fc6610cc6304295eca37091e291295dc58f02ee07da95cc6610cbe338295bc4cb099a339a32dc61f0c4232da32cc6590bc6196a95ac60f084a17ea959c29d00c54a9602c801b03051d4e3a987612549483632e920ca4c745fc3df4e4f8cba393a3a4d2630e914ac626587bf0e6613841308515051e194a957c6050b1619d632e8674a55b1ce438fc7e90e3d47a68c083128cef197433b519783b2465a236c41d091611b2727c67523d2393a3c3c7e90f0d4aae245868aa41b48343a452a9902e1d7c188522f8cba48bc33a52a382ee4a8a953c25104c14a96412922c8f8b09843e287e90e714a8e30484cb0b1e08dc0e882d109c207dc950c7c310021c7294bc237252d4a7e8f3874e8e4b206c392529d82ee369294dc1a71b811b5602a86d501154a668de8756a52f0744106529588b61942949c6290ca11f3e3e788010f094a463f487c48dbb00bc40386dd01314a3e2d484f88d971fe436580548e0b1e4c0ab87550e094a363e1880110214a2e36e88070dfa055a10cc21903451e663cc86e9900e1ba23f8c80f0fe2178293ec15724fa1bb2944c25104c51b5693b86c88203040436a527b85c249ea943c03900760a32942c6090fe720043f985e08e6b203c39a479b8ff21e6a941c6fd2503201c36e527f8f3649f63fc8700a44349f49108ca6a4fb122c2478c828f2f188c222879709f149ee16f8b70a4f31e3493bc8090da9499606c8062a4b70b4c1648b7aa49b122c2468c6ea47f1a4439c522b88ae1b3602a86cd0f39489e0678062a44b46041885221891a31da90fc0ef01ee111a8bdc66522f547fe15691ff08e5485e1908352a42303ac14646c78cd211ec23c85730d8d483e190831d0871481633385bb244947fe3a987610f5946e6333862b0b661a928d0c66923fd45e633291fea2e7496c352479590021e5240cc5a507fe158c93c83da8fb71ef43c447d18b46122c31092008d7b1d843a946918fd21f422b4c2370421075e5e686bd17aa075c2b4923f1769075e35e8bd50b46075c5c0865f0fb60b8434847db8d7a2f540eb8b810cbe160440c881b10161f6c5c9859b24422a6c1678bd28fb720843f487db0d7a2f542d18569176a075c5c0865f0b020e2490b8bd30b2e2efc54d84cb03aa158a727c8190e921a3632f868d0bb20aa22b4c4250ad615a4907847691cb15ac2b491f88f4746f440547818b8608cc11446c78bda1aaa275c5690aca13aa35ec5690aca280424f84eb85ee45aa237c5690aca45aa20ac81b0f010926266921083af09245cf85ad03ae1e9435e881d243d09260eb87a50d7a20743d186c7101646845e98415162a077c124866b243e11bc8cf82c304ae45e2237c2dd1402029c8dc41d7a3422f4c32f81d7049223945c9846f243e15642d68b9f09d6393c9158bb49c9f11bc90f85ad173e075c2518a0089d7120424a8bb488df23945c9846f09d615ac8d08bd3049219ac15a9173176911be8d08bd3049203e4727846ea3db187c2d4868aa35f06841154e4fa3422f4c8f688e589d616048d08bd30cbe2a6c5e682d50b4648843a5921e8e53033405544eba3422f4c20a8b1503be19ac902926509d61ca426984d50bee2efc5e382c10c0a162c16e92308e53197c90282c324ca13ac7278bb5049219ac20a8b1503be1ca423585d70ba246845e988e50cee202c3638819235e487c3478b9f0b3e0b742bf82c1072e0e6c12d80249c9f46845e98415162a077c32f866b244e487c40c86c71016393a91dc5770bea11f2913c59f0b5a15fc1cc8b9e89d713ac5da81d7241f126450047d7869213e2275c2c323422f4c32f848117262a6c2c992270fae487c40c86c70fc2202c33a85fd0c0a2efc19f84eb0a2a483c5e6446fa47649342375205a40a499607c8415162a077c32f82490cd623940868109176a48a43949264a4e717a412d92558872490e19980248e530e141c687290afd468616c8415162a077c33592432341491628b85c2a487105492a5205882a2c540ef866b05ce0af28f8c1c9053d46e62cf85a9046206845e34415882a28028c7c2d522e308dc18a4fab871e0efa7c8c37d00c5393e33c859117262eae1c991728fb319ac23482bf22ea096c264474185b219ac2cd917a8e5719ac34186850bd246e2379c6fd0d8b201c37946c18d9a0152234c66b0afa078c0f29170882b105441086c10e56207435e87a510321b1c3ab82e904ae0b8c2d7865f03ae0924335849d09322e7c5da8bab071a188420e847301f20b0492181cf05862a6c11b920b2306084418a81ab01e602540ab829b08431c043fc8740882b16bc90f41d7a3e215d47c881d717aa491450041d79f221b145da824923e2167c2ba86610cd610847c891f10aea19ac8c7881d0d7a1f6440c86c710161b145da824903ae) (ReplayFast.packedGroup 6 0x4e8694684dea73f1764154539d81be03929cdc0b9016e3f129ccc06d01314e5e06280bb1d8d4e5637680e4a72718bc289539186da38ea9c7c15d031d4e367138dbf09ee390a9c5c1d9042145de1b99176a7131eec40f5387843a0334122538585aa0b241698a8aa7070d0c22553818b2619e29b9c25726e54dfe2da857ea6fb16bc349537b8e6e098a9bcc257050d4dde17781df240a17bc16042bb85760af42f785750d494dd612882c505554dce173937183be0b029b7c79908a94db630c868e8ff30bbc3fc536b83420a329b4c0c1081a49e404353678b2219e29b2c57505814d8e12b85faa6c30e0c2a5535f82ee1824270535d8ac20ac29adc5d90d254d6616687de8fcf18b42dd87e6a6af02f404553478b224d1a9aac58b0b262bba94ac62525294d4e2dd82ef0d554d461c685b107bd4d3e31286a6a69b01bc012534b8c4e144a9a4c5af16c519ee2c8867aa68f164c55e517d8b6245f29a2c5150a194d0e368880aa6831b2c370533f84c24cf639d85e0a677145427647f98b76077c3fc53398aae1a2a199c33308711f6608687d8a66f04348d85335858e075415653338f761d32998c29504c54cbe36188230d1d46d616c91b4a65b078c0f29240a6570e4c8fc51c78a66471a994c62b0b661a8a993c59305aa19d2992c7610f1d4c8e8bf846b0ab21a2a990d29109bd4c7e328850b089a0d0c222531d8a2a0d0c28550e1a1c211047ab52f18726166419f92f109560efa98dc44d0c694c662128438a62f1d2c33a531582ca05fa989c31d06a514e62d9862b0a26142c0e0854a88bf117c29c8650a6230d0421c530f8ece0cba986c72d08d54c2e193876d00a94c263eb8635260f1e443fd433b8b320cec8db53058fe22072981c1df04614bb62cb92eca60301dc054445d8c1e117432a52ff901a1ff297ec60b25614bee0e68544a5f3180428c8636a5ef07342a452f588b6183c32842b983be0ae2058c0770161471e2cc91c68cf747ac33d52f3873247e2978c425067e10e2977c0170dbd4bb630891b6a5d7103c974c38f25cf166493652e580ee02aa971c56b0d014b86207838f07e14b7e2dd86250d454b7622d8658a5b716ec35452d98b2219ca8fbc59923ed4b5e2cd9178a5ab165c8bc52d38bfe4b462c88481251e47ac33952cf819e02ba966c7870f514ad62cd8684a563166c340528f883a12041c4846aa47b16e424d86a2a42b166c1e152118386061a905c1cb0a8947fe1c6846aa3ef18548e3c33f236d47160e58548a35718948cbc5b90d451e163c291938f2a11128c1c0cd015d45f60e887d287e715cc1f95069a0d213dc8a35177863a0d5a8bad18b0f9945ce30492b08dab009c36a516f8cc647fa3e8c65f0fa120661c38818903719748e3480f8cba46aa3cbc4cd0f2d20269439210900f19a48b745518aa24712400c65d23251ffe32f91828faf188c3eb47f98cce45ca3fbc5af24151fd633591748fdf13348bb47e98cd24ad23f3c66724291f7e33191968fbb1334947421980760862236c65f08d91f5632e917c8f97169c8fb47c181a6093227ec4cd09f90ab633182ac89bf132c26f44f9899a13e20bdc02902f505f6014817c82f300a40bc432d80560cb2194c02b06510c9e0158326865700ac1954087804e021a044c0270111020e0138082810b009c042408b804e022a073c03101cd03a601880e881cb00c40724097805e025a04dc02f013502660178098813f00bc04f409d805e02720c6c0330319063e019818e831700cc0c541938066064a197c02b065d06460198190869b00d41a6434f806a0d3a1a5c03506951a3e32f868e89f7133427d47bd901e1f02368c81b0da11e4640d87ca83b71f7c0ed47698fbe1da2388c7df0e211b8e3ef86e28eeb1f7c3c847738fbe1dd23b3c7f90ecd1c3e3fc870e8ddb1fe437647618ff21dca39dc7610e751c8e3b087228eff1ef43bf47d38fd248f23e1c7e90fcd1eee40087fe8e6f200439b47b590021f0a3aac7550f691db63aa876c8f6f1d543ea47a18eaa1e823c9c7550f251de63aa87788d9f1eec36747b18f761f4a397c7bb0e5d1c4e3dd87128e131eec38440179012005a3b2c8090f611cc640487648deb202437a46b7900e1ada38cc8070f6d1c2e403870a8bc31fdc2f047178fea1782368c7ef0bc1158e3ee856284ab1cc412a41db8e2e076a367c71903b5015636880548d931b3c02a46bb8d92015200bc6bb002d1e9640e880f0f4a11ca929c65f24a50aa633182a88563198c15842ab8cc60aaa157c663055d19ce32e86728cf7197433d46798cba19e28c4c65d23111a4e32f869288e71984239446b8cc211aa238c66108e1138626584e089c7132c27144e58996139203cc03700f11ca601b8728a42f00f490b52718b7649c292cc66524b106ee26981baa3c700f48f152238b5a488a1f3c03d07cd473e0e691ce834700ec0d14357807a0d5a1adc03d06b50d5601e835486a700f41a94359807a0d62353c6670d4d1a9633386a48d53199c35446a38cce1a8a355c6670d5545ae333916a88f719a423d44798cd211e2160c66b058111fe334847e88ef19a423b447d8cd211f28fcc66923f11a0e332868282db13640b6432389ae0c8a056c037015902c601b80b08a27135428940eb807203aa057c037015d02a601b80a8815700dc05544ed89a613b2278c4d309e1))) (q (q (ReplayFast.packedGroup 6 0x37241878de4a94f0c2c1868dc4a94b01dc914549d807200ec9dc4d45816e351294dc5bf1b212efe28b8c5e9777134c26a8bbb177e146c5de4e21a93a38841b38e3a9b3b367494d8db0a947032403780a8a94302f40348082a93f134c26c93aea7c3134c26a8cbb27c232b2901d203178d36760d981ad1b3952761b7836b1c31526e05e80c51a49526603780aca8fb0ddca3e54978fa61d3c157549580ba0a7aa49c2051a955246030829e996b16fc6ea4ca989a613546548cb50a4a32caa01c58328051e66073879908a5523e05a86c0820304040ab53ad89a613649d64e3f9bda18cc71f548da37a1ccaa45c0ed01cd522601a80311ab9521e7298e450c6637c2a42c4d309b2520e0e38182a903134c26a92fb241638b2a3fc7b10d9151f626a84d706ad51ee02a876d065d4f3e40e919b05554dbe6f7830f1bb5390630484dd04c138b66cd8df1061e377a6b2ce2d1c8211046b24eef80e248a26a7c6110d0d26de0858024930f16e4253916a916f168c30c91f28c830a7c318936f01cd1176018845d1d81142636684528a0f15942b6822c88bb00d40198efd1dba117428285070a1226dc45b86510c82194a45bcd4d1a9e00cc76e80351dfa117428489b70a0a261c45b8f0904f60664215816109e122de0198edd04e63b9c22e827d1dde46e445b498780663b741398ee71a9a353c01a8efd08ba14244db850523be51ec7848987085e4f3aa3dc0331dba35346a780351dfa117428489b704f610b42fd49b7806a3bf40198edd08ba1414789861504e6477c77389b71da911760198edd00720a0413d82731dce00cc76e80351dfa1174307861523be3b54a3d8f13136f26dc21a8f08a8f70704a3d445d806a3bf48bb8ee700663b746a7832100c20ddc1bc845d1e1205844c3cf131de23b542788986a8f70de42a349b78c2a183c4c384371de1261e31984dd130d1da63b4879c916f00cc76e80351dfa14140d08f130c6626dc17188b682c305840bf4b118c0e1814588541789e6071c8db50418c02505a74bce97208207bc84654798c7e19142fd547781964c02a3ac039006e054a403c1110846201aa39c39308f5201e08881e50581108e2fc842283cb15f40f181e5100d51c620e8472a8df0bac8b5546da8161feaa35c1c5030d51a637186f8a8cf11cc3618823244519ee94784810cf5519698b868a8faf13343eb44758bf211d423482c0a8c747ac23854618f861ae2a2fd327243a1ae2a2ec67325fe18d2a2dd4430b8151667e28ff906063f62984c5a5099a146c98454578f22202a23fc8130f861702211c47f073e108a955c621255551564068674a8a718a49b154518a4a18d2a27c25f09c1513619284dea6c719ac9b151a78c2a469aa0cc58f052a05dca0c544b8a2e168435c54498c6a4c1c27c5447a3e6156c15454458c6e510e3dd87e4a88308f40fb52a7852a4a9a35cc5890d7150fe2ae82a70fe150f68fd871a8e2f1f4c38b543ba71247caa1cc49b265150de14a82510fe21ff431b5435892e1a8aa19c1c7030d50c61be8340a85f168c17093b6a85b0b840ea93b2a85714cc32b54298692488c2478821284f1e1c1ed5425a5320c42a11c23d062150860ea82a8a83f145411985c2a83b14548fb54038b461864292940323e53eae2078faaa81f503c41047bd8f7a1f8a9d2d3a5103d506e292941989c2505431b54178a4a137aa0ac7bd0ff94c869908802a82745fc8f947ed8e461fb2a08c599077e0f148db80d50a7e14f4031540f8f86170aa06c5ed0cad502e8bf868aa813181c1668674a80f48643455405821a2eaaa01d2190b814dfe17b80eaa3bb0d5c1a991dd26fd1906327864104e614323bcc7790dcd50062db8228878f15149a5854a87830f1c2b583c08e0b03143828408a7ff096c0f182be8e131c243b553fd89ee06329fdc70102ad4fe60048084a7ef1de438a46f18ef21bc21fcc31b064d0fce1f983f88e5f16cc35542438d921cbc12153f5864e1db436d53f38c5a0bdc35353f1a15e0f647715163a1d20c2c8865069a0d2458a9f7c0e50026062a9f6c7e7048d4fae12581c9039619629f4d10d061243a29f3c425020e11e29f2c5bb05f21aa29f1c5650ae60f0a8cbc62d232d4f0623393c0a7c3145c65a53dfa142424417e907ea7bb1d5c18953db86ca1b2a9ecc06104954f5e2c2860705a619d29e2c62f0b6e0684286428b87720ef42bf4283851617bc14144318882039a215c42b086217ea7fbc44310913fd67fb8ffb278a3fe41b38ff4a74f03249d353c59fee4f147fd53d58b6a18bc2864ff588663fd29e9c5050a894f4613a826d0bf54f3e13d85faa7930f8c1a94ff786c63fdc1b48ff5279245da3dcc6e30f714f261ae836d1ff20d8c7fb83691fea0c7401e837120024f3c1ae83631fee0da49e453cf881e104c1a085371f214f361f08352a787019c9e153cba4ee1b7a9e4d3131fe94f1e033809aa72b4e5437053c381324f0c36f53c5896e400a37bc0df01fa039c37686f6a78749dc04253c180d2020c9dfc0fd0d8a1b4a9dec06f019202aa346d17f237a1a329ddc7590eae466c8bf868ca77317dc2f58288a76f198c9da87d30e9e208434653b58baa17749d9d1f32763467415453af8386060a9d6c1c503014eae314828497072e0c1638a9ca7530b441628ab0a74f01bc04853a58f7618da9d1c6d10ff5) (ReplayFast.packedGroup 6 0x56be214806106fa56b60bf84ecab57041415e55a9a346569e2ba916aa88742241808fc6a32316240fd41bb837613b48c884f28847510c31a41e583ca108c16055a5893a029c0a7442989e6505c0bf411384ae4dcc08984291012066c012526f8b7a49baad1c1df05da0b02986d2ab083a122c986881cab431ae4acfd1fb0fc15676292858325221c7c3e1904103f60ea42e5559b839a0de42a55599a5221f0c27081ed0b85565e0d0862f278a0a1428a828f0c6d507e2db8229283e1432acac23b281d564e292952ca42f0564094416d83ba066c0b643e7a78a45b41bc921707ce11f2ac8c4992b1d54b62d3952cab1f56344db847b073e00920cfc19f02d95636214839d08ed562e2fa857eab13055426051cd882e4732ac3c5830a4a4a443e19041074e1702ac2d40f0c320c24ac1c5252b034e9445b54978cc6525aa07c5a30b0622dc292940ea91b0b140bb9421291a4a9aabdc2c50b0655ec3a49420aaff0b4411b81d1257555f635886250d4955ee0bb81d528811e062db93c5034214543c055659016156cab25579a2da4f14abbc37906a5491611d9244a35b16bc11d91ad24bd50f611c81d1287a07eaa22d4450b8555d69c488b6aae70b5c0e88239234a4aec3918816a62f4c5c8f95359a8121e8c9ac542184a20b2ca1054cb899a532aa08c60d282149ce2fc9272a31b197c8c6476986d21da293fc0f524fd1d860608760a9930d7ca6454af835a52ba984c623261150663049418864300f419048198b0e2062ab3c2c52acd54fe1b8953eaa631614a98552d8b0a54b21f7c2c707dd53c606f94f0832306b40c847b980da1ee28a2c6192289535605e94d4a97301b4a5c543f81da055aa14c5ad2851157e2af943ea76b155c9da550186e25402932c03924c9540e05d9502a97702eca5d54bf817652fa980c36b260153161b994c4886303c421840878176021a9e1c0b527854ff60d693fc88bf189c22f52f98c364be294ac6b12529556e069955aa59f0f94967421f8732087a820c58320810fb609e83ec8faf16ac3eb53c7816a4f1a9cdc0bb27354e5e0639396a68f16149a351c78c1a471a9aac58526a91fbe30f87ee8fbb187c3ee4219837a0862ab8c1c90f8102a606480a8aadf1acc97e445d805e1172a4cc0c92931261e17b89868e5f18ac397556d8b3645ea989c3732625478e1b991e2aad716f40538230a31b13348c6922caad30b1411d9566a5530b4c11d92a927ad4a9e30192a6aacf0b7ca1294b2aacb46f41545563841e1a4aab0c54d0aaa4ecaaafc1c900c555762db850eaab7070c1265559838605faaabc3812aab072c2a555538c2a13c2aa8c59b0d0d54e61629538aa9f10bc21b85fa815301bc9de85bd01514b3e0a192ceaa9b00c407886caaa9718342765549819e0f94aa3c13d25c955162b583f6aa8716f41fa554187aa1022a9fc1b92a7b03dc365550181ee5402005c02b0ece1b2c0058326aa7715d42be83faa39314e42a0407d8396472203dc07d00f615faa60d4c1012154e612894b3291a098a1d9c591071212041d9553786ce0e9c3b4c769064d54d61698295255e4bfc97c5533821248a2a98c23d264e54be90e85c6aa5b08ec2e1552b8bce17b432a552986ea0d52a93ca471472122452953958cce16ec35185eb0afd08be9cc80df2729089e1178575044d54962d38210aa4713342d091fa8a6714cc9e25521965a45b4612551f893e126c5154d4f8b2e353aa8ec56d0d0d546e412925e8573095c15c51538b0a50228a2c5ff28c93c1e783915307a64512a8cc1772051545e1a485190f2d1d86a6783d10ec1545693b94d2a8ff51fc298551386a6530c1ab5511875a5436033950caa1f15048d3c599234d06461048190aa1b02d4042550b82ba062aa84c02b06ce1b02a83c101010954161bb8062aa0701b4a5d55018c66115a9e4c375279153fe36094fd8e06055a0c8c4f7032153ee3709398a7eb0ea49fa94f4a9f31bfc0ab47698ed2114a3b8c77106554f361ba93cca9ef0de41ab47b981760f5423380990f72124aa7ac0c107520212a79c3ad0109534e03480848ec31e3c3c6876124ee534c1b0834aa9e303b493e80e6a9df073403154ed884a11f2a75c56b07f553a605a83a907aa4f0aa73c06729cb02d404c54e3860a41baa70c27904fe17eaa6fc37706a509c60a080ea84d309c413485faa3af071c8eb54d5a4ee1cc4a6a54dd86ce420aa6dc42508f1219e4338062a9b3073414f54d7885a10d49e854d5875e0c9ca69c01101094f6e01a93daa9a3006403154cf86c20f4420454cd875e0212a65c7f10f9a13faa64c03506364c2aa63c1cd0a8d531618e917706a6530e2da850ca98301cc03a857ea97f0f5404c54bd8412025aa5dc3d3013152e61028096a6030c6c27b834c827704ec980408780ce0ea404354b781b609323b8c7310ee152d62dc86aaa9670b1416f87dea96317fc33a43ef85c20754346421f894611da10bc3e907de15fa0ffc217043e15fa09cc13901d507d60fa855503fd49fe0ab927f08a513a627491de82f3057401986bb0d921c1c3898179046e062aa57c03306ca13dc36494ad8e26063a1f5c0ed01be49f4072407987d601e21f6c3ed25c952ae067837f07c602b49e28358a9530dcc1f69312a393036c8e454a780da025a74ad4a706160c1474a54a79d120c047454de5a94e)) (q (ReplayFast.packedGroup 6 0x4d769ae8472ac771644b1d56fb88720c9427252f1a5e24caab7cc57307895bde33185af03b21f4ab7ac66303aa16243e956f3a0825144192844d087151463009450ade31eec9da55998c025662b77c0f902950e6e9d395e107360fdab70c1072dc11636300858d09c15b8e2de96e2addb47cc91685ad19215bae35e88250ea21b0c20e848b0d265ba62ac8472adcf15f411556e58a361f5ab71c0a704555b8624c94daadbf4b545de52e38b5a2e7223cc47908f6179c97156dd8b5a123c34956db8b4616b451956d981f25692b6bc103014a053ab6ac08d020604a2b69c6350b821134b2a56d1811a0e541e1457b8af608b2b67d561262d07e60e8823903f15b2eb658680ab331494acc46738b0a19cab66c3bf070256c29bdd37b10215ae6b5c88b6ad97179c23b531d870e170498e83daa83f0774a0f55ab85b256aab64c51b09f15b1e30c924a841f083c95556c58b464aaab61d19d116d5b0626a85411ca54a8695092baad7f094413256bd890e053a9d9c2e50b5e07649d9425d89c2097431b56bba37a1efab5cc81d23365082b1bc38d2c6d464e8c9881ead6f16bca0956b58b5e4512a23d17f237a511ab59c57d0ae6066c3945609899a582227fc5a909fd4d0e1289343281156d62c187d2ab5f05fcad795b4ad6305942fd56af84b200928ccc2e123314036186900cad5b0fbc38d56ab852a1864b4456a383aa5a8ab54c5952d45433e7e390cead4f466cb2b918aad4b45fc38d56a38b5a0e1c9db56a18b4e575ab4fc29526895a768de9420ad370b8cb4756998b524632b4bc2c10bde1aaab4ac81525b15a4e05382268bc3197c2f0569185b249a28f7c58923dd4cbe245932f08d95a3e2d791f2ab2f0bccacb568da2fe22dab45c5a30b0a4c5ab44c2d10ffd1d763ae8310a76b1d349da45e18aba17843f986bd276b207ca23455d8aba4ed2b43c0a500fd5a1614787fead0705440a6807701595a062c982d5262d59fe266838d2c114f6602f93d8acfb0a549544469821a11a2b3dc2f722d559e60a4869d029559de4e88987159559d6577851915ed59ce11b9566ace30b6415c5071852a41c2b37c5b30a1559b611d95cc8847168428d861b084559ae308859709e5599e11d9666acd30a54ab456678b4e171a838c2d120e10be62dd82f90d55585624c84790bda17e417994752c2a0a12afdc593264e08dc0e895fb1025599626685ab071a1f4ab31c2f32801598639d881683d717ac12b82e903d6043c9439228acbf06dca7f565d8f465082b2dd1bd2cad59661798780aba71274ae943e7aaf20f9cac656578aba177415446d985361b64042565587fa1302a0fc19d283d594e398878ca0f3584c83c565186de53fab27d279010950362f3940cac9b0dbc365564b8b7a0fdab24c1d12881591e28a8325236d59161b784088db31d1436c55d3881e574a15ec2ed0579590e57a851715f9590617695a4ac7f03cca7f563d806600bc109563b870e1f4ab1cc70f031d58de2d887d28e871d0c14d5341a73203cc9a056358a2a4f12b19c03b007a144a388c18b0e221bbaaedc5a12bb558c637a80faac5f274411b89e8ac5b2c4c11b8a98ac572b9411b8b52ac5357a458a5613ac26426ab13c0f908e149e693c840889f7168428d861b09f5508e993924f2845589603480bd2a0d3ff6181830f1ff9588e28d861b0c6d56261fe9588a8df095c175936528dd508e16a9422ab530bacad4562185ba1cba9a0c36f2681587e2d285c2ac3b03cc1b78704abe71334af9416d84b205b2b0dc399092a11eab0cc39924dd585e9e28cfeac2b066cac85613860a3f22b08c2df03b20ab2b07c32501020f02b06c5d90c6d582e083849908f158262d591fa866b008c19a8428a54f075416281f7255a4a9a211c4230d7153165e586bf0c5e531428850eb8b7a0e6424a958f03ba43aab03c62f0a2158162388561055957e62d295f8ac0716f41cc857eac030b1495355ff83420a12acdd3c52b3645b27f8c309061e3fc2afec0c507d557ee38f81faa0e316240bb852520e213842ec87c4abf30ffc2e055f785e65692afac499284b041ca395345858e5094a1047cb8b4e479c3e187cb268a1ae2af9c6230fe557c68f387c3041a170c9a2c18926891b1e08386c6abdf076411d9425055157b62d9862b0a19506e2dc941aabd7126ca5a46c7892e1b1aa0dc38f283557a62dd82f522d5579e1d285c6abcb103c1c783c2abc7285c16389d4abc3034c04855df94d208ec4f655dd871a11ca6ecc5a51bb1576e28d85c2abb33e2483d846720f1506e20783f6a6e30bbc9b850c38f86171a838c58328353f4e8619071061a3f4aaebc5830a4a41043de85c2abab1b443df55d3871e49baae8c5650ae60efaae7c59b1f555476a8e82beab9b169c2e155cb8c4e143215cc2e70571572602a8793081156ee537829514094dae9b595bb160551fe1b7947eaa330b44a8c55c7837e068aad3c105093e569c0f555c58a2e3402ae1c5830a2e512c3de935ea8030684a00558b847a56ea9b5c23d046e2db283bc62f26d53f1e83b8303060a3f1a875d58b08ed43768758f5108864372ae0c51b19d141de83b83071fb556fe01c803702a1444e889857d08f556f666f8c9d0912330aaddc23b151156e664c8cdb2b6f122465f472984521ca411855b58a9213b2ad9c19b044d56c6a0b8549236d) (q (ReplayFast.packedGroup 6 0x188c124567fa842596e8ce9618ab6b132cada55a18b125682906c41d0cc657cc153967e9037198c33a88131016596cbaf47ab8996162c3d592ae8bbb483415745db8bb6173c2ea85dd1035151e26a84d30a8d5e4e948935ea763075416782e11c9f393cbc985d327615e4e8f985cd1c9d5e462c28674af1f1b0c41187ad0d7a5da2bc6c5130a1a0c7cabb41e384b6078c16054138ada45ea8c7c5af231e493c3ab85cd28255ba68bf9261083a122cb7492aa849316ac124533b8cfe4cec2e1578b8c425192bc4c5af05c61a4abc3c2c705515b3e2ef85d70ba20b24ab2c2e12ac25b3cab28674ae9b477c289974d0a195e1611e89beaa2f16aca8b5783893e0be2bc0c5df08e5512630e83490b565122927d327249e463abb8c4cb2ee15dfe2be83beaefb42a426e9032aaeb1864aba577b85920b8498b5575aaea5142a24c51928912cee5a2848f16755de62d186191026204440587c30f7645fc2e18637060622daba3c7c32e8d5dde06380c103f55dd6bba84b70972408abbad15d09764062991d26126455dceac3930caee3163c8be576f8b5a16bc58e576d8c325b1c9c49450aed71864170868eaed30b849cf57678b5e0b8c92f474b8e96497abb2c1d123155d8e91684eaaec31884b4d539fa4be1a3c2ad939e87d315f41f48230aebf0764b1b575d818a53fabadc48d24a54d6e32f85ad070e1f4c3a7882126b60aa2530c51714c15d662d1925eaeaf08e4a9257558a2e1f5aba9c0db08315c3e28b970eae97566cba5575185924622ba7c2c92c221e8ca58574d86f2071c2a5574b8bd2178caff5749806a00cc27f57478612170aa2ec61b0b0a146ca2e55638b5a1234345446d8916558c236572d871a5cb2b9bc2f1093e1a9a9d2c619274a5b1ab95c8130f8654b2678c51b0a2e33c2b81c45b28b7183c32a51ad8b720fc2612c37706ad308611d8dd889430e642508476983f536c8fc811f2e0530562cd956d024e0f12605c32508712ffe03d811497e301dc08a4be18c0a4c9a592c615067e0f04a0b91cc94230e04a7744eb89d62842555d2192c4d13ae275849f093a3094b958bf089d713ac60f8bff164a2fc410f8c0b2e8e30942d192ab10421c7c3e191ad17c2161c1c4930d1556516c3598c21047a1ae4ac385c70a2a30541d68d4f1bba0b0cb90545b89d62c945f8821f1816307cba38c250b462ffc31092ab10421f0c8d68be102b2161ca2d973709855d1e27586af27e52c962758c1f17fe5cac61294350d5e4f946058b2509122aac1238239217d5cae5ff8c1f0b4a488c41087c3235a2f84b138aaaa35b307cb9591acae8b0a543018636ae5713acab78c212e56307aba1c6b325a95cb62d6930cade7168c98648e591ca45e2b13c23d1bb149b6310924aa35b1ae45554c2385c646b25bec6290cad087e212821e89d7308c0ac8b7d184a127c5ff97430d62307c610861d0bfe0bdc2758b250b761aac2f185ed24da2f84ba2881310224a443dd96f2a4db2df4612974305ee127c2758b250b761aac2f6972d2e8613ac5928b7d184a1ac461082f70bfe2ffc20e838909025cfc96c8bf110165694930962689d72df461286b1184217fc24f8bff130e59ec5f8857309d62f84b9f91f9181513ae5be8c25093e307c3588c212cf615cc27585ff24da1f8c4069745a64e2aaa936c5852cce564c1fe926d18295d0e5be8c252e83127c9f9573f89124b42b9cc6290ca92df6b9c8be116fa57d4605573d88b6131a5becb7d2e7a2fc2b9bc45b18412df65ff86212e6e3054302848b0b1616b4a328aab05ae2df2b9ecbff0c425cdc60a860509165ce45f0858b2ba62c9455585af05aa5192b9cd7392e6e30543028bff2e77122c968573797fe1884b9b8bf12382302c24592eb17c20ad49258c1eae735b84605573797fe16b424786210d1620744068b7d234a2aaab9ac6190d1513b630a84ecae6708ec18a573185865cbe133816f1bb9516e96a84c3098a305422683fd28a21494a2d572dac16302ab79d6f326363052b95c5150a4a47dc60a53ef8dda1c3c9f7572980ce025ab93c60b0d015c960ae94aeae4702dca1f9283294d4c8697c85192641435618390d4ad0f077cb4347f5837a08c2234c4690fe90af60ef810505795c860b781f4ad2b1b0cb4a51ff883a12248ff571f8f32000c284571d891219eab88c3890fa55b766ee86bf0a195b0626996c0acff1984b3f55a785d2569a19ac5990669580e3349602ab2b0b8caca54b9817252e2978c61525e1586631096dc89ff187c27f41eb8af207aa251c4a32c31067e12c819ea6bf163c9af52958c1e4a52a1ac6af28691fd616c810d057e17a4b8887f48c8303c43204179805205e22c6c5190b1a4be23e2c58f26be05dc3e254158b1e14649af941525f15b2eb4180cd02a150d624b971d0d025b2c2f1857328695c7624b85650ad650d42f68476ae3715cc23b4479820e126423c566f8c5659bab8cc3fd0785153e2a79408ae2f146c28c8bbcae2b1abc96a57138e920aa2b88c56b0d0d5c3e2d085c0ae1b01b437b570b94c6146c53453a389964e8ca28533f82ee4cfab84c10702955c1e0ec82a89bb3161c6ec5705a3f25c0e2b5917a8b1b50542c65701858a0982b7fc31d06814d768cd872d26b95bf62d185c0a89b1454a26531b8c2a47dc19f8515263610e23ccc0f10f31591e2e096470769) (ReplayFast.packedGroup 6 0x33ccae08def052a2f0abd8d7c92df615bc2bb84d3089a12ec25b84ad2f965ec41fb97cd2b82323471d8e4d07aa352abe6c56f0aee0fdc26a97c11c7639346a583d519262b4464e860108455f2e26a929b2f965f049b757cbab824dba91dc9b72475590e26984d52c855f26b7d86b32f555ec6bd88246af8f047c09392c6af8b0b6427557abaf5617ac26a85e50ca6394cbe1d5c12f83149428b8cfeab83134c26a95c119e55efe2df8ddeaf7b134c26c8184af575eac35a57b9819a5ede12597b18bd617dc10e821b05095ebe6f28d891b0a0c246c1529b9b324a6c6c157ab8bd61794bdb422d84fa08b2b7dcbd12f564eb4b7d84d319de2c0c0bb8db2adf75eac14797af0c9a5beabd7c4d319de135467d8a67282a2c0ab7dd7ab275a134c67786092f5e30ac2fa85e51606163c16881771b4a0b64683867510264a44b7d57ab89a633bc30497af185617ac2f297ab2f62341c35a97b90b160b4c33a865710261454948935f16055ec62698cef09b22c0c0c282d102ee0b646d257abaf5e30ac2698cef0bd617dcbd585152f4a0a141738b6d25462c0abd7cbd12f5e5ec2bddd2912f6b302c26f57b1af62134c67784d9160606140bb8da11b4a5ed4b89c1d504a20c3c182971325755ee622d86b4af6f116c32b57ab89a633bc26a8cfb0bd61794bd557afaf5e08cc14797b109a633bc5e88b03255b094430481d502ee4aec95682609b5f36bc26e8e1caf5f5ebc14797b109a633bc9d68bd10c12094458181771b3e098439991bd28420c1cbdac1251af95ece0bb8b02af630b1c58157af89a633bc9d68bd1058a4a7458157ab8ca6299cbd4c5191ca55e962f584d309aa17942a081c10caa0e0c2a254938ade15e40ca822a9b83524c6e05779a6be33ca913c37f244d55162c994b0aa2f08ec85054eb8aca5512a2ec23d1f91459e17192a89a070b2433c49018d6645e2472c9012a2e015c01e803700b6340cab786b311f2459c47288f6a2cf1acc30591669a072404a8b803d006e184c68188f707e612dc8b3c6810aca53aa681c90100b623e4a8b8057007a00dc1e48d0325ae2396472841911fa1224bd64d03920223e44859779089a1abc4899223103e1eec8c288c49203240401b803d2a2e340c8ae88f71222113447c916711fa122422d890b2f4a45568aa8f0b07a645228b3d5172656340a480c037007a545c681915d11ee240441f88f9091257d447e4901896e00dc01e95171a06457447b9167107e57d448088fca2bb103c1f94d039222545c01e803711e2340c489915d11ee0fcc25b945d22ce120441f821f11f9517647b91c111fa122c47c515d920a23c4a8b805700b60f241ff84192f5251748ae57a9a37623f4a8b8037007212ecbd54d0392222414478805700b61134bd384eb2f52340c47b841907fe5174358890b0bfe4c2447c545d807a00dc8d5cf0507b2450a681d7a709d624144789517007a00dc22683f31a0612dc47e91ab0902242c2ff945caf535e9c275890511e2545c02b803d007600dc02c805b2f5223dc1f98d03096e23f42409166af530f241ff8419227e41948ae84f70d625ea2bd6d15d229e0f4c78857abae1220fabd4c54922b5340e1cc8d02af470e1ca1457798c32186c48997a709d55cd62d69734aa2f545c47e8499107d545ebbc88f72f4612b4243890188b6242c01e803b00b2016c22688f9083a5e9448892d522f224042a585652a2e143c27557a5883a120447897a512265e9c27583490b56545c3cb941d12015e9e2d9862b2c655e962ff861d0b5a4aac40f87bb0c6a14548fb89052eda2402bd1d7a32ef223dabd1c83f093e126448988f92e5a23f2bbcc49d107d5d1e2ff85850b461864bbc974705fa0bfca225747aef217fc2c285a30c3222dcac0974710415de62c285ff2ef252c2bd0d66104c95d962c99764add707442c982e30b5e197c24083890faa204c40587d322fe1754b47456983a215a2b66c93d004946ce8d996cd2dd60434535961b2f3f29042478a32a3675bac24391b305d25baa977d2ef01315baeb668c2b2dd65e765f9848f18015baeb0d810714255b36b6682f72dd6284abcdc10d2c355bae17596ccaa0b541435156cdad9a121c8d956cd8d8e284aa82c57323f14d7631487e89a0b0f549e14cf7861a0c1c87c4ceb807a541223dc39908f5318e40e919b15ff0b84a104749a2da483cabc4213a9661d24abf420b8426156c1054a6794ce2bfc68282f718c5335e07c82f3029d32ee16781d505ca309e2d78e4e96d31884b754aff96d2309c1708cbb103a466c57f4bcd8b5207542ca918c95ff2da46138aff28422f3265dd35d19ae33ac2458cba96d30ba4631909f16d234141748cf72d22091c35a8aff2c7708dc85052d989024b629aed6e114cd318e344862d18c5340e2dc83fa99ef33dc1718b6899ef427c5334ceb8d1e188465d42b189161074b75935d0562207464ac55b0d25318e682979d184e5e6c3318d052bd63254353872f0d561abc67b85650ae6167c2dd8d03099a2da416481d905be5e7c409880b2c7646f4631970726565b342e98cd719d6162c40d579f83b233dc2668663255e33acb668c630b2258ec33a874f0ba65c1ab66c615067e5b348fb579d9a0a5e740828a66af3b51bcbcdc49f14cd577620e95dcac970e3cb2557998e6e4ed2bcbc5150fad5e562e986748493))))) (q (q (q (ReplayFast.packedGroup 6 0x362c6058d7f040a482c6c14d8b9b3206442198d9283230d94387802f2a7e36149d68d7d036655346a8826f04e6362c0c88d7e8dcf1b9c6ca82a301260ff463d478b959e0b3455146e781260ff41b082a30dce1e2c63dc12318f535c65ba8ba1059e2a3a63dc57709a6159c26b83c30682016c3cf478b9ace047405d8d1100ce0eb4b2746e78bea15dc07c847d00da0d0c2b7809307fa0fd41b080bb09a6135c3c583a10682016c1be94bb0dce1e4c2058c7b0902134c2b384d50bca5f1c343879f191635c46484c7b89a613545168c7b18fa05646b8c5171b311e2e1b080bb08121e2c94095029acb13548bb4d639ca65efc71e4d5d9a1a1e646934d5b8b5251921ddc4d309ae0dec1dd4d419c8e38a42218d629a430b9408443a39aca0e8c21e843f1ab90e8e71384431ac10a8e1518d710746045c6c643a38746387c1518d711ab6350405b811f023a37dc6908da700ce53941d5d3cb01050e8e1518d71023a385a151c73d1c361cf4bed8e1d24b6356c6a08e1f08ce388c2fa857701f211f4036856f0ace135470c83bf07ee52fc1ea87b90dbe28b461a8c7d0b521bd40a7812707560e8c07f82dd1bee0a8c8c64e239c3a34846ad80f92faa35040368e171c3e119ca72946901f9385e6908d5b1a821cf470e84ab28fa3864bd58e1707a64f0a6adc73d1ab6387c70dc4ad1c45356ebf18e191ab60314bf34d5bafca356c70d8037294a35c4a7897e7a4b63632bf2d7e31c3200dc39e8e1d02e248a470f806500de3484bd580c1010a1b6c3c994cf28fa385abf1c73d2fb712dc711525b9c3a15dc2fa85790bee159c0918117024a056423e83c51ae237dc92d82bf2fb65eac5138e23096a387c23382c917b95f862758c0306922fd2befc0372949369e0f981f11b4d086e0de821b240d5f760f78069017e020abedc4bd1c4504ee10e813a9b9b03140ab4da79b4e527c6e64e1b89aa135c21f84431c36309470b57d9822e5f4abebc5770ace0efc9d354e580ce135426b94bf29ca38641e483d92a52385abeacd7101be356cbe9c039258d5f460819228af9f37bc6d8825f1c1d496e2b385e50d0d08b62b78579045a302a69cc0b7018634e2678c35d0ace45e453385f509a6179421c837b1ca65f34678925b1b495f3628c851714cd5f2e01b803b046148762e1921d2f214da611e8dc89b4b383c7038da51b9234746ff83ad03de16fc9b457c3af86363a9c8d39106e20dbc7195391a722390abe4c36506c6390abe1cd7f09ee36626e1ce531b8613dc71857c1875e1b52bddc1c9296d36ce7298e2309ba36cabdac231048d5ece67797b317a148ee2bc85f724755aee9af96bb28415ec61c181cb0a8d5eae69083ad1c315e9614a9566adf7134c26a8540ac8734446c181ef1af954d630d9534abf707040d155c5837a481aac3d385160e0b1c6184dcf9a6634ec1858d3e9b6b36dc1878dcf09ee36d26dbcdb709ee379aa7bc11f26e60b6a1ddc3bb0681524e16a95faa903481c14253218bd617dc2f884d50bca0dd4190523baa660afa3d0c5eb0bee135426c828704324ee23cfc123022e4b1a3a2d5c519e9193e26c84d7247505c60a180ea8213134c26a81710212150497d864f06fa1cf62fa85e5087113f62b385e50d0104260b884fd2df617ac26a85e502121cf432886b30f3e145c5e58d0105a64f5c408873709aa145c5e58609051e1d14133479f8bca17ac084873d0ca21acc2c185f509aa1e845e58d010c121e7a3d0c5a10bca17ac084873d0ca21acc2c185f50f42170c3f287b526422f5c30497b4a6431f943da85f50bca1814bda47a18bca17ac084873d0ca21acc11e8b07153e18242c185f50bca1e7e9eb97bb10251cf632687a11ca5042614785671202134c5e18cf527ae204439b860705a626542bc85f715ea508c16e82632452094460e8109058113f60b896fb09a613f439e8af5047a47c46ed473da9021804b7d85830e7a1ad427e8171051e15dc26a8e4923e2376c11e8afd0b424be49908803064a1f0cac38c150f3d5206b7d84d309aa33cc67f8b052b862f52130c251059a098265accb51c9138b60bb8d9e8f434eb46d984d50a2e2f2c3a2c1772c8505c62f585f702e21e843a297a5050a0a2426a84d709a615042f585e50caa53dca40856f0aee17d471684af026211dc1f895271ca1520626984d50a8217ac2f28655070612e4a404c0b8382481a3a2c1710e8a135426986b30a811e7e630944b15851d160b887a12df6302c26a84d30a8219242fa85e50872134c9aa84d9290613542a086490c621454b7d85eb0bee135c1be83410a8a06940e0828505121d149b5827129251d166e98dc51b3e36d407b815d2f56115c3cf87130e8a062c14d966d243a4f5abd5c4d506da0d8c6e88dcf2b83103c8f14c0b89a6135467a8d01160e570c5eb47a189aa134c0b881cb24161d1e02f824c82e35bec2f585e502e2194c39ed6c109fb1354be14171adf65eac2b384d50bca5f24ae097c102e21a1c9b781251b3105c611996fb2f925ec4ae085f509aa17940b88afd18162c120b8d7c9048e080426a96fb2f7a5ec4ae097c11bde390c07b8db1036205dc0b897cb19fe0a6c2d0944b0e7a1d1c3f2870b0f42484c0c5845706c613f2be5d7bd09aa5becbe495c12f8236c40bb823317965f24b7d85e52f6257042fa8c0b8b42302caeb55c189a6) (ReplayFast.packedGroup 6 0x317c2928c54832317ac2fb80eb04e25b5ca40409b89a6159c26b83412da248a2044c2a309aa0644044809b0d460d7412283730dce06fa1aec037019612ec0928123275a12f40df835d00c209321aed23b09b2135c9c8802500ca0d749c28da486bb159c2f2868709a613543cf835d179e2f2428b8bc086bb0e8c1ae870e8f3f159c2bb83c30bca1a1c7248e0f1c76376c69683ad03e22b02387cb0118520b1494e435d89aa145c275835d15f50e8e2698c1b15e633b41aec2cb26d1091612284bd037d09163cf84d9006e12ec092812309a606142f585e50cae48ec2b3868709ae0d741bd870f2f9e12d4012824500ca0e8c6d293e119524e1428c8cae8f3f12f40df80cb00c25eda387c5eb0bca195c9c884551c8639246f78e0f1c5e38ec6ed8d2d01ee06d401a80c703e20eb436a46ed9aee35e43198d6a88ab13545dd84552f9a14945e246a38112064415184bd18f511f606f879881370a8c04486a3011212f40c840898322026c1518d3309a6135c044837d068200dc2bb856709b211f49a683c288fb135c26980890866364c1be8341074213541dd86e7239e385c68885451b1e36146c186ed034a00d41b180f70f3d022601b8c0b06f6033c23e955f0866364c26a86e708fa086cbe197bd1afa36642f584d30bca361432b8633011233940bb8bc688fb0eec6888d83017e5ef4b218d9909aa1b9c6c78365006a134c26b837b06820e846ca80cf1afa06cc2bb85f508665f7c6c980891ace11f46c280690daa02148ec80f10dae35fcbe18d510e1e05740c68ae30402119c9678d9698173664bde8d7d036600a401b84d51b220dbc2198d931846360c94d8c0b018e312caa68d51245201bcb218af704e6134c2b384d72f860dccb6883409897031c01b878f1b2a103491483ad00de3442611cd91006e136426b8c230182312a611d7bd04360334bef803709b2135c6118c4ba69a3442611cd7f006610cc6c98d991b220dbc6be81b30052308c360879d189654046c24c4b9b3235f46bf8029184605740e4806306e652bc6c74c239afe05742198d931b3203dc6c281c900c60dcc6c797c30672359c03480810aee17d426a8d9508fa0eb462580850252119c8f886b10dae0b0c084870f18ba308c9fe4c0b9b0a36642f585e5089a18cc32b929b14cd1e7e05f86d48113134c26b837b06820e841dd8d111b265f7c6b3806901121b5c3cd95008323026c0c88d9a8ddb134c26c94832c850646151843303211b9e1f191e283230a8c0c88d8d0d470df40df4191854606446a692c3037e0184a4892c3290e299c71e8e530b7e5ee46ef445589aa480c5dd41bf8aee134c2b384d7037d064696182a30322134c2b384d509ae0dec1dd83412bca12cc8f18d4d048a0e8c6378c712f5231d2122c12f01d5064626984d509ae0f248f1819106f60d041228d4d2fbe2eac2f5856f09661a8c0848e311c8a394421e848d02b228ea122c4b9032310cc1e4857709a6159c26b8191037f0d0409183c2832335340ad8159277a02ac032837d25860d74030805b02b613f426984d509b2049491d818329220934a438da519e24e1467e409b8546026c0c882a3012606fc63d422d9c760f4c71741bf85460eec04997d9054610cc26a83c923c60dec04984b3074612f46de879f0076370c4ab419189aa0f248f18d8f07a6364426984d706f60d041d083bb1a22543436b879b0776344405a802706f6134c26c84331b260d8c0c88d510882553407881a508aa060c3188d7d0a8e06cc6cc41918e1e344405a80270126134c26c8185032235f46cc8e17045a360c6bf81af040a542a04dc2a3013606fc6b28d8e837f0a8c26984d7037e0dec1dd8341074209149e18d22848b134c26b837b06821354ae041bf8546024c63d409f99162b241678bee8137024c15186e71b16026c63d8433037e027c26984d706f60d041d0950d0da64a049e3820107760d0c04982450dda045c96380590bd6179414f84bd0ca11bb62b384d51b8a37bcae28db72bca24ec3cf424588665f2404f84d309ae0dec1a083a12a1a1b4c94093c7040249dc36b80b5004e00bc26c824524ca481c0c18d9d0d76369c0778d60848b024c02c879e837f027c26984d706f60d041d0950d0da64a049e382010dae49dc05a8027005e024c26a84d9040a09146e081a3037e06946f78da70866390a122c365036e1aec1dd81172fa60eec21992c7007636fc0788d54813f0eec04f8d17022e02e41dd8d0f181634349cc86e10dda0912605c0932fa51b9638986e4813f0eec696811707760d941bd84d309ae0d042b384d5013e0804ae28d1509ee082468f8c0b026257945184c0b9a1e0d0c60546f788ce110c37b4c0b9a1a037c25984b90746357204fc3bb0126343c036809f0dc21bb412297d31a19026e1be809b016a02e460583bb1c2e345a122c0df0862386204dc09b00ce01b460583bb022e343a04dc24509a6135c1be83410742026c36f9277010a36f46054e198866349a6dec5eb09a613542f284bd0972150497d86549817048c692424589a6135c1be83410402302c6c68dbd040a37440e585770ace0f0c06882449c2f134c26a920a9bef134c26a92fa9b4f0d8ca9e4d8d89a60df42f584d50bca150497d8433097a19526c5c4d309aa135c6c8837b07760d0468883a1004e019c05a80850dae1b4c940809b0402)) (q (ReplayFast.packedGroup 6 0x9c620793a6839b0e0470b41818302039a0e4c31b0695064602480e483071c4407241818dde1dcc1a5413b86ba34e4084c03700de48a2032c2a308660192080c3610d81027e0d284d309b206046ce409b819a04ea045d5150d75022601c922880cb0a8c26984d501360df403283bb0f3a1512032c09b05460df40448e17013e022c6e980f505460df426984d525f60a8c1be84d309ae0d0470b808906ba0e8426c949d004a0194a83408b8112026c151837d011604041be8df68203385c01c85f709a613542a2854103824eac6f282712f8d022e151809b06fa134c26b8341290a159c2bb83c30202027c0448e1706ba0e8c1d084d5021245dc0458183061e37aa0c1c4d5239e3912080c4d309aa06942a2408ba912022c0f78d53030636a2045c1010115027e044809b05460df42b384d309ae0d042bb83c31c2e0d74a4283a309aa349c68b8d1301ea06bc04f8d0d22ee00c4691818386c6027204fc2a306fa385c68b80890072027cbe3830d1a39027e04482a306fa385c68b80cf1f2207341878d188137022415185eb0bee026c1bd83bb013e00e40c881830166030c05e80631a16345c10d81c904e20a120c1c2a301360eec1bd809f0322135c26c8039004a019426983410742022426a8183009e03d422a8d471a4e4eb413986e7010a36b46df938d0dae0574b1c41838136027c0c880390c9e060cbe880ea8307135c151803909a60dec1a083a10776022426a92c7019e1b9c0318183034a134c35191df074653fc01a8d732c4a348a351c5eb0bee0a149d683a30d9a53fa327c03905460eec044815504de193c13892c68c9f5f7c08f8dce83230a8c04d837b09ae136404f8039004a134c1a0808902aa024cbe396d501d5027e04d84d309b2027c0c28089016e1354151917703060424a4483bb074606446968d271a1a348c6898441036614220c8c2a307760e8c04480b709a6135c1bd83410742019ca8686d70da61b2c94082450402025a04fc4d50546026c8bb83bb0112134c26c81912fbe061404f419181120a8c1dd84d522ee060c32784d30322027c95292c68323022405e802709aa0a8c1bd9177291200dc0678063034a0642327cd0b1a4e343469197df088211f4687435d818602f468b4191821253fa0c1d7c91c4e0dc4717410981ea03b46b0409f874652246a58d471a6a342c6988d4306e203d40d980bd013b1104284409b81120a8c9c8879d030604240d1809d0136351c69a870f01ea00a40d994fe813702240aa84c705461e740c18109032215bc2bb84d30ace136426b835d01ea03b45dd8e331b5a358401c80250c9e026cb68837307ea389cbe383d31c0648ec04f86a302ee1e2a1aec09d01120a8c3ce81830212068c9c8835d0f3e36740d981b70076367c3a3809a8f3f0a8c3ce81830f3e00bca7f80888f3f00a41d1811d1ad10276044810903460a8c3ce81832722352c7218db1005e03d401481570dfa1c0494086cb1b3a091401d8201013602741b9822c8d9b00d40198dba821302240c882a3044600dc04d86cd02121ac4a4846cd85461e740c88037013602241118bbb09aa2f1c3668cf90e8e134c26a8ce70f3a060c57d823d1c5a2f22366c089054600dc04d879f178e017c3ce81832722134c26a824d181625ec4be8aed19c608f46ed8dd31b3e374407a8457036603143664c0b854600dc04d879d01120644111815509822f1c26993551776121c2bc85f709aa181419c97df274e04a416182db29ee19d4160880b05ba45fcbac934924bd2f1e04481550982121c0c8822323da20744068bc718160a8c3ce803701362eec327808902aa134c9aa83392fbe4e9c09482c329ee19d43038b1117622a54b758b8c981700dc95782c324764e125e3c08902aa130424382a323da20943af803701360ce4151879d032202241118bbb051e05542bc85f7274e5f7c09482c305b60b049b982dd25920c425ddc6b3053d1e7e0c882a3006e026c318949084470554263419185461e740c1819104451e7603080590135060e26984d90305088e04481a308aa4e4415182231a9634ec69a81b9005253fc387c035005a350c1b9809a844702240d18455272200bc1ae870f044635dc6bc8d69037200a4360879d2a01088e9c8808908aa068c1ae870f044600bc08f811d2f9e0e8c0dc86c10f3a0c2ca808e028e1f00bc6f48ded1bde35ac6d081b3023a00a435d8d1924ee544222ac0f501e637aa111c089034617ac2f2865727220a8c2b7857709a6159c26b835d0446047c08e83c30682016c1b9864f2a660fd4351845504591bb66fd830b1bcd1a8e2b385e50d0e2e1c6b88ba11732120470343a38052009c689435d805e022415184d5037e055c10086fd0e064a049cc83c923c6091436080291b56540c6d44245834a481c6ce4223805e35e46b586ed1ad206e40148742837f4a2ca5341a3818a35120c8c2a3006e026c03085eb0bee135426c81912772068c1118286832302240aa803709ae1364151802500de026c03084d303060ce46b281910286091413e93870bd6179432b936f06ba03141d181bf075a348c6938d191a26345407b80292e4906fe6da81be848b134c2f585e50cae02242fb828504364dbc1ae83a3048a06fcbe68a1e874717ac2f286571c7e32d4533435d9ba20c3c6f44245875a346468f83031a2d06fe26984d518ba) (q (ReplayFast.packedGroup 6 0x31ee7078c7b21620ea48524c7b875e31ea707ce831d020e9c73f4e07965e08dc55b4e03a10e42141e98ede9bf73a640f790428e971d2cbc84df78b1e56626e2c5a71b89040601a81009bdf02f4a1f4deb858e5c4a6f4c65d2ec91eae32e87aa856318841584de78c025122236c62108d93796330975e9b83160c6e04d4587fe35121ddc02f07751bc60ea86f09bbf0b2c95642618c0e09826e9c5732f19043e087968687d316f41f44da98c0236a20e4c35f0391374616a95448f3b0b9c3ce4dcf816a5ca2096c12d28ed37162c4943c82f306bc0bc4dc18b4249126dfc2512e0136f633096369b77180c8384db7820e58526dac589288136c67fe96129b5b1804ac24dab8c3256026d4c6192b05369e01594c89b4b4a2ca5f4d218752002c36b80850012004469044e989d214141904101818a04026d0d5e305920b544e14d9d9fe60c148654d97901a466c12894090aaa0aa26c9c6212ac915e630781eb24920414a2981e3248111d62bc82c083cb043423a81e49b1f5b1c93190409b1b0b646a74d8b8aca15ac1fa4d859cda405c1d490069b07469443b4d7f82fe37726bec0f501e618e26bccf6b07a63dca6bbc03d006e406476783d3202535ce4e789c706922722054c40f25c20fcc05493e29ae3023c0314d23807a0d4c9198d229ad705140754d6981ea055a6b3c44329e1022e013808a837f02dc0df4d6586360d7c1954d61853a4eaa6aec05f00ba15223e7c4f90f9e0f6a6aac0a70b7a0bb49814a3b891e28ea6a9c0bd29a535461b3836f22613536247976c9a8f16943e1878707fe4c726a2c3870b4a0f6a6a1c5892c9134ee165825102ee1824bd047c58c120b2c0ea86f10f8a0c0cb5d4d399a72400c1818fe29a730c3c86a4d3781da03cc7584d358c520a7a073c0f101cd34ce30585150a2e194431384ea8ea31d4435e86c3102e11c42a986789a63077c1144d2b823a048c7c14d279fb23b241e98fd69a470d4ca8983570a060fda690c02b07520d9c9854d1f89360d4a68ec49f0e5d346640986789a2b5cac9eb4d119e2644b4104906c9a1f1894358923c9a1b18b417595ea9a1710742384cf1a84205dc8de917299db424474381f320651c462c7871099c70b0c656c60b0d661a0a654c58305c616bc9229219245931ee1d690a298e309449d94c6f8592309e1728c2698bf2034bc8450981ee1422613c1d9184d312e1678e4e98470b4c98b4c0b89560f025e3c5a30b852eee0ef82e7280125f62d186b89013168c2c294648f430b84a46479f87121204986479d83be095c0d0862f2ad620223c5ce4123291dde2d694648ee70a54a22477189964a120f8c1f1205d1d4e24b95e88e8f161433c473d814e54ecab543ab80ce02d41d5972887330e640314711899647ec38d92ba8e1f4bfc31e46f1a6be0b2c95046e7849a089a366c75328410e6624395e9073200dc01c886705e605640a84399806e00e424383990d460bcc0a881590d4721242478842873300f401d8037090e16f48df83992a7608c417988490916212a327d50d07a649e21bac0cf06e915160e0837927a50dce1b996fe86eb0dd41f184188787009c017948e877702eca8443a3885a10d42fd421b8c5a48f20e6c5250b46162c30c924b104245149d29291289d04ee09d804b0246086c6c880bb0399086e10d97bb0f41086e09d804b0246360c05c81cd821234ca09dc13b017e02d40258065064a15dc2b384d503460e8c25c9321095635446998d831b1e36546cb81cd0436110c1d797c3078a31021d1c0c10096364425d8e3c86bb15dc2b383c483470194192873c827704ec0d18d22854710fc23e41a380ca0c942fa85e528fa10e209dcd0d0096344409d84430882068c695413b80ca0c6c686813b1a4a02ec68597df1a1e037c1518d2b07a20602151c04b1a2201240328d292a6e068e2578d268277012c688808980ca0c942fa85e5097210e2025c04d00ca02f405b813b0096526c68581cd043634b468a82a31a460c6c27b80891a1a5f7c68780df03460d3c378948a83470a8c6918443088234ac2558d26811302f402580b71a1600dca528089009602f409d80b71a16086c68a949b039a34b41518d2309ee019426984d5293e344c26e81a3028229520d1c5eb0ade15e42fb84d309aa347c16084eb14aa050c05286ab1a422d62025c04b0346019419297d68097136409d84d3275e02dc03285eb09aa17940e681091a9634d426e93211a860eec0258d47074600ec10c83c304e6195c69d835d0c6632241a48cac8787351c6a1815509a634c42208a3d1dde05221d1c0b70212012c9908d4300ca04ec0e68d4b09b2134c9d78d3509ba34dc27b97bb06bb351c6a585eb09a613542f286571a7618cc672404b816e04249908d4300ca04ec0e68d4b09b2134c9d78d3509ba02cc26a837f00960e8c69b84f712fe0d72025c37f00ca02dc08493211a860c6c09d81cd1a96136426993af1a6a137402680b30072018c0de8d3709ee012c3b5832a8097057402594ac8777042426c813b09a64ebc05b8d3526420eec01c83c91a8607346a5804d016610441e18d3708ab06f403143c380ca0c6c26e877126010eee1e480b71a86104405b813b039a352c05b80650276012c05983a31a6e4c0427b87770e264e3a1d1c03b06b90606024804d03010d76aaf87a085470f8c26a84d72a51) (ReplayFast.packedGroup 6 0x8f417082c707de1dec9db87e12bcd1ca62db81df05ce06849b9879d0e5201dc118457985d215e242ac369065520ae179857d2466066cab5482984a21dc20eec1a103b9206e17091f3233a4dd240cc1ef29411fbe2c387c32bce1f4a3f5c4cd069220623eac2cd1b2d1b861c485a325565dcc410420b81be03f20c1c23d046e2cc204bc6210c3e025c0c19691196d060e30f8621012e0ba4370818304ae185c2e68ad7264e204c405881723ce45fc3af87d526e62d242d7924f046e497c0aa820b2d791f5608280968dc30b5456b41838c42187c04b82e3213e2d2204bc6210c3e28fa007c1a927de1b8404b800d001e060a3e4c13301d50d4605a928b1b9d07762da939306a2029c179823103c2077401247bd85ca4df2155c5df05551e46313931e8ef707542d1823d2d5a464232ac2df0ca91b7eb1886de8e430e2496c848128c51c76ba786fb8b262b6237ccc0519822d3cb348bac8d9f59f44f8467783b20b242d3823b0b0a57c43a788132e0e19ce2e997908cab0b2440d45d18592584435e8751102e174433b45db862a4a643ef453f8c1205dc6f58ddf1b7e0c1cb4e8732841b176c0ec865d0b0a169c11d86791026202c40b91e70f861f4c8de875f2a4a0834b33966d2c220c5418880bb079e06b49a0420b81260c44105828f03120a240a0828489cb08e4ae644e38cc25c421dbc60712f507e62c481f88007138c39080030f91001624093668007221400280031302162c30284e50f6a20449938888800f16a4955400380062484306833f23ee1664a0b853d105a018c0478b24800b001438d880b27ae001c07d886a800f0b544354005910a00ac0138007000a1ac494a834b25f60df47508895024e42a4091900d220100168bf85a1000a4aac4c887bd113100164b180050a2e2542003d17f0b42000c003929523ee24bc9558918800f1e440018515000a001c1a58d0f0d6214f429f85150056009c1db87d71052245419f92b3011e3a821dbc919004e00ac19f8ea1105635c2002c5a100090d2e307845b0d62062e3128654800f24bc97589630fae2522002c79122fe001c0028047008a187cab192ab2d361fbc3ee834b27ee062a07dc027005208f40fa40038cba16441c483b70ef61c742d095230b220edc3bd917f09021df44098d030faa19cc2e6838924c21744238846b0006121c3bf87eb0d9e1bec4b14003800a000c000969b01f6076c37c46fb8d62343c94a92df0a2a59b42e083ff11411b3e1c484810b220edc3bd92610efa204c33985d108e21f54681877f0fd6001400180010f3e03ec37d86cf2cda145494a88988e3b1c7416a8888904f035420c47c98e42138c43984252c16215441382c305920b4c3e4482788b6183c98c802b00ca00a470d935d049e209c30397a127ad209e12c88d5104e0cdc4db96af073e53b2439c60f110a00ac0328873119e181c43a86b112ee25a430f85a90b0a5deca2988fa90eb233c16986070c1e116c014896927ae204439b8267051e5ce2439c45b110a233c4b482d30c0e00a42d0858527ae204c408880b0f861cdc8bf8267051e5034a9585150d62170c4bb83032459203e16482e123e620748cd880d0cee174c40747c9904e1f64461472385be57ba390c4e3110a223c42c87212dc225ba390c2d50b26009c39089250e46524c70d8675116a261440995d323ee1a4449f979712b51c8e30388e08e43164c24083b70efa204c3ea471d8b22120468c83b689c72214271871d111e299c11e86130e4226d435797150d06261416c88e12f9a1bc448347218e4245ec16182d911c222ac48347218b2e299c3de89848e3b1c74359956f25aa222444088730b4223643df87c722fe1dfc4d388751a1e470444c887d255621e238ecce311ce1654359802700525d0c38e898124b21c843e4872303fa075416c89028e4300ac8ca88dc8e3b009c014823d03ea1c7438d87210f6a1dfc46c89a722fe168449b8d0f1322187c1f7969b11fe59c445448e78d6655bc01380291242338c11e81f525aa1c7448f87b511b1225601380290056411caad8ea089c726c422d89b1110a009c01484e31a1e26ec8e08973112a257c24589ab047a47b4410871f03ea0b4447347bd91b21ef4a2548d98b062362271c943110a138c4af899d0c52386430686510d6226ec4d5922310421df44d391f7125138664c585171355269e013802b13430e1c2c383ff0769138e4a18885005200ac4d589a11316160c4d384e2934322144a1899d0c1a4a4c35889a0934f1efc3c887d712bd267628a8943110a26744d0c9bb12be079e3eb81e724452676358974110b9265eb739542876f009c015838909020eda4bdc029059a5afa46cc0290056145c27148ab83aa0944013802915fe0b843a7874d0e3e1cdc0fe82650b9a5582442c8ab134200ac46c8d4f24b225ec44289970d5e32b44d3899d0b4608f4aeb48d991b222ac4d08e190c0618244ce974312f5386616188ab134200a470c826504a25f1270cc2c31156268401487390e3e0b6444284eb03aa36d44cb48ab9c3222142c98e1d10261c7c013802903fa074445581d509d6387e15c811f26e5387644291a511b1386e2c592af251a139268cc77d1a311396014802b0c0a13920fcc027005207e270cc2d51109385e16982c916e51e1631183490b5612241c6841d0f0a0f6a707c0f10139)))) (q (q (ReplayFast.packedGroup 6 0x421a796cff10616423a747cf4f218a439c86b90391d1e438c01880ed03e60dac0d980bd2f813c6e7a790e721ae40e474790e31f2e00c4076836b036602f41d7808a863f0c7c1a94f1985ea0a0a775c30b21f53b9601484dd06d651ea770c373063a477276fc03500663cca756c033005e3ab2768d03b036643b2767c0f31b993a26185903e9cbb03bc1498e5c8e130ff48058f291e5a3a243844ebb8e0e05f2736c1b103723eca733d49f03865ac40bf4e6380623aea3b6c3fd20163f747338fe11da23ebc7ea83ad0dae13749874055912a0ff405a900b00aa1b2c3b686d71d9e39b47708edf1a42398a736ce6d1a42401a76fcedf1dc339a4a888eca9cbb0ff41e08f291cba3cb478c8f23075a13745c64edf89ba0e9c197445580761152384cf191e363c8c0ae84dd074e05f4384832e9da33f7473395111d913b3e8108ed12a2239c2744cf191e3e097c7904ad7834a3a2456b4ecd848e1f0416d85bb037a077c17782309d8b0ea4a7a8d210dae14a49874ebb805e3aaa72ac0c51ca92bc68058af115ae1aea570c36727e92b5e5708ad69d6703bc6904ea78a5e14a428f8ce4922b00dc48a4ea1816602d401b80629d2f53440484e898076018a742d0b506d6428a741cfcf1cfb4244185907e9cf303047c78069009203048588f4321561bdc8594e599cb2457c1b291429cb30dbc1b091509caf395c05e80c51d01395e73280c11f8902d672c80b5018202ec72b40b59cd602d47664e59817a031405b8e589cef41d418290968d2b1ad434b86950299256e0dc830512b639f273acf39060a3cf21a8c0ed06a1395605b8f049c8b4e6c9cb8ee09c87395475b94f31d75390624f814b26fe053a0adc15b00c5172e1828f888b93172c2a685c89c7f16142ff921c9c6741fc7e78305214138b611e823b14f9389e95786052741388e11e823b1509387611e8e189c3746e435285410aca56c253cc23d047629e270cc23b14ed383e55f83ff159937ae1198dea9bf716dcb194deba58a0c341848fe29b2f43a4187901c9b2703e411e823b150a29dc53e85ff0e4135c605c8ecc9aa71524bd380629a331674a604d0382b203aa40ccfa71d4620648254bf1827a2fc2678c8830a4a145c57c4ced847a220a671c2f9015932ee0188e0e90d308f411d886898973a241d58ee496930c247f44af581be4f023bcc02b261507261e995030ef20722579cfdf1f960c247f74af1806600bc7624aef95de2bc40db81a920b52bc65779053035a41f2577c1ab037206d482b4aeda0ba06a483f4ae1835a06e47db4ad79f7206ac7f04ad583725932564c1271d652aee8b695792626008c214470f8bfe0b4c14a870f2961003e102800e952b3abc1e98f4094ff29fc54a8ea7074e3a82554c6ad0c1604943414a9587520eb489b4a7fa26a3a941d79158939b3b8c1e990ae93775eb41ea83d11df926d61b38d20936333b473c8dfa93574fa485b49a7861a0c3c862487583b221d24cec33709e1264605b8eea930b0c8c012497b859e07542c99795055125de26184bf01b228424b9c1d5189525be18192ba92c70e342d287aa92bf164c65d47b3806e489a3d7c4830f661ebc3b386c5064e004407e416382c605fa2fcc5e90bf210e21fac5770ade0fd24adc95b06d610cc849495b81da00c405e80270d7610cc84d94d52125254606780371421252606d83810831014605e96251aa6014493c493f8cba4d0a49bc251058a181c6c945db85be0b142ed492fa85216fc0f34929a43e0c4c07680f5088d21e626582510cc6188caea8878924b5e4c39c4921a00a0ebc735491fa34215aca764915819a018a481c5a325c523fe01c803b050523ee01d81c100c5239e2d185af150523760b2818488270b2c67844118826104403148d98ad6159401b803d07f507c674b81f103da07cc74241f183e239da3c5c2cb0f1523560f984dd1105230e7c98fa90b7e3eb244cc56d0aca5f2a44ac02b0052009c73a478b84a25aeca1085150e9e1d3432c92910e6e0a3c3c54883912a2aa444182e9139922564e6889515ea22644e68af311060bcc53f889515ea0b249aa8c269107225457a88c315e62354554888315e227340828a9526e60a5453f82e325522bba441c88311aa2aa42bc89cc91ab230c579889515ea236457082e115aa188424588d50d1d23664618af3112a2bd444182c911b2121cac7801f11ba2aec2c88c2714fe4704b7096b323f12376afa89cc91b3225457a82e111862bcc56a91f511ab20743ea8a949187235416c88c291ab45ec2b691a311872aa444a8af51132273244ac89515de236457686b115e2146c46186af15e617fc31695eb15922354b1188030d221f5c56a48d5912a1ac446a8af091b3230c397849f1399235614a8a94919f10742254895912a230e17b89cc912b1f9c53f88950c5a1a942ba87e714fe0b7c4e6924715510ab60ec82e50559226656a96e115c20b8430986210916107457785a32556208440f881d0f861e548cd815911322a5412882a92ac217842b0860315e2116c48086b30aca130c263849d07fa2b24a1485c115da1e4628a8790916b0e2423944a5894a4f9a454c251058a0aa244cc2c5152922561008aef048e545a440c5fb08720c9403247a9a84e1ea243ed18526664dd23e2c2510f8921e628b935e90eb169c8fd4873a18620823cec5a303aa) (ReplayFast.packedGroup 6 0x10cc22d846f08b2555425b900b085a10d403989910736341404d80b500aa405c7358fd91e4a4014077800b875e002a02ace630eda397402a4d0580e61abc672c2db0251338e0618e56805f395c06380bf1cd50026018802f0012390a5a4cea70a3a1b2a56bc02102292b267f490051cd623547d84a6198f63f147328fcb1a0a3b1a50fcfcd1cae3acc7de4991abda09dc8e844f380ca345c6e48ddb11aa367a237c615132210cc23784f2934f0c048374991a34e1854269807308b6199c22682dd0d361a5c25b84590d5e10b421985fb09e615ac7d991f9025203e415b82772bd259ec12c8247022a008403b8d230a2621f63c687b998f635623c6c23d047629cc5408a8514ea186c43e46ab8d56296428d8a548a5b0d846a8451d8a4e14b428e8ce48e1f3b440d881b9209d1c26a5184a729311aae2928a608d2b15b4bbf439b8a8239b47538fe0872f03b40798f4e80e712b408e807280df57a4316870f00dd01ce22d807328de10cca4886af096e536414f81c52aa60164a4a91d92bda18b48f88667089a0e5c21a842d0736023491485fb04d2096435583910aca0efa1cdc2db274e59e468c8e4510a21e321cbc45b00e651bc21994d9053e0714aa9949529224764af6862d23e2199c22682db096e4a6c21a842d04d20534a5a86ab0aca15cc1df8da110a23fa2039c11d00e505a6185907280e701cc357845b0d2a261c03995e929450326af4824680e701cc995808d011e10cc22d844d2cf2032425b84590d5e0e5c093870902d20e6c03181a5134e01d483a478d9b423e741f58f5a8e131f040e581bd048e57b47cf964b06b236844c88a1e872f5dd480b8fd91f0e119c17cc9f9052a293a064d67900e60234219845b089a0ff406484590d5e0e5c0938169011e0e6c03181a505f10e6e02c97a70736354c8fb42f98d121c243c682f906160c3479c478d818a00c4076950929f91c26344870906160c3483947099f363ba487f87b921f90e5e1fe86892ab61f0476681cb037a091c0d295ed1f3e592c1ac832f1a56368417ccac91ebe3d843dc8f1681930ff4b3c8073011a023c1d0843308b61a2473182f906ce11643578ad7019235c45a481270f1a0e5c3848da124ce21a23c6cf291e563c543dc8eaa8e13049c1b3802b072e36849ff802506320c9c985873101de1e347ef95411d91032634483fd05f20d9caad87c11d9a072c0de82470e123e7c6d0839680e74e9c039406f819201bc67193bc9c173e348394d8986be4502695c0ed020200ac0148e89206d2bc678e8f1f06123c823d7cfc90b7e408234ac0c900de4ef405686952f051c3e4c394a2872f3f9c7f68d2b1fde037c23387ae80e7116408e8072865f00c475641698b720fdc1f9839702d2346203ac30b1e6653740798f7306163e3c7994073896e01cc2dc83f707e60e5c68c807502d300f421a842d065d01ce25b807302d21abc22d844d15e21454a6d96790e1e35941ff81271adf3ccc6b790c495e312dc03981691c8a536cb3c86af08b6113421a842d024e2bc46c44dff9f4a16fc7d14d899b123592578c3590e5e2bc48e84d89acde35641ff8a1f1e6635be186907495e32bc41ac4d65938e28b451a89f5047a0a54aec41c984765e120b4d6790d5e12dc039843308b61a2422682f902d21cbc68c8d59024e07226acca251442146c38741698d1210cc25b82f92cf21abc039845b089a1a6c69f8435085a05a428a870f03920fdc1f983971a3201d401e832f804a09648e841c983920ffc1d3945d138d05a634b869b0cce4a6c2fd832f07ee0fcc1cb8075007a544c0b48024865f07246b88f3d065e2144578c2772bd9214637683ff10a10cbe805802b09b613c48db86bf2bda0d64197873115e20a6414981d6865f0cbc6b283a7202134fe35782eb05b51c3e4e28a25144e27cc2c4870e96933dfc7638fc90f723f2a26ecf3321ae137483a41c99f8a2d247ec4073839201ca68cc5b907ee0d5e1f9839706ad01ce3e082472bc206f42dd80730461072621981c8820303140ab87010e061b2c0808d50945f00c476f4a1f9f3a440c7ad8d67221521465128a21143e379c50e46ed946e28c451a89f52a6a28ba1cdc8531092216c4218de710a10be68048ecb200e40143dc8f8483931a5c34d80d3096e556c33387c1048e57841cd81cb037a4d4c17c802100e257b4aa983550d5e3b3468c8d8900ca36843768d6f1ab237fc69f8e0b088607226c4cda11b1139160618e44932303144c84d719ae239127dbc2b72b1e3eda73ace75061e0c1c7e94fb785ee04527d9c6af1f5f0b6c7d4c6670d2e0acc2fd4d71818e35c256bc1a51aa62b5a74fc1cb1aa5002e0058fa91e8905860db81af036a058481e4e9d9d3e16fc74e4f918b7e3a427c6c5bf21b13d1601586cb0dae0ebca66801126153cfe0328e7f1e7e17ec0188f8d0daa047c84188dd03e640b272fce850062002472f8f431e8a3b1479f4e859f223a12740c0f318f63e34015800b26161c0436b80111d9e02147404f8d9cfe022c7c64eb39cca3f0c78e900b1d663f127d4c6d727f13e9e15982da9f0705847c144ddaf5e08f418685fb1106432446e84dd20693e5e46e818509b217ea0b0c1a502c22bba7c8c36706de429a7c7c0c521160e9c00593fa9f0706c40dc90309ee70c2c8414f4186123f9a79ecfbd0b7e3f82799c30b061e)) (q (ReplayFast.packedGroup 6 0x471497b8deb1356356485483a72179256e0048433089a256c4b1d1f11ac61ee24adc95b22c640724adcdeb12c639f43c64851801246e442891c525ee37ac9ef4851889a26148f8829f038a554c428895a930b37ac02a93df12c7556caa9885083db07b46b9495ba21a449417f90b68f5f182c341421d843a460a376cdeb1d05140e512851b144102ae055800927d907063d782468157127c24d845b0956002437692d512b60e0c9b091c90a8201740e0850326260d4c8bc80210ada024405582d90456072463d896292b712bc255800911861bb424f800922f215942198d6301d61ee4093895a8f73199c316802f0d491bb609386ec8f5f4ddc16d46ed8012116c255849f0dda10b421a84332df6199c22687af0f71258e51289f313ba59a450347b9a37229fc6ac46ed88b612ac24d849f095e1bb400487b9292a1f9c05747b98866002422d84ab0936127c25786ed277a230c075895a8f5f1a7c3dc46ed8012230c3c680eb1c8a10cc21a8459024e1a5c06e87af12b647640e295ed09e20fac1ac86ab0dda3afc7b683d31ee9256e48a878d072e256a3d7c78d19d60a7c031839700761eba4adca7f2c4924567438ea90b7e3a923d7caef0f5e28bc08048d5a2b242f42df9168912b5df486046f38de603f243ec23b2a4920660e393148f733e9c2fd47af9b2e42da3c6d1d51f9d1db61c792148e1f03bc007407180e202421cac39500fd1c06989833f0a710efe2b38577077d0e461818fbe85670e4492182b2848b040412294fe8d3716ec34d85b92d051a5e01580270e1d18f6ac68ad68c7741e46d8830721a11516183830f1d1514b60798da68a3b072c48a4169a8fa0fd202ac05502d113ce1d490fc89cf59ec07544dd8a4a146c62a435986ee0d6218fc6672bda59bc18f91e089430e9c6d3446f8c76173431e446388c60c0c1878ffe88c742741828fca880b0754a4b4009897600221f6c1d5059e258a08ad4d102290e6e1759378864708f411d8a72864310b44c842b3804a4904191424586d60d948974009895a002202ac055219a0c048624203a8b239dc18783072199040e0f4820307550026081937f0011040e216843508661cbc00480390cce116435780eb0c5a45ac4c385750ae615bc1ac9247064617ecb5781031c8201be0378ce4842f14945c9416b9f7e538c84040c98b0a11fc039c6072f21002622d800900e6071414f4073801201cc34e80c882c3007c08a4073801201cc064c6bf050501ee1c1921a80e710cc004807308b6199c2268697086a10b425b84591f2e1abc34b869b0cce134c2fd8165019204a4af482f704ee058427381c70a9201ecbd38fb682c3199c34b84d30bf60adc07c83c105ba399caf6887c8193134c7d74009895a002203cc51d0a5a01de8a0835f22650156182830b21e5014633380b3016a0144250954680a302cc09d80b50bf600dc09e807707da2fc412d80791309002600480510e5e116c0398433089a52548f8862d2bd245aca5a85650ae65a0c25b86af078a07243dc405188b601cc00484330cce113416e9491292a47c4a6c91d92bd20bacaa995ed1a7e04a401780f90f1a13ca017c435085a09a2004c07308b611bc25b80090e5e1504064843300aa002403984b708660324237845b0e5e1abc017811f00e60f0422d872f0a8211340a6816100a21aac6ac8ea322ae0ebc89940518a820e5c671805114c100be2a08a1f047a00ba02ac89502d6058402a8f331d1d05862a0816080ab338c02a8f2d1c1626d4748405599c60dbc2df82b312b639d2017c541005e0e6c50f900b023e1c0402a85bf1e7a1ebc7388e5d001505ae07680f31cc23cc47a58f5511aa3d220b4cff91fb20bf47f440098d5e116425b846f00e6116c333869b0d2e10d42168433078200242318ce3048a047c2ce83210a9615048e4854500b2069426a91d100f63edc011816b06a6085c1978d6f1a0a055c381950902d20c3c11e830d0476312a0b4c16921050c8608f83970cce2644202816182c23a9c190907c872f2b241cb440589ba338c202876d061e3a12202ce0b06ce34842028e908edb338c79684058b7e31ec72f8f3f1dca348473942458d5e04a4122854109aa3eca159d0731a4239ea122cce3048a3c6c1cb81570dfe49dc190899105661db2190c1611f050ace742851d1031091667186970cce2b2416d82ef1f520acc26a80651c4232d412283211a420e9ca448d2d1dca344a028ce8506ce1004202870f00a237fa564c0ed01e63ce42df8f5494c31db47058d211f2239ea3b6c30f19c6397c740470f9d3a39fa231c00900e612dc21983c1085a10d434b869b0d5e1164237845b0cce1c3c2fd876d023e0adc2ce807b112a152c8e4854500b23edc011816b06a6470410b822b14c24b2471693851b263fb42318fee912b00bc50f900b112a2b2480d48959f9a2bc479e87af0b7e00c472e8f411e8a39c23b6c45b08de12dc004870f085a10d40398fb302511c3e26a854125351c067c28e6920123c8c57a900680ab5dd47c390171cd62bd4792400980e612dc21983c1112a10b421a86af08b211bc22d844d2aaa495c4c8805519ca047c04d80b51a320d643b683971d1e3bac0ab86ff0012014c3878ea729aa3a8a004c6ff0e0249dc0048b491b121b2a3b6c6af0ed9341607680f31a6e3d2c73094e91ea51db617b885080ab) (q (ReplayFast.packedGroup 6 0x5ba44054af585c647a4b4d463b836e06bc0d49026815b36c431d8fdc803f007c0b680ac95df01941d783a71a4929863a6873702ee099251dc61905c20944b78918494433dbc7be84f71e6d286e35e951a937700dc01e83f2936b0e245e6499d85be27a24c8c65f0c3e4c148f6498585be5c1a4b1c2e105c62c9a490d263232924566e1897e91bb160ca2248d5aa1a4f2c6e748c38b0a54bc3a348ab8b46168453247f9ae1629b23e7c0b702ad1ee606089b48f3b03146d2474b8b461d2a1cbc233072d034e24f80d28f1b1984b3247858b16389a3aac1cb04991c3e35991c289cb162427247098b0e1e72380c2d111551bb62468a3a8d43069c9c7469f85c6463a34bc49b28350e6e316839a8ccf18544ce464f8b0e591a2fdc611267517be078971e8b7718049d1411385ce044a283c5ab0f9d022e05e808a839b180c0e645038cd243aa278c4eb0a2e306a26ecd391c650dde1bb835489b33dac7bd84f71e69059e8ee81672a25082e036820a89934bf416d445585e6141a224c2e305c22c6a1cbc5730afa4b04434432188c641ec86983071fbd01e626e8078856f56f415b848d091631d215bcc81091e3292159d1fd24322f1a13bc2771b0908a62b2856d045109de1598920843b442c872830b2031086611d823d14f5085680f9019075a39ba0f6c0c5016e3c020e0c6210d1648d42244101899253b205fc3a7075a39a474683051d3502c63108c7080f7501c2e340518b061624441402f805e00248cb805080f32efc62c405180f20024017805101620854017800900f61312058c009005e014413b807b824601e6004802f2652116c02884d900f209dc03d92d723ee4ca4058811f048e49c43558da1223102c60e0812880f74f94123407988660024017932900a20d6425c8159043a0f0453f832f1435014622d8009005e4ca4226807900a203ac9de80b1023a536c05f85bb23ee04041fe932900f608043558454817f002403c802f016202fc2624101816207b205fc37f104d02c6091807880f71aac19090c080f30144219845b001200bc99480790b7626148fb83c106ba12e4058407980a210d422d8009005e4ca403c82b700f64b5434085650ace02c63dc80be80f70024017932908b601e40288359089a01ec1fe837f02021064a4a85ef29b602c409440bf8d560862058d32905b649c41908d6527e242fa03dc009005e131403cc0510866116c004802f265212e4092807900f602c203cc05108b6045c00484b901d610cc017932906b2235448a88c3017e13c403c839700d244e41d794cd0dae1b6c3b38755064e120c18d8467229913c6004845b0972245446a802f00a2116421a80eb08664ca41ac95b109e2159435f896315de0e5c89c83af14410e5e53f8502856f0e0c6ae82b682030dfc080407780ee44f2190c39704720c822f7c11f0dd916765fb82c5174113661c191c4842b0ee41de824725b608549ca43218642277a1cbc9c9139e271c3c289ca83db00240f6432f937646acbd640c78176031c771432193c6279c3c289e0856f1064262421d843a4b6c8c14277898a1164ba94219a1e24b2c86041ed805e131205fc0bf1cf1059605f80c1216d0406067841881a70bc4b9b86a90bde4d9205ac5852a5e5e42058ca7f1362271203bc3d91dfd01d694f938a80a300bc00493f2805f01d408e802f0866302a017c075023a126c03a8009005e04f4058849717e2047c3fc402f892e10cc22d84ab001200bc26c84d509a615bc2f5947d01a61a946b1821903da527c6b1402f8c5a10b421a843308b601d400486670bf6047c24f84af08b2014470d86a1056e2b5c13b94df005e4e4c8e286ec80a301d42168667086a047c24f800924b210cc02884f100ee1674350810080ef10d421984f108b612ac257849f001246e41ac8a7f0169014603a8435085a10cc25581390cce17ec257805100121afc0b28e6702fe0cbcaf6878d0d2e06940e28359072e01da15dc1f307524112159c3ad074e39a20f6ca7f1b66370c62a41018bf60adc5ff40b5816a3964355915f1d523c4c327915081a70e0c8e440ab816e02f472d4075890e0024055849b093e12bc25580eb01a61a7c350845b02020e0c2dd87012f4e0f0434a93bd132202e4093808f1aa653bc47d81a50456072415d807520fd040621983c10cce0efc21a842d0bf6023c0468127064247dc46e800906b21aac080824d00b209641594101a182446482881ed22a101de08094ff048a01da15dd1d31da63f8c797870f1f75034e24f80eb0956126c055800923720d6415d80d3277a2982069c0d30e1111567898fad204a5c8c7be40d388b210cc1e086952ba2034c22a97b48e1303ac00491b90b760d648dc83a1086647dcae886ab2182258c11f8a208b770e0c2a481c72a1d0aee25584af093e0e84ab7957d0b764f8c38481270576091c0e48da1210e42147df8f3b1c060d84076870495e30e3caa14a1f943e4302564c5a10b4e279a530c4330781288687890c122be454489c8f7d01de031c6d34a1fa0b213dc85749ab8866049c1e049858aca5be205cce451ae1003e05c800e92b702e438748519dae0f4c82a40ab815612bc24f812909361164219845b0956002492c88510d4204a4004925912b613543dc89850dda26460698e9e930b002492c81290866214421a832092b710cc004844d12b6) (ReplayFast.packedGroup 6 0x42420b8065064a0d741d084b7095615dc2fa847706fe134c26a8eef239a069429693ad23b239446e18d7b1b661e3a084c4b7095615dc1bf8065184a0ebc6978827021235c2612cd3f0ece5b02296c04b00ca38c42968df089cf068c1a684b71c950d360d184d509ae30946ca834d00ca0c941df84e71b3236441d387679a7e1354269807918ae5f3462e44e79b2a0d343b384c5009634fc032856f186e2bbc1d38eef1c7238946ba8d671abe139c35a4c378aee15bc1f885f508ee01941928e21077e34fc26984d507f238ec71c8079188630dc2448c4c87f334fc03284d309aa0fe403c8e2f1c9a0c6ca679653064d1e3e2338cc68ecf012c6ca834d00ca068c2568d6500ca0c9471083bf1a7e134c26a8e531c7a01e41fccd3f00ca134c26a83a71d92315c62e878f2f9a1d9c1fc8e2e9b2b34fcb7d434d8346135426b8d95009637546f684c5184a391c2bb856f1c520fc471a83d11c920d3469f802f0d690d36032831b1a7e134c533834d0a32321a6f6c4ad1c95375669f84d309aa5ec41c18dd5298e0c3c6f64ec9874e10326b2c3a71c792456032832509a613546d989149ab7188c6ad4d3f88b6068a5c1c48f091624d2576d38527522e0a4cbc5bd132d151e02d80590a8d11262248b3705be2fa20e4c1c92c5d102e6b28aec85834dac0e48a6713a227fcb5589e8850f0b04143434d86c20d34992840a9a734b5c30992d52621346669f8d391a323f6a1aad1db06a93b1e30c943b0c713afea5b80612ea539ee28295fa8a8b151473d4eb381ee03c479c4e239c46299a599c295166517be01885ee80ef01dc1e883d51ded34fe07a8d3e96b3146c2928b589d5b0c8cb164eaba21e11047b04ea9985e0b7c5b74ea78c320a5412882e1288e4f72752c059053e23fa751c2e31cf24604b474e81848e3a0274fc1d50cc6582274ec4eb278a5dba50dc2e514365c1a1adc35906b5194e32f85af03a248020ddc6bf037514f628a86528677183429e833a9d0b10f42218f5c826704cc742420f883a083a74dce9b091a122c6394e9b98fe123c6514e9190421c7c0fd47a5883a1e92747cb971b76316a1cac3951f012cee59d848b091a2ce2146c28d050e52448ec4e8d83062af2745c23715b13a2653e8b53161e2d546dd8b509d0b04bc1fb4af5ad3620943af82e315ea0c5473c823b14ce0a5454c4e8385c65a3c8f292969d030b8cb1d435ba41e0d6a73fc23703a207da73ecaab2445044624c81109cf30b8c8b84e7788b6130273ac2e3210139ce307924128a539c629288829cdf0304ae44e6da7124612735c0f32b9139a62d1881a84730e341c48bd883f7162411c81d103f5399e0ea81d91505264626689909cc736ec6464e61a60e588a1c2d42f0b8e02041c297189cbf076417293b69adf4f8c1e0917725c114ee313853b1add065e0cb853b2b9521f60ec82df10f939762ff86349bb718643108c0283bb18bc0ee44f98c3613e239ec40f098913e62d0851b09f613e40c483430e7907766fd81dc900345b46ed90768ea35e3cbc08d7285575b3c1708751100247ac1554e5984124d4272bc74f130914263e18dd8868b16142ff851b0c365e4471f881310221a443e187bb09f613e42e096230c6a06a41a284030a113916405917f23da204c3e186910c3e13e41e896fc9c87441c882843f1eb106762db819d0a25390617087c323ce076411d96672dee0f3ca924e33a4462fb212ec7bb0c06160c292825d0ee1389e24794649c3745fcb624e0b847a230a33bc2df0ced380e30194368ee7180c3b942ab855658126e4c5991b9137fe1a48d44841b0b7c1064deb8b6a572a6e4c33f1b91376e07193829b93185421442c1ab8e0a320f5c2e904ae07ac1608629250d201eb52957e82230444a3a88069b6344447b1843f222d351e2c38d4691030ffcbd145078692141a1a9c62f22da4f146fd81dd06f2483c1a945eb8bd622026d2d2af0cea164c4414d9f8a3638fa3eec5850bfe168cbc894651026204434887bb0fb9365e17296c305591f7628d87dd087a18d26c9c6072f1524fe303893e9b13189c306942a8f4b0e343d24d858bfe10743904d7385c24f3c92f4af3867e504240ac6c3102a1d1a2fbcd9d21f10c361868af288eb0b042fb847486af0d5c9374d718ade4c841fd4d6f8332530a186c30d218e0c3c8464d65835606d482c42c18c1e514c12b932d058122062f285f70bea220267bd4b72f76072c32b45cb80d201b472d4395872a0c1c2e543959f160c3c7ca41e183c20e525f8d0cf1f8e3fec1879098861b0c34185907a87232fc47f283911fa10c0667b909106024282105c20b28d24e626b1d24124a922d620e88b49ab34a0c9cc4d5184ca598433a45dd8c0e09442ee4d3f81e203dc78f4d3981e603b47a84d37a2c23de4220914a9a5b10741c694669a571afc0b1956a9a4b17b421c4d23955a0b5c5bf428383420a0a690c365227534660778f269a2f15b41154d138c3251b431b420f8b46083c2394d058996198c12895d5232920a6331882899d7282c5208a1d0e122722672c2e11425338e2c285a3276132d6303874a990316a463ac59327613156128829526f5312e40e897ba33620344bd4c0b8bce17b43284bffa7a22df25f8cbf105fe0bf47de4bf19fa60c247e043338c1e0cca36fc0df0dbd2f363029464977f132c2c187d09693)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10743e2821303461454b0b8b6e9a97094430482e12af62b9c6a4cadb0c4210742f0478f899616042b6878f185e075c5f28c0f155e300c6ed85a32b860e2424596c509d6194c4108b290f8659623c7c6e11b762acc553878f15412d665ac8c19183a2ff46048b7b0c3239b4b624b59910608f46a08b59069a0a54b348603268a330421182dd19d24f14aaa940096b333cc3848c588d4b159422686a5168e2d644418a0f1a8234fc52c4d41971a1c245e14d3f869a29725accb5913e228546dd89c29a5f58d427546e196e62de45c286e116ed2d662268b589a532e5c54f8baf0c3a16e25accb5b16b229bc512870913a52d6e4f989c10e1228125acc34d1b76275a5a3ca67142629ac1a689fe8d4b00bc5338a570c5a1a9416e8a1313fe52344e8492195ca00bc575478f8dc22a922ddc41d0c3a16ea2dcc525047a51442dc88030ab6518234bc38d041d18ae6da816f0bf516e6a28959d100513562c485c70bf60eb4b9041358cc2291c50c8a05083a1874701412d825a127416792d713da04b424e813525d647049aa8b5909a904b609682cf0e7a0564a51878e826b04b416785b909361a5c354873d026a528a096c2cf081e18ac1e0832525ae4bac8e0812d16d62d7c5ab8b4f16e22a1cb628921162d18ae207849b287235ba096c40f07820c94af28581059e091c97591c109aa18ac243873d29d6056409689e313d208f485e84671f2518ae3158b1905aa2c4c2d18b112f162c32315d1a51026202c948917f232a2d845ad926d168d135697591c1151229f44418a7b11ce122c539860509a90b3e3158d29059e348c4f642cf859e2cac68686b49a530b3c97591c12ade573c35783250e822c9c5968b21163e122c5918d8f165118ae97591c10c56343c6918b59137d348e2078b5d893a056473b4b5993c627a416a859313ca27bc4f0860516b91a562438e768c5719b416792eb081e0e3c35a849b0d2e46b434a866d0d6a45dc315849b0e5e2d6416e89bf13d200bc2608b1102aa341616a9327047a49425acc49b0b7204d491c84c100122c9a34ac697093616e4167840f0d2a0f04a5181590982002459382f1020a5a5a3c7d2eb081e0e3c05483f729d6476c2b885750f1e57423eecb592f9a2d8c2928b64859f4bac3ee956f059e4b5c357840f0eda020424e81590982113465d8d0519822c6415d8b129a0b2dbc15d8a6699830d3414a8b6126d6377a65dca7315120d345424b5d8b46188424594648fbb0b3c4c38cba8c37186c3ee4b5996ba2d645ad4cbb881e0b3c24e8159098a39dc35a42cf859e27b44df840f0eda4b5c04086af13de0aec4f442cf93d20b3c4f785a318ea26fa167d2eb081e343c34b94a307820c9465d89e9059e27ac2ff8da510264a4482089e499772a0c4418a850a4a1e141668a729913110421f90de990b0b8c4df435783ba029c1ab4c5d891627da61bca410916293243cd52710f2549c376848b14553096082964097ff0b246914b25902a47fa577ce2d2c55292e0ee8aba8307060c70c8e8c9477489445b4a2d9c863a147554a1b96ae08ec66c4973992e08ec5a04917ad1a1f8248ac6230a0d21e63768a2c8097012c73947e9809651e20b3c04b02cd1e3e0258ee08747012c1d1477b8096535a3b3c04b26b91a6e02596028d0f012caa741ff809607fa134c04b04d117d602593628be3012c8ee45eb8096514a215c04b08550a2e025828a8bcb012c3f4457f809615fa2eec0c52b91175e2d185a919f115de67e83491981104e2098a6a8a47186c14b85230c6d15be14a8bb88acf29142458a508a8f1074523454194961ca44f1452d9cc213a630d84e889fb0b8450644e98b425b22273d3c509d5135e0258bfe89ab0b4cbc544d398d60ffc64e447797ea0ffc5f2446b97f20ffc5f444279392123c4e344178c321884521441394520ffc51c43fb809653821fcc2c51d4d083e245820e87eb0b342ee43bf8b5e397a1d4c5af14350dde2d78e8285570b24155435d8c123412089c5ed02250cce213833286ab0b248cc434d858a28ea15dc2c70ef5065e2db8196856b120415a924b0b9a0e242eb969508d509161b38ec4845b163c209420d875a0aea0d1c60910f105a6164820c82770de4274410986c632ea04fc5991649022634c869a80cb164c4b9404b80960194044809f0212068a04fc09f034502260258065064a02241df4109897612e46b28c24813f012c25d8e4a809734fc025803b007a151c08481a3096e04ec1d08d9b013e14b49d689148277042402581a30ade015c01e8577006e12ac1fd805b083104260258065064a0efc0d18039027634fc2a3803d007600b4015810902d21d9c1d3809f1b22357c076824482d300dc01e83f500ca0c941df8d3f0a8e38ec6a583a7045a245a084c04b006e00f41fa80391bda391c6a080771265012e2f8810909fa012c25b85ea8097042427e85e50ace1a1c0328325077e068c256816900961d9c0938aee809734fc26a84d30a8201941928e21077e15bc2bb8d991c76012c1a6947d07e10d3626a84d706ee01941d38d3f09aa134c2a083f882d313f42568065064a0efc69f84d509a6150471a8e471c921d9c1d48d29274e35240b483d5069a5ef46d7434d9a7e134c26a8c851912146c643410983460d3425b8d9b1b2a139c0d1834d00ca0c942bb856709aa135c0848fab06aa) (ReplayFast.packedGroup 6 0x220c0518a9f160a2b7c14a86030a4a187431c88030f8659c4b368a88814715b42b585651b1a220c16c85a301460fc41a180a92aea0b748d140a995ce0ac456d40a385b25a4412b8427057e5db407c8ae715b61a5c566409b95162acc5578aa5052a180c2d18ddb1d8e18e417187fb14ea270c8bf835724462a8a02ac1350b1a1abc25d84ad096e116422d844d047a02a402a88e5170a30bc60382d1052a180c6dd861d084618e460e84eb100620143e1875f06220b7404d8bf90b6a02fc28a853709ca018c59680a32a420fdc0d083e8817f18bcb6e409b847a1624b13961f283a2fa202ac23d05b23634ab6917b2e0a15b410a805503820ffc04d920910f1026e85991f1043901562b5856529d60fc49d38373025209dc63d809b23e2484402a8e95017e08342794215972e316c6dd8c6a83832e8c7318c9c815304d42c686af095a12dc22c845b089a11141a180a905b23634ab6917b2e0a15942b581c107e2188410a881f2d365b14b388e88842b188416c823d0f7608541689185056e4234b388246842b18842d181d728a22ec45cd8b8d15564aaa054c445068604d42c684ad096e116422d844d1bb6085499581c101520b3c410881f0f861eec4be851523ee0f2c5c08b751a9a2dea1e5c589047a168c3e185c71bb60d0c32f85bb230a0f2cbf08c1922da5dc459442cfad8a38ca054d56d05864cac8ae80a92ba61db42a082cf01023a4210ac45b026a376c22283430b4608f42c4858d0d5e12ec25684b708b2113426991c107e607049d385411042207c38f87c30f2a1eec2e3821517021b845b98b7916f60e249868d4f0586135210ad18517ca303c1c484070916083c93a83eb04291506b4d96c51642029c50644d39bb6168c309854109a616e434585bb091e07049f38a0a8b772fd46dd8bee8b7308f42c48821103e1f0c3dd85c7230a11da2a0cb7716ea39f45b944d38b2e376c11e854109a6300a2a0c3430b4608f42c482950c065aac8c294450846200c3fd851509d61f0c8bf8ddd0b8e5b1c35f83d12aba2c72269d7e117ea11dc55d848f048e42ca222c1350b1a12b425b845908b6113460f85a3047a16240e086210562134c2a08b7905b23634ab68bb1088a2e2a2a0c5a30562188414a86032d5646142968ec70ff60b748bf92230a8228345f68357164115068da81050a81134e6079691149d0ac631092ab091610748c941c183820ac4601969114850ac62d1823d0b1218641588b7705b23634ab68ba71712111630085252aea16e417e9444856318646dd96ab230a1fec8bf9563056236345058beb06ae2c7a158ca3d2d222ff20e0cbfb194a2e946c68dbb194104d62c686af097612b425b861308b2116c2268b59026a0b842d182b1058e162411e81d505761c241f7942f2776009c38d87e100d60c4418a81f712fa171c0d880bd01e6021436b86db15aa4f6c3c980312c8a0f341c681c112990ac62d182e1088a2b9c54d8adb25560b1412886210916107440f82b107521e544e980f91976111c07182f3029911162d182e10c3255d41a688b711062a4c5488821103e353c2cb848b083a479c34887950586111c22280e3068627042dd8a8f071a5b943a88a9701f22aec269814a8b770fcc1ab84d3812621f4539413596b2163435784ad096e116422d844d09a604d454f8b052cd232ec1ab89d6826b116c2c684b7095a1abc5ac84d308b211345688b5b0b7604d440187c517862ebc30e94508f8b59a46dd8d3f06ae330209acb5b0b76075411e8589058e1134948871f0f864644aed80810eda04d43e28515178633a4b3493c519812d6e0ea823d058e11343a7874d0e3e1eec8c880810eda2d6c3e28bc3230e32c25adcbd5257633ca09ac1352ef22f52568c1d5047a1624163845b0b1a12dc25686af16b2134c22c844d25d62ef409a85bb0e9e1c7c0fb816f086659aa09ac2c7026a094414a860315a104d611e858905422ee45ad874f0f861ae427295db0aae2c645e581dd02692d6e5cb838903aa0b1c3318b5b06ae2c642d382df2cae56825dec1d5047a162416385151bba05bc35f81f70e3646f42dd92a70a364f545e545bb85422f54a108a6f06ae3aa2269c6130b76075411e82c70cc6134c5de8cdf17aa3274679838d0b4a1c425dec1d50b120b1c5de89ab2ad92ef633187c5199e323462d8bc3196212241c685a507fe0944301841d0c3a38dc38b44d383aa1624331844d1a9e26ac2698bbd17722ebc5cb8ba307120ffcb1384890b4a34a2269ccdf193a0adc1c68c9d0b4a162463584d32c4e34a671b959e977b094411e8589058e0a5430192a702de377428a8ad188de1cd63fe873504c516ee2268a9f160a2b7c56896690c064c242dd8cbb15fa220c2cb8aba96b316342568c1e8b1b184c34186810ad6163408f94ec8d4b299c1a682e117222a64b518b9c8b1b184c340868305b20b0c96b92d508b2116c352974104271604226821314ce163467789b5977a0d3460b458d94ce24845bf8be3155a3004615829502ee5aac3108b2728321634697492194ce180426586630f1e2f44bd98cdb197e094414a8dbf083a187499e478f94ce0d341708b9117662a644da838903aa2f141df93b71626077448142138ada11345ac878f04261f1417095748f8b113469485bb8cc611341288dbb124216ec56f421383ae352c6618cdf160a)) (q (ReplayFast.packedGroup 6 0x2122d9c5b31d0e04747c9853d215e0d8c2dcc44108f916ce07a80bd0a82055c7c986fd2a924a0477194e707924c4c857859586c6110493f4541a17a03d405e81570dfe163485486fd0dd201a42ca8f4701be10c42a0459581ea055c37e92811bc235ac07590a102863b8ca5e9059050209ec343458d86d253522bcc11d1d0d15462a88f4704de047c1804551823a10cc74390a90aa21bfc6f74551a17a0ebc93b94d52a1a0dac771895121810d861b08367215e52a48544541a15e14f618e93cc8a6f322486e44f39af23af226ac68904021ad474044d3818a5942224c3ad2c49111624b8ad71a3d10ee28d85171831108e6be829906250fde30c8aff26665d121f8d14708763dba1f4d65d1ba101d616f807513090f2e20184012455022e384808a817f188c05f4373a37a45fc164848d2ed10d5e16481d90caa173c2e98dbd1cad0a9e1538472861b0b1433181d5047a1c42178c589047a0b9638f87c30c550b3e170822c84ef161cafc42399a9e220a10bc0b7018a0f72109c5a11b3d083611d823d14ee062c5618213047a27120c5c135047a083455a9223103a20340c5420d847a47040c58ab91c36202a0c5c07915824f5c5464079826a18840c5820d05b208e48fe8821104a1d7c6568d8d05b259c43e1917b04ee085c2b2823d12fa0b4403c83110c5e1f2c5994277957e220caca8a76842f2a345c68cad042e25f211cc20d026a188416c8cad14ce2e4414a967116625a2455e420d841a062c09a862104722e448fe88210f8609dc11c813503162e4431091fd104a1d7c40e919b10421f0c38f88c7151a022e2d18589058e075415d823d266a36d418885c7062a06c41b780f3011509de4be8a8c8473062c09a8621047209dcba18c571106318c8fe427784a20b1409a8621276a20a420e82cf157a09dc55c42cf8c120b141288a6115fd09de09a86210b46206c07c86b3123d08e6310822d0c422afc57f967f0d7a30e4412868f090e122c9798c4e845b094416293b50e6e180c998420d831604d41068b1b045a2f945b996ab154108b65b986212e862f7c5f18aa1100e47f2106c18b026a18841068be516e6180c14a822d09d648b440f87bb2c462f8a116c1350c42062c1068be517c60a5430196351b550836ba18bdf17c62a840288b73047a570c69782b2831704d417082e303160b743448449140e08341168bd90b5a2a845b9847925aa2f745ef823917c6163c26582cf0fa2570c41081cf09d61f0c3c0422d95422dcc0ee84eb25aa2f7cae18be2841b0b845508b730d121124310820c838734ac35f81c32d2508363598be517c6180c14a85a30b1208f4a2285150a36139a0c5c2d924d259c44ee413580ca311c1068c49026a0b84171818b17b504d65c48065188e04d43598c451886083462488b7103e1eec39b86190c060a54ba28da90a2a30fc6ee8d8d02de36fc5ed418bace22cba09ac18b026a0194b388c46831708346248065188e2f6c0c58c4517124b5455b87a1187d062e5c48bdb0c5209441068c4900ca311c170860b25aa062c55b4135965e310c5c4827717b608b409a8c4484ef2cbc5c4820d1892019462382d9195a2adcb558c44845b083462482e52d722ada106c20d143901960328a1c838317fc30c968a80cb2e240e08bdb0592083462496cf05c219b4032860704a21f542f0881d0c3e3104b7081dd187a5d6c61941c1841a312448e810526e62e245978ab72d5615e4622418b845a30fa09ac2a100ca2cbc621860b047604d462486ad005e0bc40c54135847618a430586b3026a160434041358c1607042d382df03b24eec34683110fc20a3c29e966c80cb2f6c5978c470592019461f858b04ee31146138135189109de2c582c92962204c3e19593188501966238b2f17b601946228e072f4a2e22032cb2f1c0e09dc03282f1851e559c5c4427785921454621952d0fc608768cd880d0ce62612032c60d16fa08740328c48843b00bc621420d841a31143588c43042b00bc8e5420dae820854623820d17b62adc6e888110f762e2414a82f10bfe310cb11849f0e5e310210ac21d042a2f6a10ec2f12b560b64a0942158d5e08361068b2f042718b4bc1420d988e0b2448d8919130e30cc2d8820d0b6631041a28c42841b127cb3d41f18d62127c9a741c1858e2ada09ac6b12e822872032c5af05ca019455b40bf86921334331841d071a1fc4a6587170f0639642a840a98c0e469416b937a81371b946e740718b2619d202ac58d0d5e116c226805514ce01c416182d9013630ac65f8bd10c3a0a54301918504a21cd204dc07105b2026c22d805514ce163425684b708b2113430c89ab015230045bf91852d561fec593917f24462fcc1ab8a128153116c02a8a67089a0d3403882c301362e442ca86a523821e3c4ff40718136116c02a8a670b1a1abc25d84ad08b21134ab6917b1a9e5c142c08071017e26d40548a1316fe0b4410940bf889a30ac67780a9858e24845a34071a2f615b4b828d4f2ada5a44b388257048e0afc03880a3986e29aa038c30d28d6525403881f08137116c02a8a670b1a1abc25d84ad089a2b6458180a31a9e5c144418ae50c02122c04d40a385b2028a04dc09b01472ab41a68a9881375a44b38824711ce3214186828f1d8d01562c686af095a12dc22c845b089a04d402a809b05b236348bd970500a2) (q (ReplayFast.packedGroup 6 0x5a45c082d90d6a0786ad38a00836b1d3c410939e82d305a45e981e1036a2e4a0f0c16917a61abc5ea81f314cd05a6164822504422ed4500815902d22f540f08b93071246ec2c883bf173e57dc58a4169940205641108bb511c2238c24f8a67001213041fe8245172612049b3816910262c543be978304160eca112c0f9044a121c1aa8bd5093e2802112c0f904422ed4500822514ce056400484c1048a2e4c24085d12c5109161fe858504422ed4330840f15362e7c0ea823d071a169405a85c70b9e567a112c221176a2f540f082ab09022e4a110d6e11401082e192802883e71c2454d41e18d121ad40daca9b03ae1abc5338bd5034e1d045c041a78b46162411e81d507de0b1c15d87e10709007e13f801e830300449088fb482cb55b46a7834082bb06d40dc85c2829b180c1689330828f27c450a84eb1386283c14a941482831864167413d83a20bc209bc619045904668ce808b8b460b8404586b881df02340f040ab85220a4cbae409d8712083a014c5e31a4900560148eed024a00a477680ef1dce00f477e803b1dba00e4760845d1da603b40558127023e396c7618119002a009c04e86ef1daa069c36040ab8156030cab88010805300a4769812300523b4c01e8efd00763b7401c8ec10036016422e8e5b004e045c7618f0d0b96037c09e8ef106be0c6c1d783270ec61adc0ae8136827b00e476080291da6045c76180df01de3b9c01e8efd00b204642198f0908821902014c01b00b200a409b409d80b2006c0bf4029827a3bc4014803d1dfa00e4760811d023210cc76185b91e1100a609e8ef100763b740d3802900723b04076803d1dfa1174055811908660274784413d80763b740d380391d8203b401e8efd08ba0d7c09e8e5b015607cc36a83af1e1904f601d8edd034e015c02c805b1d2e00e401e8efd1d8203b41d08da70186004402b8059049904661af83631de210cc78440ef823203bc46641198036016408c813782fe3b5208cc0ef00723b0412f8eed024a049c08f8ed3015653c476140ef80723b0401e8efd08863c442208f0900763b740d580ef02323c142578f0d1da6395421984a11de1046601c8ec1007a3bf42218f11088212ac78440ff84960042063c36d01ee1b22010c2d105a6275200fc27907450056076939c8027051c26e401180223d1c0098015217203d46818fce802b004c08c8fcf01e641fc0088f471bc21dea009c0111e8e031c85c81191f9e004c7c98139098a053409b855109b9004e08c8fcf00223d1c06390b9217a04f425590bf08ce004c0108ee3029a0504850801f002a055c37e86c50e3203fc1708492803f053408c8fcf0026008400f8ee2802b3f3c2078014829b00440758f46804302dc6ac87ce802700447a380eb0792004c00fc0111e8e031c85c811901f204f425590bf217a119c01087b3019e050401c8de1029a09b41398275142207142888a1f003e04042159553112a331a0a6c11909b900860a094df004252ac4a884dc80270f2485e80c7217204f425590bf08ce03e408c8fcf00223d1c771814f00da1f3c1ec86fd215e1b14385835901fa13d413e826f00264164205818e827b04647e780c7217242f40088f47216e13140628dcd0dfa1bfc38192810e621dd409e83c901d605140a190a11dc62734a5394df262608041048023063242a482c83a707760d9c1948e7b081a14a4860413d82323f3c85e90b71b9a1bf494084491d0e031426293991dc60d8438283a1274d04660088d031e8d031e0088f471a063f3c0088f47089a130c07581391ad6050c7c990a11dc606fc104905904e61372042c38111f5005605e80b7023100460088015022e42f40a690b9097e021485b836d0279021685b836d01e23e4c22090af02463a1c0b28069075a021436986db25021e4c0638409081a42a41e48ae1048a0c64abb90c0829b42f408b8f9301be005485b84af217e119c2f081231d0d031ea5493131dc6031c1e4939882333a1c9d38ee2802b12cc25c90bf217242f4078843f029a42a41b482a31f261e6400a8769075e0464743414d829a0c749e484b3217e12e485c843f01e242f477181171f26119cb86414d822e12cc85f84b9217242bc1b1843f027b11f47c940119f9e004409e84ab029a42e42d990a8827b04f4263414d80223f3c07690bd095642e40a68ee3016e055c37f858d1d0e04741f58f92829b004425590b91f9e55241f28f930a823a1c9de8147024e0c02008cfcf01da00c485e90bf09861314008814d1dc6033c21990a90056047408f87b31d0e069405e8def075e53fc37f836b06be49dc86090af26ae475c4d8414d81da42f405b87cf0dfa1bfc9409277023a3a1c03394e7299a0f241ec90a9262642ba09ecfcf01da42f485b84c51b9a1bfc93b814d1f2604f477195110af104f607690bd1b9a1c0c3ba86ff0eca031409e836103024ef474383ad081a00bc2548461090506061b080ed217a37343818775018a0f2420483ad0af105367e795fd216d00467c980df1f9e42f425590bf08ce00447438def00d21bca008d0bd1f2612ac85f846701c637840089473081e0534526802f10f105360a6814b29320884112828a80233f3c7c990bd095642fc1bf8467104e0f240088d67041642bc1f18ee28023037c07680b71dc60dd485784430dee00440c045e182ca01a42ddc3ad277e) (ReplayFast.packedGroup 6 0x240af80b900ee121c4d485ad04aa267c35989a51336161446d82d30c0e51943a582e1012e13aa12ac9a9090e5cd440e880d064e09541ddc631003601644cd852512fe0ece2cb86112b5d0c9e2439735103e1eec30c8289ae8a236a12ac9a50bfe095205cc03d00764e4c01b8009096a015c02c8487064e5e9c35a83b30776016c2a5824d0172353c161829f1b1a145401e803b0072167c2db850111fe0a2417d813f049e0f1414a86031a4e344c1f5936b1f110f1647788c5075222721ddc03d0076581a1d9d7a7007a00ec4dc85ad070a26ccb0383a794ce016402d85150a963634449890b072f0fbc3f0897c870b5e9c9354327af4e00f401d86b306fe189c28885150c960c9c4de89af118234544774327807600e447f828905ba095c9298821103a1f0c8cd880d064e244445f94b311d50c9e1938959120a24dc46f4327aa5a4f5c44e4255a64e221a103c03d006e00e402c8295053e3d3c7a683d31d61057e004815f0d621acc243820712b226bc4d6824ba446207440683611119081e01e803b040e092c47588ef11b6488c1bf86271042227428887c304a9092e01e803b04964f5c409880b0f8645fc91189a906fe189c460851104ab1454a96424b80ae00f401b803900b226941bf824b117e08ec12a420792ca25844ab88cd05a60dfc303874b05c6229a0afc057007201641038959053e09344ae88cd02be21ea103c00900ee081c4d79223103a466c1934361a34a237a193ca67135e00e402c86b5111a237c14f8aff05a20a5448282d91e91081e0048077040e26e491188210f8600242568327105e015c01e803b005a00dc01c805911260a7c126823d12fa3acc7a18851035a0f2a193c03d006e00e47b88eb907a63da212aca951e85081e0048077095a015c00e805900b6081c21286b5053e184c98c824d02ca076c08f922329da46c441083970a1201e2103c61d090e09544bc9223103e1eec46980570072016414f824d040d095630e8057006e00e402c841d053e09340ed9223103e1e54225825506523d0c1e98eae84ab488c40f87bb0c3a00e4103c2952e8a3d3c2df8f3883b700e4477889b02bf0a5411e8f3880ef5e9c24f8852801300f401b803900b20fcc03b97a70d62057c0ed899b133e00241e28957053e236c4b38295091207b629b8f5283b700dc01e83f300ee057c02b805900b61ac46a981ed070a076c260815910ae146c42d41db806e00f41f9807702be015c02c805b0d62354c0f68385074e44fc1b78ef9017600ec83081ad03b600b425d802f202620b407694fe83db015c02c807700b61ac46a98037007a0fcc0af81db03da0f641ea8361040e00f4244843f064e44ea0f6c05700b201dc02d86b11aa600dc01e83f302be076c0f683d104aa122421f8ef5064f00bc42b83bf12d9095601b803d07e601dc0af805700b2016c3588d5303da0f4477d820792b2146c4ae41ed807a00ec01b83611db213dc77941db807a00ec01b803909b2076c1ec83d11d6d076e01e803700723d9c1ea8eb482bf015c02c805b0d62354cbd3803d007224ec49e89410a36002449988cb053e0a5429b8f5480ef0c9c1dd83e3076601dc4b2848d237601940af8d77098239dc226895d0bfe1864b9a881f103a1eec40686390c6a14548fb895506164aba0afc159109101de19383bb07c60ecc1c68661007a00ec01b8039091210742798077081216b49118621103a1cb4a3880df03da12ec78384411df238ac830812500da28b4337867105920b5416987f12316057c12a820703b507b601b803d007213cc6bb81ed07d510261dd832707c600f401c88ef0d6a0b4c22d8e77024a28b21f1c3b3137a12341c6803700722584911841d103a218439681592dde11ca1ddc327077625d4b70886087770c9c1d983bb12f2253c247884b006e00e40ac814b01f204141aa88fc87770c9c1d9805700b2016c1df83bb101645fc433922310910eeea6d810d078a239422d932b077624c4ba889b88777536c1e283bf007a00dc1f986a307750f16a6d811709810efe01b803902b25c221ddc0f9021a0d5447243b3806e00f41f9894b128e0ecc49a96e129b61a8c07c810d06aa23da1d9c037007a0fcc4a5893d12665b1440e880d1b06232a1d3c03b006e13dc76d83d320c90e1601e8037229a3c3c1e9915a86ff189c6fd43758b2e184400d80592b5d0d8601e803722820f64781432990de08f446f43278d661abc02a8037007a0fcc02b805900b613040ac83270d46219a193c84910ae00dc01e83f31086015c01e80370072016402d8f0709e6110489f81251a9e152c8a685bf049a42b207fc05700b2080411d80fe863b16b463a431ba78a27f203bc07722a90c66123936b00210c067458b4a824304841e242cfa7b24712151c2950bfe187416487d50eb21ff4211831106265d148c280c306e2597a149c8a905350a4616487230622174c62f87588517388c13cc2470021097e3f19666848b16941c383ff07b908963108bac8443385c5ca41d791d60b2446240bf83b202fa0b4c16903c22f4c0eb917883c305a40f08bd52e8228020f0c221162a19b40f08b8102d20b241708a0105e60b6c87c422183c22e044af8a9a83c305a40eb820b03c22f5454d8a01020a0ba49b984d51629082e16c868481a7041406941f38692448a0b4ca0103e605a49348b8083e7)))) (q (q (ReplayFast.packedGroup 6 0x2e615589608123002402b805b0832236408f917a8113002402b80370072016402d8091011212c425e8965017224c40ed8867077e56fc0a5897905ba03e40828389083a11c448987ad0d7a4dd447740b98112024400484b10172022400489af081e252c2d28091096e12c41fe88ef03da55bc4de86072a62226a0f6c965091226e4477803d0072259402c829f052a07b20edc08901220024258803d007212dc4b2805700b224c41038979090226f435989b9135e23bc14f824d052a14dc0ed420781220024258805900ae016c04483bf10cd02e699589788113024400484b12bd2015c04880b9001200e425884bd0d621abcbd383fd040e0224b3d420790ae20fc564886110b620dc16485ff03e708ec05a40918122015c02c824d0fce5d04103885683af075c0f982c5122107ce16981d68317236420c415f807a00ec00e805900b65c9c96a8d390aca0f1c60540ff807a00e469b409184aa26ba004c00901fe057c02b803d007600dc02c81f30122093412a801110d208f40c5899710ee46ec43f96e110865b842d18585007a00dc1978487107a21241698d928123057c02b8019003a016402d824d01220954008823d0316225c96a834114fd07ce00480ff02be015c02c81f3049a004411e92d7112d07ce00480ff02be07cc12ac05700b2093444d824b847a00420f9c00901fe057c0f98057007a00dc02c824d002221a411e8af110ed07ce02b803d006e01641978487049a00444348057007600dc02c824d0022089c19482dd05a632d20afc15f135a015c01e803b003600dc02c801525aa237c126888d02fe260c0088177046e412482688b307a6265c49e41f1820a07aa0afc15f127a26ec24e885682bf26bc125895881ff0024bd3805900b603fc2a481f32396057c42d825510a6146c0f841f3805e057e0af849f10ad057e0f9815f0032006c00e96cd005e5e9c0af893b003a006c00c96cd01fe250428d805900b6152449981f1807a00ec01c915120d2110451040ff82be006400d801d03e25b343f380ff114907c60f8837505ee215a1bac25501725e9c01e8039005e472c41f8853099a188c1a484c7155221841f88585127e20f212ac959042a21220f9c03d006e0cba0f8c25503e25e9c01e8375109207cc429437582be210a193c2d9195902e631682eb017107c616e81f11d4a0b7431280b8840f21a400841f1af4e00f401b805900b60c9c0f886310a92081c45988ad0a3600548a8915f07a620dc4c388a4840f0164bd3805b03e218c42a48037070a0dd400a8209040d0e1616f890483e30c9c16e8385106e07c445c438585be0b74485934f093e20fa1bad7a7070a146c49d837510a50e1616e803b006e34421bac4a713750c9e16e8057007600dc02c86e684ab127c0ac84c4840f00dc00a803d0076418c1e9906682bf126c4dd40b984ae4a1a03bc8cd0c0e54c443d402da3ee263a004c00900ee02e40af832714ce0954193800900ee02e40af848723da207c3dd802d093a0dd4430402d864e095400480770172057c24391ed103e1eec41087870b52187c25a803d005a00dc02c83751062251c4758603053e148c14a9745040e4614693852101e22184a7f8499042e0e344ba437589ea006c02c88df052a4be41d98982864f095400480770172057c24391ed103e1eec41087c30c3e0c9c28d974512fa21ba193c9b309ea006c02c8169064e0ecc4c44327ab86224a12ac00900ee02e40af866d0d121ad2124caed2311057e24391ed103a13d400c801b003a18c4359800302be26b412a96cd049225b424c8856849318c48f6881f0f2a208434887870b52187c016838d12b2079c20e8349049250a4158844b07be06b41b780f1017648aa12ac80d0e5a121c24a896d12b24a3c49192e913062f84446415f890e47b441087c302be09544be889684ab145428b898f0c1a09544968961064e22044a34327807a006c01b80591b1656b212ac517283a263a0afc585090e47b440e880d10421f0c2d4815f0b864f5c194415f890e47b440e880d27ae00f401b85150a2e057c1448d8b0036016446b860d2b59057e24391ed103a20340af825485134f5c4654255a7ae23320afc5170a2a47b440e880d27ae20843c383491a8a235c8fb88c8817301dc004848701721ac435989af137a16144b288ef27ae181c40987870d221f0c12a899502be14548fb893125a225e424a8dff1295057e9eb88130f861a442c285a1007a00ec01b8d150fae057a12ac5a1007a00ec01b8dc12eaa145c0afc8c11296170c11989968173002403b84f50172057c4d789bd06ea226c47795c31329057e357849f10c102e603b8009096a49ac34e849b093e216c02c84f500b6152442b85ff007a168428d80b910860d242969015060a448205cd45f10f501de03b8009090e02e435886b302be095449d849d10a5095601e803b06fe189c28985110b6a145449e8947114a0b8ca9692192eb1057e01e803b129626a42da934a817301dc004803d007602e4bd3825502be252a12ac009007a00ec1c28255128226cc53385b50b460e9c2874255807a00ec00c801b003a09540af96cc84ab121cb6388210f86006c02c8255128e0a2428a85251afe24e2144c97d10ed095601e803b02bf16d49c940b9890e24ec4cd899f093626a430c96c7103e1eec05c926b134902e61dd828880ef) (ReplayFast.packedGroup 6 0x2cac359832f94ea091c1258b2681932ca40648b1f065e2c745969223103a203458493d7164d0d06169874a865f2c7c59480c9165a276c10f8b21091604b458d82b5164d032694a834b164e00bc35880c9093e276a194c41d09162642184c2e114290a262f185e9051909560b781da849b01e4633413d858604f2113c62106ed08762d1839682eb180430c82e1058a094414a83f9069a5234638944703b603d43ab87fb02ea0c44ba280c30a56090a103c16f2c0107b6164821c83d718b4af541e58b0a17fcb7283490f9a484c296880d0fca5e4418495da83b7094417082c52f3236fa0ebc5d30b9a0b1ca16418b8c0e164461140e981da49f4074416586da0dc48a0415f8c4e351a0adc23b0021052e9e18568801300246b1413f801220aa025c009009504560048af28227002423a41018012040207fc00902b503260048976813f0024208409180120792044c009142101f600494ee80f7002404f4077801211a2032c0092d5d018e004811280b7002428140598012564202bc0090fb100f600489b68077002403e403980124aca01bc00924e500b60049240804b0024012401d8012018a00dc47f296100662d28344802b168c03d400f8b065c3a004c01501fe022400489ad11be24dc4ac4009811203fc00a82e10542003c00483fd0b46075c00c85851c9e07046378561007205a444e837f119a236c3109429101e232c207961b11921204469401981120b84475801900361af441291fd0c42258200dc8eb0112168c170800907fa015c01e803b006e016ca5988a9117e073c2aa96fd0b8e1454119955d045626942de8517005a106200cc2e100ae016402d87e30f86466c0da94b3073222fa00ac0ff001e015c02c8015049a006400d891103d6218200dc0890b4600241fe801b00ee49b4b629223003a121c47e847b11ed007601d80370c4247f492596c52d360b74243822728ea444c4f1401b904220743e1880d23de4f5c4374019811203fc4d68905111a256400c881d101a0d8200cc6210076006400d801d2d36488c45988571aaa5b3201cc5850112168c00483fd007a00ec30382d3016a4c5c064922f0476188428a89572aba229a00ac0890d1203fc35a805700b209340088065001e0a7c1948015052a4dcc4854015806e005401d80391f323d5c82e806d012103fe007808900120ff402a80ff022a3a9416e813f10e2242c482823d0b12168c43988b6827f03fc75282dd011200241fe813f026e299c44985a307de1f848f7413f811200241fe886f0652237c16381d50b12168c3469236822b184c00e805b05b254740b285f881ff0154359815e8173166c0d340918dbe52e2032c869111a08dc459400f811202e400780650d66024430c862112b9024604880f9011203fc083810512da234c73488fc81ff03e4044884b10ae20f408685a3103620fa048c00f0172002407f840f012103fe230800f017201943598009097a03e4044805700b2016c07f82d9022a56fc16e813f03da2574466813711f104fe245848d126503fe02d800900ae55b420c40658012015402b805b0986046c34292b50315003e05c800f027e019407c8089029624cc24680ff020a21220a5c06501f202244a783bf021a1a8c07f40658012103c4b0814b0902019209fc00f01f20224004813f021a04140ed840f040e25d44d6809d1259081e425808909025ba4491880b27ae23220edc13f020a043407c80890d12006400d801d10f221840ed89352dd2202c14496cc83b702249118821103a1f0c39681db28e2212a0edc0890b5a00241fe8553071a25b42e3823d10fd04fe05c813f077e076c43080b9077e022435180f906aa20fa0edc0b9238204fe044862101f2002402b805900b604540ac95bf05ba04fc20781db09161074347881d0e5a11cc1c4892d06aa23c20edc08911fa25d449b88d2827f2e0c0ed40b981f2022424380b9093a041c082813f01fe076e0ed82e106aa25d4103894683b723f469688f6827f02e4082813f020e127400484b1090e03e404492d503b607b417182e1113e2264b938ea483db07b449a88fd11a659fc43f41ed96d207b447b82078f4a58620f6d375266a21ba0edc94f11f224cc466887b12aa0e342d68251058a132c2c78404817302e400740ff91f20d544b040b9801212c4044868900ae016402d81db022a212c92e88610902210420784a8801f003c05c849903b502e600780f9011202e4425849d020a24d447e894f05c2596c0f640b98012003c25584b101fe002400784b1093a04fc082808901720224170912883b7121c07c8089021a20fc17081db0d7a2094bac885683b74cd4419414ba382253a007c117001d03fe07f8848817323dcb9688f8801f022402b803b006e016405c800f05ba0b8c3738836801f02e4044868900ae00f401d80370072016402d814b109604340ed82fb22da0e64429906b1eee3c2c8a4901f09ee03b400791650eaa42ea0edc03d0072449c7b28ff72239052e05c80f91092022423685a310ad02e607c80892b7e041c08282dd017223f447c846d0b46241205cc10701f256fc16e81db02961af440b8089017225d44b682c90e8d02e65b480b882971af44128089040e1acc12a814b12b222dc4ae425592e222dc4b6420780aa130a0edd5bf05ba076c0f6d33510fd076e044814b266a21ea0a5c621265d)) (q (ReplayFast.packedGroup 6 0x48c006c00d003e3d8c7f980ed0056445400b8e99007e10cc2559101221a0d9ca6a94f8807f44547f9802b090e007c7b180ed2222131c1fe803f2a923e84a78962508820ebc884853d220100fe00f8f631fe603b4709800b1dda0d4403381570dfa1bfc94092770132543404183870b620ec40e885630fb616541ed4017802e3fcc015801f07d63d8a00bc11d1f4100367f9802b0986007c7b180ed02ae1bf437f86e924ee0fac0728fa1001a047488a8e99299a005a00fc01f1a0600fc13f82750bed00fe6818e15008210d4216803e8083385413683a28057031488680bd016e00ac74c82711dd900fe1fd85f6803f340c00f84c28057385406180bd016e424474c8eed274e52641dc83bd03fd007e3e4801f1c2a35ac87c877b1b39007e7f9911101ea03ac6b58139028643e47d08eed037e082482f82731b39005e21991008017007c6fa84331c0200ac0058d57007e346c00b8d87017a03a200bc03f1a3604bc01580410016355c01884d1099e037c03480170dd6039a01fc02b0016355c08e8d6d007e048c6c3403fa9e2013423e402b8056007c6fa800b007e355a020c02b003e37d40058d57008a011c02084331c0217bc01fc43f0882382429e8df8805700ac700801f081500ae0158d870016355c01f80df025d00fe0158d87009234f401f804f022e10246b6403f8016355c21f803f1c11013e0058d570062134426780e70dd6013c00b40499bfa00ac6c381310092013e01383f2809302ec00f8df50016355c018804907920f4c9898df88093134426792ee807f007c6fa800b1aae1104a548df8805737f40aa844d098203141b6801f1bea002c6ab927f088237e4a5493131a7a0f2401592810dfa35a2015d39929ce00fc6b6401f803e380426584cf0056215200fc02b099e132c00f8e0d06d60caa00fc02b099e132c19584d10996014c1b3835f1bfa37e401d8dc7003e361c02480d90e1a475c3838da302f607bc1f9401f8076371c0278d3d12a2007a027c03b1b8e0e0c0058d57009e01f447d8de312b636e2027c4d1099a035468d804f1b72081404d818c809f14146ae86491c2100fe08e8d1a80571d8c01f8d6d0056361c39886ff0016355c08e8def1a3500fe374800b1aae00fc9ce4049899a0d9c1b5835f1bfa38346fc80d9010a475c6dc86a11b4500ae3b1802b0016355c01884d1099e048c08b8d1b1ada01a406f86b6803f0c3c6f1400b801637d4024827504da3424343400b809209bc6f9800b1b72007c70084d1099e13342658369009e06b40d48e0d1b8e0cac3b587630e261dbc0c982091a7a14741bc8df9069e10f40b88e088093007c7008de309a213340058db90356063c38a87b70092383438692771a12013c6fa837d085e10dc1fd8df3060a361c08b81231ada346c01380c70396071c6e397dd1b45031e26884cd001636e40d5818f0e2600cc00f8e01003a499405980c71bf9013e26884cd001636e40c7870d0e62007c70084cf09962152005c01f1c02342426784cd099609cc13d82811bc61a1c6fa836906561dac3b187310f621dbc37f80491c1a002c075813b1bf20d3c21e8e090f92050c6c38d3d016e35a2005c01f1c0209cc6f184cb099e09ec1408d090d0e37d41b4832b0ed61ec40248e0d04fa37cc6d181b100160c146c3400b807e048c7028d1b00161ee405980851bf9012626684cb0c6606e41b8853080873aec39f401f9a12134426784cd0996010c00f8d871c0a0fc409184331b72346c6fa818f075e1c34398832c8087010c6f18d0903560fc46dc401f8086378c6848305003e37ca021cd090ef500fe684803f1b0e03d407980ed1c02378c3bd8d56807f012402784d1099a00fc70080f101ee355c6f1811704da09cc13a8d6d1b72063c38692771a12048c7028d1b00d253343438df4807f04ac6ab8049008600fc26884cf022e048c7028d6d1a36037c03486b70da65334205c4331be9102603483f38246346a098c06d025f045c6b6412b8092013c26884cd01d604ac098812f1ada37cc69e806d07e636e40c786e529790fce68483f184f60a041d143e3a8ae01c21ecc5a30b4a327a1e8cd430fda13920f9c2c903e50f2e96a8882878f145c28343c58b7a15fa1e0d4ff01ea03b493a43bf8b4251121ddc069018216ea1d9c60305c20a546d543a785c2075416396a8873303cc36c43978982048c1e043858c3a2b7a141d59b050607740754303860607da1bfc5251c7d0dd66dd8cda86c32f44a8c8cee867b31744fc432f8a32146c60b41e18c0e17fc0f0431f811e0072124c0c9163e1874584860304922cb418f8b210cc21074593832f0d5e2cac9eb88131022276c94887bb04ba261cba28b23163a1454b9f91f716350c7e0648249165a50d45958aed092e2c2458f861d238247e49958b1d0ad615f458d918910221eecba28515164e079429284eb16460c7c30a833d236d09260648b09052a180c58f8361164247041248b1d2ede2c6c2478d1325e22c8c2928b2684930d8459080c916120a543018b1f23822c74bb7848f2e6a344c410881f103a1f0c39b880d06ea092459543758a2a032458482950c062c9c292962716465cc411c4361964e0d841a28a7486c32c7c24580c90d122c2414a86030c622c9c35a96c5274a207c28a85250e6e2c8c6ee816f1a9e0b0c1334345847a09e2064cb290192) (q (ReplayFast.packedGroup 6 0x20eb3494b30d7a205c9eb8a6c80bf299c4ce805f14d217fc4ff82952a71017e5b58b13116222bc5a582c90c0e0a543ea861d0eb21ff4211831106265d148c280c3036e0dc41f4824280330064056800900361abc3588a130c5a57ac16e95e9049228543678a16803302b400d8a130d621abc056801b001257a41248a15142e27c4041967d2c4213aa004c6b10d5e02b400d84ad096a1a7434c801900be125c50b8a0b03c2121c31682db0252283407592d10012281a02fc49b092e058456b80f90c5a0b6c02f8dc915da021cabc804d0332091c057829f02d5021e24d84eb0107285450b8a1314160794504405f828e125c56b849b0c5a021c02f85f90672020a043c4450a71020e98994310a15017e02f81708033006405686af092e4afc24d869d00361ac46d0808302720b6c005408381f2121c041808d13a227fc0ea8086811b17fcbc888131022202c3e187bb24c202344fc89f52bba27da046c5852e9e17fc14a83f52c46073c2ad81d5139e1e044df408394ce05a44e985850105006605686af092e4afc34c849b0d3a12d42568487003618b43588da105b604a400580eb0272078400c8009811e0234146828904b2002209cca4514a229b45348a3713aa280c30e841d0b4a0e340ea858904a2180c38b40198032293c521867b1449006624b84870272050c8c48a41108a211ca8f80191026351c51f414382724624969881113f20be439b92888273288c4f98c552f2101be0388ae480371ac400d806f01f20bdc68e8987015a04e4533815905ee1b1c3169783093e59ec0b283fd02f6059c2cf818f030613ac0a18bf2831f2cf40a18b6283070b2420e974f03b20b7c2a9859322de1224b3b417b96a63034ba7859315c90596533849f2cf615cc3169783098211340b28cd119462d4c63f8c0d1bce5d3c664859125ce31320b2ca6705ee05945f98b3d2e9e164cb3b416594ce17fc0b2816798021c745a54165871a187420e848908e61e9c3ca87bb088e18e407196cb08c504e600d806f01f2056417b86c7093e59ec2cf862d2f061abc68e8987015a30a467c8c9719b22dac16f8cbd0692050c244911f07fa0d64260401b80de03e40ac82f70d8e127cb3d859f0c5a5e0c35786b11a3a261c056801b005e13041fe86f9027205940a184eb179233f4b348b6682cb2edc5ab8cdd2cd2304209ccba119362d04b348bf6803703e40ac82f70d8e127cb3d859f0c5a5e0c2c2802f09820ff40b285ff02ce146c00d85c10fca1eecb1182fd061604e4167900082cf17fca98858509d65d3c54041658b0a059c0bd816509d60d5c5b2417b96aa303c0f081f282cf16145fa8b3f05be4d640b441658286300c1ab8b4c82870e341a484890f5251c200dc585003501be0ac82f7093e1abc056806f029d02b6ad380ac82730a3c161830b072102b6056828f01d60e6a057c0af1c4502b605684b528de046cad440afa592011c5778d85030502b6056816528de02b60bd80af0272127c25884ad015e0bac05680af05d6049c0a140ad848e07240758203015a0e547de8d1902cd06361c18381098105ee0579373027304e41cd416788921512057c6b1292a095c6868167093e05ec05792e526e105ee35891f102ce1a6412b862d292a0bac277817b03c606341468273026257b20c6c49f0c5a03ac143417b8d620bac0b382570c5a52540b8c1390519059ea378165823e56a20a1c24703920e444d38fd28277189c28841318c965362097c32506b904ae28a843b09cd04563c6882123d903de165800b2de902660e7866501ee2afc5578acd0b3602642a140f7839e19940ea81d117ca03245fa859b013103b62b8857a81d303e41aa40e789a65cca072ca57052a17fc9eb88110f76588c52a80e514ba205c3af88130f861614426884f0c62039c4f2823b2cce54b418b836f0a5e0314a7f8a3d0c3a35f2073c1a12b3603ac78c40e58b0a17fc2d181c10c325dec1718a0f0e52279206fc2ff1fd5036629288dc81ab04fc937406380c617aa068c859052a20e2065c5651a2d031e8d980a28167159c538409b93ae272c24589c881330e3c1e240878b260fd2042c58f1799020e0ea83f480d3188420e9323101619e42a685532619019e1c9811480a708ecb50404f85b62bb4006404d8a2655dc28640498cc621d2023c2190601011611d829080830564612403f86c60592018c7b504b900ae3318e028047008c0b3401f8b523a7200ec5ad1c89005e50c8a5d13ae1bc4502400d801a00ac00f8f6301be007400b80312201005e00b910d003e3d8c219911101ce10c46d8853d221100c600681231d3201a488a801d003e3d8c06f80310da61b1407e8467222e005c88684b3001900c600f8f630322533200ec6eb0dea007c7b180df002e443400681231d3201a488a80fd08ce12cc88b4017801a007c7b1803f1f42005c05980d7019603440088eed1d32007488880f106da00c41e483d322124c4c88080410dd61bbc93b86e30786021c11a94a6808300fc7d0801d2222007c7b180f1273900c600f8f6301e208ba00bc017003b00342579115003e3d8c01f8fa101be003488b846702460eec74c4017a2220db400f8f6301e200fc7d08031222a005c74c8027075a0304a6986d70db61e6c3658793034a103400e845308ae1104297910906f2446201fc117001900ae08b8fa0802f) (ReplayFast.packedGroup 6 0x2e460795f5043e11dc5fa8c0301c31884247801481731c2405c80788187006c3598a67015a030cb708ae68187006c3598a67015a5a4455780c304a20b146a788830c120b84ab68abf00a2168c1c493b70a860bcc02a861302862b6c1948af88187006c3598a9a816f05dc8ca960f03e9006e05b80c31532186406180b70012006c070813115065a6c40e872d103e1eec5568d4f2e8a59d412b862f15b2184cab6917b2a3a17d455e856d01f210949048ae5018e22d2098c2b91559038606180b71116222400d8d4f110605d454c40b78036353c0618619016e0b8445b8821103e209494886910f761d7c44180510c0256542928dad281e500caba84e10766108c120836d02f213ec53982e1116e2084948888320820c94aba844d0a4a0ecc300881f0f760a8430c85f901fa565c54b40b7816e006c93480e1016e006c6a780c3110618042d18619151604dc14a82ff01b1038605b801b1a9e030c4418dad01c204da05bc01b1a9e030c4419595137e0ae44e1401b81860b0c33e81610012006c0a0886d10d60b8445b88250ebe207c3ca882123ce04c40ac867f0c321acc33680552dc22a44549848b083a059c5398ead1b2e21f457a8311016e0a5c1e083eb089e111a0b3c8b7103e1e54412875f15221864245841d125220843e1869105e6059c0b5940f062a220c5258a970a3613a4aed87d70b920d1c2c3870482d70a5c147886d10d608cc120830f1ffa118c5f88ff5093a18cc35d8a8f0eca09dc2424167891621b443588b7104a1d7c40f879510421a4430c8da914760c4c4418241047e292c1e08a97068e13a200dc2e10c32006a0b0c0c302c20b64556416182620b0c16c81378186186454582950c0604dcba28dab274a200c3fd82dd05c6121c348917f0492059c27581dd02c1059e27c81619546488c5524137818614940a9888304020b8c09b41538a2a146c0b8413f8a2a146c18d413185b2030c0984137916e207c3dd8619052a180cba28a3b0a2a08ec6ee8255049104c64e08141138503f6441852513820ecc4e140e1916e20943af881f0f76208434892910c3218042c18525281e500caba84232e8a1384119824106da05e41918bbb09f62a5a061c13f02620584061896301c216bc09b8b1281c304c40b080c312c604fc733861923e620748cd8aff162601b6163861923e620748cd82a904a64cd40708aff1042479c9dd83ef0ff6075c211871b0aba08dc9c587ff1d4601b414b80b702ae1bf437f92810d8a1c1c9cc80fd074e36f4b12858f02fa07d209fc13102c2030c12496ab16fd03be05280ee82670bcc2de80a72b4a054c25e813f0265030e09881610186059c179815902d62dfc170922d10422074348919b266a03e4ad28ba9173a1f5c1d385152e2e47dc03c416b8186059c0988161052a0b44a0a816b05c21b320b5c603052a0bcc60b816b0a2a37740b781c32f3a47b440f873704cd05ae30182950b521864ba28d130ff646cc8bf8c0d000e30020b3c13102c218646728167245a0a541688603103e207439b87bb23365d1457f85152e5e0cba061c13102c2030c0438a1282cf021c5bf40c381862f145bf862f22da06840ee9313173a374c1d38c1500f1030e14a8603018613ac9e281dd0a2a2fccbce85ad1a25030e30182950c320b841fc834d07ee1c040ed9345018603d41b8851502e653fc9e28998826305840b3967102625a444f441318c325aac1bb82d9178a18bc0c4825702d604c414282e913fd05ae317850d0aea48244ff416782c21accb3896911b1a18640b384f50fba5aacb8b416794ae50644ff416182ce353c16c81671a9e162411e85a30c3205ac45b82b31042145428d8161027a07540b8c4e7049105ae0b386110b2e162411e85a30c320b7417082e3049205ac2758a4b278a27c428a877282d7186428d95db0fca1f8490987bb22fe5d14b6389f1090e13e45ba81e716ed059e2c4823d0b46186400486b302e205ac0b3823d0b461864aca86010a4a03640b2821d051e36dc1244171ace25a440b88dbb2b2a27620b8c9fb2d5627920b5c589047a168c30c80090d6605c40b3c16b052a0b4430196ab288a28ec170816682e3168c6dd852512fa08743f08b7922fe4aac5bb416b96f602e46a04167825609220b2cdbb0a4a08744f841618b120b0c172414385061d2208ac48d022904b6ae9812c82731acc2b78cde8253489434740eb8586353c07382d1176205a42928bb281cf2b947388ae681a3002435a40af85aa382a056c0af14da02b453789d301a2285438480b9144903460578a6d13a608f40568a6f0b46197c6c6807714b2293c0688a25071205a4168871103a259c44f540d1815e1d0453640af815e02b493540af82d202bc06882d9001a0b444e940d1815e02b45378309142a4b5452c957b13a502be0578a6d015a29bc50a8937148502be5368585015a29bc2d18607015e293c52184170916519416b89d2815f015cbcd82c31486105c7138a34815b00243f3828a811b011c00840878012020e53582e1026e27fa02fc2510c061fca00dcb03045a2a6200cd6552a61002600495e900361abc358801900be020c4ec89ed27ae181c40887370f760edc4f089eb106a0a54151962305ba1cbc4f3408380be0b7c11d85a7010605a450182c90b0a17fc0f68045016a38fc3ac87e301a220ec0ae829901cd))))) (q (q (q (ReplayFast.packedGroup 6 0x27630980230012016c01e801b0b2e353c161809d153e162411e8baf0c3a01dc5e58a4b1632169c16f813d0eb902762cb803d2dc2184c02d802300360024b34809d15d62a245258adf15fa187420e84cd0a3600aa04ec05b004609446a782c30b1208f40ea92a702de377428a814d047a162439c87370e761c7c3e1875b100a172418b863708de5ddc1b6861d24fd016e01e8159004e008c00d80091566015411e8b85052a180c6dd8c1d1a9e049c03d809d00b605bc6ee85150b921f9439b87bb2c1a053204ec3fd08d6127426040778a360efa01ec0270036002401e8a1880b70b4413387390e3e1f0c6da855b23dd00f6011801b00121acc4eb95bb140a162411e8ddf2ad24a9c52e89ef02de59ac19b816d00b6294c01e810080b7008c004801b13ae08f42c48a05254e05bc35995bb1bbe29746ee85150c06291c30e841d288a155c01540278046006c00482d922f61604ab68d8d00ee009c11c8a9f052a0ae43008b0326d62a242d3838501b1009e0138bd1052a0b4415c936b048e41bca358360804f3a3c15c8247004e2c645dc8bc30b4e0744330838909961494ad04027847a0b446dd800b2116372c6678b610712169c0e88dc523160eb412f4023803600243598a6700462c1411e82d91b1a45ec0b48cf30aca570c67f82b90c5e091cba695188047006c35980090c2601545338c2f0046353c6798b0502d255ecae182dd1d52050c67f40238d66299c05682c30d66006c0048c2f00aa299cb708cdf0046327424e8159160a05a4260823d0b12075412883fd081e31ac1c480270b42169c67f81dd16dd009e61786630b8e1f8c8cd96a7055e0b74b6c8ea880471acc53385a5079219fc161801b001230bc331861308c20e3466182b7160a05a40ea830d19e60bc43a794211d52292c67f84cd0fd65684a0e8c6a8037032405c809d07921acc00d8a6700b6162411e802700460b0c2d1810305c6092409088210e3e1e1c3e191ef12fa589c23b8515025657d49e282f10bf6303c2b0816f091a07d446a97e107bd04869118c028207242448380c51bb647f2062c23d0b46208441287c30ebe47bc4be831506220dbc06281b92c7d032600d86b3018702b453340b985b2008a04ec02305b202e4359801b14ce009c5fa80ad00361acc0138a672ba6127410f8be5181e04cc07c809d180502e6359801b14ce016c01380230586091c05682d917ea087c60780b90916300a05cc0ad0b1208f42d18bf50492127417181d12ece375c410871f23ce138c0a581fa80b7009c01186b300360b64557402780461acc00d8a6705c2009c02d80c301720482061c10300361acc0618e2314ce008c013805b0cfe19940e785610d362b3406483930afe2b6c2db892f15f1032600d86b30186388c08180230cfe073c34d8a67004e016c7078abf159a158411d823305c219f42d180ad019247f4410877d0f0e1f0c32783ab048a123c56d410380361acc0618e2314ce08cc011802700b60b8433f867d05862b9c0568131157e161c1c4942f039e03248fe88210efa1e1c3e1813709ea040c0dd96e282072afc1c485a3159a383c24683dd0206193a09bcabf0b0e168cb2c8af88263006c3598a67004602b40618e23004e016c33e95d3159a0e3419a8055067e47dc6e48adb005255dc497819d15f1032630f966315f1030e359801b14ce008c013805b0186032405c82e1024347f440e919b115205a2064c2e10b46155406487e1283a170a061c6b30036299c011802700b60b8416180c3019345fc05c91fc81872afc2c38891111e0b842d187570fc20c5418885c30133171c079815d09a5016e170867f0586168c0ea83ef0e12069c17893bb0e361f84493874f0115009e17080230cfe0b0c359801b14ce168c02d809903aa0aec10e83ef0e12069c9dd80270e36249c62c831506224aec293852901e602f43a1409980361acc448888f00b6299c02882e100460b0c2ae85a3017247f41598821103a209428a8cf123ce1f0c8cd875f278a171c18a8311150a03140798ad5055a3904a7d887c80b7026417080230cfe1acc00d8a67047a388c4418ae7017247f4410805b047a2b6c3488acd091e5d5457c85b722da068431783e71a8e4c4c6e98121041902e63108ada81331acc00d8a67013208f4441801b0d66299c11e801b0d66008c16182e102d218241288d488133006c3598a6700460b0c056805105c219fc2d180b901320e841c493b70a86032407c81590185032604e8ada81870bccad28adb159a383c070409991062244447805105c20a8416185a30186073c04c8543091a06d43e185c32cb233c2061c2e10b464eec346942f062a0c443f0838d02ba03cc2e185c70a4e177205cc2e10b46075415d821d07de1c240d393bb285e009c3f0892718b20c54188838d23de149c29480bd1cd5008e359801b14ce168c6a78051018608f405c802305c2075410e83ef0e120b1c9dd942f0fc20c54188838d2c3a47ba011c6b30036299c05680c324d208f46a78665183205a416895c309d618bc0988be50b36554406482f3048e5464a1991df030a061cb03806100450326ba582471cea0322098c6b30036299c05680c324d2353c60c81692b8613ac16880b9047a168c32f83890e22074402a861301920bcc0a140b980361acc53380ad24d21acc00d8a67018608f40568d4f00a2) (ReplayFast.packedGroup 6 0x202c9b9872922fe043404b924b1492122c51e401b82ee4a4438f935f1a86145400d404780ca1d9a01ec4cd0b52138a01dc65f22fe4ce4368401ba78a092200bc2d1047a0c5a007c00f0036005c00897410fce072200bc00f00364fb2009c1c90021003e007801b00aa496409284c6801f184c02a801b0d0215b42b286832562003c0288461024a130c01d801707ca12a475f8012802f006c02a8683024a130c16c86810ada159495883fd001e00f40238233048e3afcaab94b7093a0f840de955d04620b7402d8581015a1aac064801680b7299c0418146808f006c01e800f25621a042b2856d0d060b640928055098600ec09383fd00a2118402d84a900f20b740a2807f14ce0184023824c80c32f445818cef291a30aa023ca67090e18649b68011103e1eec22a8ead008e0a548c290e121de14f4030407f8022115418c828b280633b203cc01b0d024ac4341812500aa130c00785650ada00ec26e405b893a027c26e82fb032a032a01dd491292a47c420c91d9093a0f9411582c10021003e00d80550076003c263403b8036049492c400f803600ec03c800f04960f2a007c07907fa003c028805b0712006c8bc858100aa496433084cb0c1201fc043862700520c9419381251a6613ac38784df0b42121c3df87c70f6a47ec8bf877f0fca47b41da85c503d22aca043c07f00f2006c8bc803b007a15b42b2970325ea0e0404492fb019e0c9c8d7802680ff003c30484cb003645e4ab78055007a182c2c0856d0ad649641618051054209440928127023e1c3c0439291013a0a3ca3582630e6602e497a85150702022426f92fb019e0c940cf807f005a10e205cc6610c2e34d4368805d083a12746758a46813b516c32c944d0051021e39c8263051e18a4a2d4079801e006c02a803d24b20b0c0288079160633bc193809d185632fc30b8029083a04ba03cc00f0036496401e807907960c9c0928c170e1e32ac170967f190e127452b4079801e006c92c82c300f2021c314809d82ee1824b8192f5051e14544928266810f0c9c5564079801e006c02a80510cc20b84128878b15b2107424586210ee21d3440f8c951151003e00d805b22f216042b292590586015401e860b00a20c9c092870f098e121c0078b7f2dbe2f4454c82e103aa132c9ad89ff093a2e72007c4870586003c54f823d002200ee01d97bb25b9003e1fe85a300f208f44418a8b15220b840da841d0c425b143e1881f0b82003c3ca808680f30ff400880150c2e33da02dd56f00f2016c5cb4079813a006cab7803d24b20c9c0928079049a2b0c5f4820d02ee14fc0c0409d803655bc02a803d0c16496462b820d002218a467b81252e79016eab7807880a70b84171824880a3006c92e803d00a2014c05c805b14a6292427e809d0c3203641168bb281b3059407e40b98172049465640b98172006c02a84c68173014c0288a53007a014402980d914920ff427e80b900b60274a01896b12d205d45d9405b80b6303a05cc01b2ade03640298051007a039c6268ae5181a015405c40e79396168c1fe8345047a47bc00887e1296e45fc1f781972ec503661fe805300a200f400d820b064e160406c8ccf1772337c1ba8aea81b30b6439582dd001a03ac52780c915ca0b445d940c98b46245c2e04061a1b60ebc749405d80c2017420c40878f222a5a029c01b24b2047c48f4051803611e40289691182600f4667801b02b22bac5dc81770a7e336c11e818080a35a4400d847900a6168c01e805101922ecc664896b12d205d2029c08705c200f4064861923e6207c40e87bb2336014c06c8bb117662a4c292821c81b31864318974515fe039a064c03d003611e4170801b013a1ebc161956f003601e4480856502b20b8402a870f2e7a121c24e83fd01722b945698ac7036a5e8c0af8ae281730b843848cc90f162eca04ec16914ce332cabd8ae6810f00f402840778a2a05c2028c05300a2016e5bc8c09181a36ec553405180a2014e00d847880a3006c5bc8c09181a303c013860b12022a9c2b2856d2b8608f4275801108be4f140d082f30a3a08c201ec01b25a900ae1238aef0021009e1248023848e056a00dc0090036008c013803d1856184c3318087197e1874b708b0319b61074028859717a20a5430182512ce62db45258cfb099a00ac36885150e66081c2764051803600f40048027004630ac0438cbf2dc2336c20e8b03058e18743318cef099618045e8829504a24cfa01ec02300a20a54004805b0cc600f400d86b300aa184cb708a9f0272075404e8bc30996149403b85a700a656841928389071a2e5cae78ba280ef2f0c2658b1905e6050c03b8bca813b00f400d80230012016c0288295153e0754b7081390c26198c2cb809d01722c645258bcb099a01da05cc2c703aa162433185a705be0f44272816f0fc6469cb538389172d02762cb85150a3613b4a6292ec80a3008c004805b0cc600f400d80510bfa173c2e986010c065b845e18a9f1772165c0ea82c70e462c645258bcb0a3601de2d095a107120e345cb812d17450146011800900b600f400d86b300aa184cb70809d00a2187456f823d1962377c5d7405180a202e4064807715bd0326028807715d6220c20e84cb0a4a00aa03bd669047a377cb4f807719d22d8416e81428173014454f8bc3047a036403b85a70b4a2f2c58c81dd1745)) (q (ReplayFast.packedGroup 6 0x30420b8c00f194d05b60078cd282d7003c5e74167801e285a0b2c00f14c505860078c9082bf003c534414d801e2d020a5c00f16e1051e0078cb6828b003c6624143801e30c20a0c00f1a0104f60078cbc8277003c64b4139801e2daa09bc00f193d04ce0078c6c8263003c683412f801e2c1a095c00f185104960078c828243003c670411f801e336208cc00f19f1045e00782da8217003c5eb4109801e280a081c00f175904060078bb681fb003c54e40f5801e2f22078c00f187503ae0078c6481cf003c59a40e5801e289a06fc00f18a103760078b9481b3003c5f340cf801e2b02066c00f150d032e0078ae88193003c56e40c1801e2b3a05ec00f13a902760078ab08123003c57d408d801e2c02032c00f14b5016e0078b5e8087003c645403f801e2f0201cc00f19cd007e00f811f0085007e0048043001e1914326931923821094334863f0bca192cb0584d72626023402b8aed0c6203e408b811d012218f41998331053a09a41358487096200e409d8a2f1d42000c00f80cd00ca18ec01f805b21e900fe01f922b01ea03c47904065a112423c81490851e7606cc084401f84d604ec01c824f051e0374119800f013a01942ad854d003e175c1fa8902813b02e404e8a048173003c538409d8152275a032c00f15da35cc27591ed104220943e1875f062201946728dd9141102460858046811b071498a863f0bc902261b783711a41021e128865d103e20743f9880d0a9d020e00188850a32146c4c040798c0e0b8c1a0404f801e013a039c247002501ae123808c80cb0b84503402b8fce00aa030c561054d016ea21830701bd01568959023060e0042028c03d1105012e08380438ece09640804033808600f40288033001e0182019c00f007a010c161805100960b8c2d191f306ee2084019871f03f2016a025c043058600f4025823d0b4617643108055180a0aec9e1807480ab00f4100834501a218a4344804b048e0b8c11e8c770a7616d43e5882100aa5d62030c2c31952565400189a30cb6016e02582e3047a16242d191f305663a8c3ff88210a52149c079871f0f8607ec73791ee80a300f465480430586197c2d1823d0996014441082e323fa18840078cb7007a012c38482e30cbe168c11e84cb00860b0c028882123fa1884bac800f04020d143448c0501a2091c63b853b00ab5e6c5d68187016605dc174902a80a3074438f87ef03f5010e007803d0086012e0e882e3099616242d1865f0096599c3f187e1231645fc392975907ae5d5a025c1d105c6132c2c485a30cbe012c4109759079a0f548c587270ad1012e0e891e72ee20f3cbab4043808600f417185a318ee18848f988210e3e55fc5d040438402091c01e8ca905c608f42c485a30096010c28a92a3044a0aca021d3d50085012e0c491df06ee5464112404385c6196c8f988210e3e55fc5e4403d8b1200f400780550e12010c60d805105720b8c0e8834501a2012c4be96270a2a322c02d8ce72d320e2402b8ccc80b737ac0c48227195d012e007803d00aa1c240218c1b00a2074417185890b46197c3f187e122fe47f42ea805723160e24666404380aa1c2401e823d0b460b5402182e3009647bc46187e309022034032805705722d42025c5a307fa0ffc03982b917de283c2518bfd0f3e3022021c00f007a0b5400680d10c62015411e85a30086173430f86212f2202d4a2f8d052846204c20380f303721c7c07d895328fd010e16a823d0b12168c0c591f3262e208440e882500961c7c3e1880d0ebe074c8f7874706220c541d6815d01e60a6c02181f480ab003c01e823d0b12018410e8bc70fc6203402a805100ca0ae40354055847a16240308bc70fc245fc10e800f00aa016cb4d4061801e08f42d1851500c20b8c0e8807918ea0aec1f782c72776262c4c6871b0fc2350c73c831123de01fe0d880bd01e6594203cc00f0a2a018401e8055183649a452d40558d12080412381d105c600f411e85890b46197c16a800b2102422c02a806517be0bec409880b2bea1f4c8bf8c0908ca5d9a02ac03d05aa0b8c9348057109e213452480c500a90186007803d00c22d7c6718073849201ae93489e480c3003c01e82b9278a01840288bdf00ca202c8bf817123da121c50794252ba649346044065a7ae2dea030c00f0b4631d417081d507de0b1c9dd898d19ce48b438d87e10231014660d82b916bd00f60078051007a0b0c2d1898b131a03148f9805b8c4232ba028c03d05c6003c16d8a5b213e2d7a025c5ff0b9e173411e85890b46197c8f982b31042209438f87c30fa61d7c8c88db523de01ac1d28311062a03040d98398807b19b416d804b058627ec039860701ca202c056917f00a217ac01e828f28460b740488a4900ab5b1451e403d809627ec1618073101645fc01e89e52ec228f2028c5a3047a0b0c02589fb0c0e02d41fe8073102e1d7c405917f0cda039405682db04ae015401e834513ca190c34f976702aa121c260403d858608f4028804b13f601cc409871f2322202c8bf86910cda039405685a30c0e02d416d82570b120b9c9b987292756043452a8189149200f48f684ff000e1d8202ac5e70cd60a3c3f486470446005a025c66d05b6041492482e926e6078c1a2804b01a1014600782db03a2073c02a8051248e279202ac00f039e491c52d4051839e491c16189fb00e6) (q (ReplayFast.packedGroup 6 0x30e10d80bc817f0344008409b817a5aac08440578b5a16442478057228901e61299144806300c4004822c80630bd4009400b822e002a00fc097003a02e40cf801f01ca161c1ff80e1047a02f200fc01d0172067c1158097021200c491188210d22007c0b281e72eaa14548fb8064803f488c4109291103e116c30786210cbe189c8e3806500f2145400f865702ea0a3c20e838d041e2efc414877101f2073c0b3824f057e044c9e282c305ba07bc0944079a6be02f2018c1090742067c310865f0396030c30197351042207c94886910f861eecb72816500f201942c185251b1e5db401896fd178e13841b48451083e100c0d7877880f30424301861523ee469c2cc833f282e4c6c28a853502c602f421483350be617b42f884e5033a062a00ec0970b4a026c0c8801d04ce01e493686211042207c40e87c30f76203405f80c301fe09a40e6826c84d316148a289fb1bee270207fc5ff0b0a185497891f70b320cfca0b84a90a2a14d407f96d2817f471c12993d7255e27ea03cc4f513ee02fc505807904c1099e243932b0dd900760c8809b0b0a025c1338a3f04de28f428b801d04d109be2c291f70a2a00744fb91a51391099e0c8809b012e488c40e880d04de47dc28a81e704cd09be0c8809724462074406826904db27ec8d2888284d3094c957426793fa46944e741918322291c04d80970b4a099c52e861523ee166419f941704d214d4135c31f00f509a604b92f114a60e34523841d23ee14542548879067e29941a48797122a11341fe839684cf18141338a652eaa1f3440682532f21099e50289d72ae61ca44f741919432281404d8585012e1694a0488130322294c1c6826713ad06462c2940925e2297469d89d68137026c20980970b4a0642133c11701ed064650286072a62275a04dc191012e488c410881d101a1f0c2d2826707fe47bc04d4267a7ae27ca0c8c0970b4a04d41ff89f70c0e54c44e4409784d2090c51c826b05c6277c394809714625b6c12b819104a628cc515861b146a1d9c43c826684d709a41218a390322094c5198a2b0c425a2c30389f484d306445198269147200243f3834504b909a650489f5032224dc5154267832227d4303858528ca0b5c4e3426382aa005a130c9e10e5228fa12ec21b04a6197412e8b0304c2034454f860727ae204440591bd04ce1cdcb7082130c5207c456f8ab3083a52cc1288a8904c657cc179828f2bfe2bf2133c25d1606098454f93d710221cdc303821b2dc2084c068845b0c1e094c32e824f0bf20c94131828f16fa145456f8785083a57cc4418d8915f9098612e821b0632097e84f804e84bb08bc10d4259a55e220a12ac817104a467a10dc09b13ae086c0688243009d086e10d89c50136275c1298009001a090c264421b9392026c4eb825504a6120410d89d31a1e274459289c68437026c4eb82531392095400485ff2e3a086c4e3409b8136272c4e4825304b1026e4e0809b138a272449b94051385026e4e4862104a6164404d8425235227044e384270c0e1dda04dc9c90d12272c04d848100d10966310848b13a216142d194650c0e270205fc2e1017d095601582550ea600244df802313a10956252802b801200aa129c25305a60b544e0425384060b0c93440578586015a10ac00904290936004821a8497188c1e34221a34a204c408880b0e3e1cdc8de8221284107ae34887c309f6576c0c482331a6102fe3ea881d059a4e7c3d1919e805f0bbc009c0090fce0024ba08013017e00bc52640bf8486004c00491b903d6057c4f48a5f1466290450985b1091202fc4ff4245949a120451140bf859a181c12880be8027091c009402f8012125c35386a90bda5c6a009c009005e472c0048012848718b4004920501a601ce004807284730344145406b81a201aa11ac3890902205468540d997c6090c503804b17ba04d411a8be90c4203645b986070b46161411c424381b208d45f48be50c3217fc1218bdd0b46161409a8239891608e2121cbe5140e090c10f8bd8848704d406c85ff046a2fa430c85a30b0a123c11cce1728c908d61178a06846300248e5422f80125d0206bc0d727d5007e32b801f0ca1084e5dc821315d508860ea859305a60c0c130421382420b4c117880b237a084c6098251044203e452981d5022e204c38f8cdb047a464404092168427084c0f88a52842704841698cdb15d608f466f80d104260d1466a81df248e1ca20bbc17705a60754a10896f04c108be8d28120845b07a413c422183aa0b1c157400f801e0882059c00f016508ae00792bc844f003c1ec4225801e1352010c00f0041088e0078a1a843b003c4b9420d801e5bb2105c00f0aed0826007927a840f003c3a24205801e3682101c00f15d907fe00787f883f3003c27841f5801e16720f9c00f2b0d07be00795de83d3003c96441e5801e4ada0edc00f0cb5075e00792b883a7003c91041cb801e217a0e2c00f10b9070e0078944837f003c47440d1801e03420dec00f128506ee00788ba836f003c67a41b1801e22f20d6c00f125506a60078b56834f003c5b341a5801e2c5a0cfc00f148906660078b4e832f003c5fb4193801e31da0c8c00f146d063e0078ba08317003c4f64187801e31a20c2c00f1935060e0078a6c8303003c616417d801e30120bdc00f121d05e6007890c82eb003c5284173801e) (ReplayFast.packedGroup 6 0x103c24080d8800b116c017804702b2015c24e806d0982103c0158253009a32fc0028c67101612041c49261237a342c07c8bd1296657dc5b6404d88b600bc0ac8057093a01b4260840f00560134047813518de12045a582ab00cf03e4afb404d85c201b4129802b0916013202bc047001a00ac230806d193201f4639825305c2013603491f509022074406897b00ad011e117802f801a025c1268a4100da094c535800d012e00ac230841d09161884034824525d6274452b8605010a4abc2d78811101627a43ca8080801b00344e8800d008e121c24f806708b601b4026825303e200bc615404d83e20132033c06d03c2299c0389735103a20341298118808f00340ac80470986116c26283fd00da0784033807184ba01b2033ca67008e130c226800d00560e34036848d0b5a5cd430c90231042207c3c387bb07b6085c72e86391afa00d40dc8365111253fa023c04701a207c400689d0808f0034026804680af015c036404d805601b48dd804d103a203402bcabd04a6019c12c404d8b5a00ac955975b05c23002023c009185601b4068845b04a600be002880b24c2204c1e4802b08c201b465f807d251e015c265858b1bca00bc5b64005805601b4957800500ad00be1e4802b08c201f465f838d00da4984947947100ae319c2c58605255e0ccc4089579241a33ea006c02b071a0f240368593008e0254038800d001203445358b6d00f2183c22d880b03e230ac74f8cfb0c4e16dc0d0916d241e0132006c071008e0034039802e80f300ac0369381255e01ea017c9e9005e29aa039c0d3213e2db2006c095022e0032038c09500e201b4015848d0b5a46ec63a807280e300ac24685ad00e2299c04a806d0b2607c40368a411b2627fa039c06d18022f8c3108067010a305a038c06d0b2601e2023c1d10b6200ac1c6806d00e201cc02382532dd61eac075404780e201cc1e4802b08c2011c03e85b100da0e34310859305c65a042e7865280e7011c100824726d602fc03981f1185501ee240805680e701b42c983570055011e1008247008e08dc05f40718402091c036802b071a0f242308a4103921224038807314d501c62c986890c4212a46eb865280df01b4083935480af319c0338cee808f116c118402b808e015c036825319462ecc303806f101600ac6068105149901be037806c80af011c651806d04a6015c40592af1992019c62685910cea181c5d94057a2fe00ac606824326e601c466d402ba2fe00ac66d862124465a6c1708a4d18fe2d4c916807a808f01b402b8253014601b45d581350b224704a6d94ed023a31cc243839f073a32fc02385ad228a299a051d6e100da109407c811d197e028c1aa810d1801015eb70811d00ae29ac0368a13126e27fa02bc06d04a629ac12b876714ce0a84063842500da4cdc0868a23268e4dccb0d80572d6a2cf208ec62d0012125ca82411980da19d46d2810780ce4d1a075c13500ce32aa071cb4b03ba31ca04ac25300d9023e37d806c810345fc310806d23ea00ec8f682dd049e200452f407b83ba3342038c6212d362d4a009c2dd0025019e97591a723ee071c0bf806d00ce299c2ff851502de038422c83810a6a01ec08e81270102048c9ff84c7031a2ffc04a859300e2204c405871f0d2245fc0fe81d51802121c004808e812b01b45ff8095155903868d391f7038e09aa03ece9b01c5019e19d806701c23a6c03e834b2b71038eadb8c9881c301b412980e1234e47dc0e3816301c6491c4e840e381c2469c8fb881900ce471c28a806d01c62ea45d98bc5173a0e3426687d70b5627fc3e681052b4637a458940e380da164c03686070676471c8fb851501c61f3440e807d0696023c65f91ed1965023e036808f1932356c647408f8fae488c67d407da3ee01f4047807a81c7181ca2a40e1a38e47dc28a806d17fe03842758b7f18022ab45f987d70c0e0f8a070c067238e47dc28a91a702de01b432e80950b2607540708ba917662f145ce84cd0b561f5c1c6917481c3164c8d3816f0c0e09446a8409580da2a6457b8acb15b2181c1288265247e1f5a046d373045901b604a806d035e04c2036c0e3023e0384095806d01f204f41708b690119038e036810702bd03860af810500d9025603680f9027a04ec0708131091e0254696811e812b0254086806c81c3090c04ac13b00da03e409e812b02be025408f8489071a51c4361882301c208bc09840e18c4216b41708692812b041c036c06d0262004c17b815e80db01b409e80950916047c10f815e812b04f4310809502be0bcc174813902565e2440e919b296605aa046d3350119025603680e1027a18840af849d02b2053cad2809302725a6c2d7882123ce15a4046406d81c204f4310813b0b5a123c0af86931042207c3c3879500da04e408c82f301d60f7c04981590292067407188cf023d01b609d81cd025603842d6813d091e188434982011042479c04681e90ad202540ec86210d2620748cd97870bbe1fdc16388250ebe207c3ca8e79025224a403681570356108414941cd82be0ba49b98139011a044c11240e18d120b8407040eb870e0e340758bab023d046609e8343069245b408c419d893206720d7c98702bd0676083814e81c303849b9812a8147028c8d4979f14d503fe104824905c6050a070c13105c604e2007c00f058a036205cc0310171)))) (q (q (ReplayFast.packedGroup 6 0x56406c803f001e007e07495a4801f003c06c803f026a188420e8b87156a181c12891a50076202a007c2f3001e45b409a9313083a18848b683430b5a488c158881f089a1e542fc8800801f0e34b7080d9007e1a240268631000604d4310841d24460014410881d104a015c2c2801f041e1f0c396875f171e0454007892f054a0114006404d8b5a036401f81e104a604d4310841d2446519402b8593151900fe00380cf026a5b8406f848b007e036417082c7009a039c17980dd022e59fc87b849d01e1013601f80d9026a122c31081ad0f7a208440e88250e3e1f0c8cd875f0116001201fc1350c42095c00396e105d2427c93480df01ce037416180cf09165aac3fb818703125a149d5403381a208b2010c2332d25007e46888c7037e0ad4476401d82060d2407a401badc2001a00cc22f000d005e07a8517007d004e0278e1f068900362d19561062a0c4404c82b2801303440274007800a001c0048243001a28149eb88110f76181c00b8a6f01a2004a00bc00904860034502800727ae205c3af88130f861c7c43188650b0a094c0268e1f022627bc16e80c31a2a599cb9992a91cfe01fc0fd4013ab76588c532872906310036009800d0b460024121800704ae1d9c00e801728be030a00bc0070c0a181c4fd833d13f24bac15a89f28027002400382530026005c17180190c0e2024310861f04c1006600b82e30012387c4ec40178026001c129874b2eb2181c41d8839018a030a009c0090026005c003858504a6181c9eb968b008e204c40b86210f861d7c423884504c2599c8b3973306de02aa009c01300120b8c03480070c0e121c2d193730572006c003811b0032030a00dc45b0019005e004824300b20cf2009c515001a00241718069278a27f419e851700c618344fd400d8b460024003858504a602b40e097470c3245141718069027e001c2c280ad001a205c3af88110f76121c0688295230a11342618155002e030a004c007003e27c49eb880b22fe20443dd8009142a006cba281532d3659f40098a188037007c30e8a0a8013116c003801f13e24f5c40b875f101645fc40987c30b0a094c0048a1900360b8cbb396672e66121cac4401b803e002450c8629000e27c49eb880b22fe092400d8a0f0c1a14cc27591ed090e030c2d193d7102e1d7c40987c30c0e25f4a98851507fa195c260828f04c5006e003801f13e24f5c40987c304a6030ca25801b09d5002600487e7049201840ad401f81860a8400f8009009d007e00f8007000a338c53280210b6a0a8402780d10c4e19dc4f78a05000e338c9eb8d3b0a662972010c007000a338c0c8401f800a001c64084cd09ea0754129865d115608f450293d70442570c409816f14ba1c7c8d391910fde28a2003c0b9000e168c0024007800e00c400f8004800f016c07c961b0172001c0c186190062016c07c80330d1620740cf8175083a0424301806502ce157c128820500410196068808c80b7016c03280b902ce20748cd82e1266a030a032c19f00b601940028821017a05943e18691000e060cb7281ff0b12025c272818b05ce16f40f5406581721ca40c580070136060a02dc0b9000e060c30c805b02ce01948f6868b02ca16bc394818a80cb02e40cf9223012e00c4bcd80b280b702e40cf9223012e016c05c80072ed6060a02dc031238202ca010c19f017200c407c802105521af44129619012e00cc05c800726da060a019c48708f602ca010c2e10171001e002803100b205d40cf80b9000e03941c48005041e5b1407c802102ce1c2406140218212072c0e280b902260b7405e80210189001e018800700ca0014975801e800f016c0b380c309b602e40cf8175000e0594394818b00660012003c00710421f0ca25800480b7067c05c8621006202cc170868f103a466c08480b915fe030a02cd1c1003d01360828243140a181c0868a5301f2387c4f7804d00b228a42a3872080b3090c50292eb13ae55cc52e404d8486007a01ec24300b200f402640598486052c066803d03320ba40028589047a0d14068811103525b1441081a50e3e1f0c168897d0a2a491c0e7856d03ee4aec0b7954b00b500f600285a30b0a094c02c8b0d00d629ec10c860727ae517c40985150e3e491c0e7856d03ee4aec0b7954b00790166174810503c6016412980050b0a168c310806f28ca01b42458a7c80df181c5888b0f0f3e3724585406d800a0d14068862102b2094c2c285a32a6251941fe869480d3090c4f7824300d227bc24589e080d3278c4f0848f2f36025a033c25b004900de077803680c3035c9f580db098d015e303808680470804011405584a602d2023c253245d01162ef8060805f0b7c022402b84a607d2006c25329610016002802f213e091c0ac82e900da011c129800d005607c40378a6701a201ac24580552d6a127459e4047800a011c017909f009b07c4123936b017d00160268047000a03440368a670bfe00bc0ac802b00ae127439e8069197e319c20e872100ce0c62034c0d1005e056402b849d0e7a299c03685ff001a00ac034808f026a0b8463784812462038c659406980da299c2ff802b09165cec55e82e118964db2026c047000a03440368a670bfe00bc0ac800d005630ac5f98c012e76127439e8be2800b01b4017804702b20034015800518562fcc600849d08b6122c12984c100d2) (ReplayFast.packedGroup 6 0x9425883fd01a2183c0ac800f0b0e08bc0088001044e009c1bd85f90872425420d800b03b61a2c00a82f31042207c11996d70f0e1f0c01685c1033656cc1148093236e0f740fc80171052010a013c60f02b25d4c20c80a105e603b4b6b81512b6600b426b402582b208bc0088001044e131c26183fd00ba121c013829f004a0decba982f309b900962fc8024804f003c2c380010c524bd428a909f0b82002c3f081db2815009684a804e8023009401380d108b60042013c25f004b0004117801f029605340d2803d01fe066401f967f0199007e0008027042a007c0188025005d00c616f823b0b4e076c1068821103a209438f91e70f86466c3af963d2966022c07e4027842a007c1508001004e063c0158193016204da013c215003e009c017c2a10011009e10a801f05be076433185a70002012c012802310421f0cada8c2100a2471c007402585be076433182a10b4e07cc005810b0fbe00ec3a795b5036d008e0e99252803f08040008013032e08040008013028603fc0be922302f605e404e82030189004e00081f1006500060118253004e5e44405917f00020854b7080130426488c56982532f22204c3e1871f2522169411e953128be589c1fe8515001e47dc028837f016e07c40b440138046041412980272f22202c8bf800100265d6c9b9801e8027097400980d10046041412980272f22204c3e180010b4a116c0ac825d2a62517cb1383fd0a2a003c26091f7090e009401b9094804b000401385a52a62100c20082532f22204c38f80fb28be08f41c688110f2a08542c2865d007a091c8be8e7f2ee236042ea81b313260f04658402384a6009cbc888130e3e4a4400085a507920854027811701a2116c0ac8023005e0e34012825d047a03dca9883fd08d602dc01d8c1c804b000412980272f22202c8bf88130f8616942c291bb2ac60dccbad800f0c2e187c16e80532daa0ccc275941f004900be12980272f22202c8bf8001042a5b84109922317f6338c5694023809e034410a802700025b84017821300462de2017c2532f22202c40987c30b4a19741c6802f001e00ec018804507da5dc4a2f944b00ed011612e83731515009e00082150c0a181c01381e1005e00c4020c00f00770cec070403180a22f0a017c5a507fe12048dd80af153d009e30382152dc2084c0f0802703e22de2013c6070047338c5494001adc2085400082130b46094c2c28027004600bcbc888130f86427c1798bed05c2393c02381cf0f0231f2017c6071731008e00f8b990c0e008a013c1592dc2085400082130b0a1274010801f004e173430391fd104207843e18b0f08b65954b3340278046007e00f80528047094cbc888170ebe204c3e185a30b0a4c5c3a5862109222d1438c823b2cce5ccc37e8ecf062100860538041093a0bcc01181dd0afa54ec937804f22ee027c01884b701a217e46b04001800200840138253042a1614ae9800f090219e4405838902b2197401195f703ba073c07c9523046a32e2013c0210002085432e802710262044405871f0e6e46f45d1860704ba427c5fc804f18f209440bb80d1083a57cc64685331925009e9eb8ba280470bcc24e803a8043008c000804501f2168c12982f3005e127406a80310042009a017c04d19c62dd48d28b49005d01365518355091600ba022c0230002056412995f7005e188424588090c0e2dd46718a8e805f2b146718bea8047427c000c001007a008c0268000804f0ff420788c30902003a000c21504a601140008b432b16091c02d4001800200bc0688026805f011402a80018476169c129858503b207b416f802f0e4e1d643f1815d2c7a084418a85c70b8602ec079836f02ae53fc37e80010db9015611d85a702b208545fc845b093a2e14260860707fa0152022c2530b0a014c0e0823900b20114613805707fa2d7455188f511e62fac06296c4808b016412996e100a6091c022805b825a003c2408117211501662d1823b047a29e4096800f0f3e29ea02bc5a30b0a599c02a87e10b9a5ada022c03f0b46094c2c28e4f1142228c59c8b3b0c425e3c0da8255008a1f0c3af800c807f00f4124403baad60354018c195013d002e018800b0b4e052c11385a102820774003400b8062001c01d814b0286003c01f81f3001500fe0ec96e10242161c271874f2966042a01dc007001e00c4b7081210712050c2c3810b04a207cc01d80f9028a00fc09b81dd02821334202812e807f0e2400c84891a8a4b34a38403b85e65b8409081590cc6161cad28145026e0ffc00c84891a8a10543f0803f0076050201fd3c50a2a171411e812e80771fac0ea812e80330d0c1a4916d0281003e01d800f003204ca01dc00500ae034401f803b01b1015e00c800f00262b0a026c1f101a100fe09a800f003200145cb9153101646f4a598b3710220944303803f0c1e116c00396e118a6197420e95f306a6318201fc019001e31ac5cb8ac304a20a540544011a2da55e4307920e801f001400780070022003c01dc1f1000d0046068909f048e004200fc2e30079006e08281e32ab2568c0ef84ed0cce15942b58067021e02943fa87c080233874008400f826a001400780d9007e16141298c27126e2c2a007c0d9007e003c00d8135091624dc5c5400f800e003cb7080d9007e007c61a831d1571007e179815901b2007c01f400f85e6)) (q (ReplayFast.packedGroup 5 0xe34008892f0121000e00b80010006004c0cb4003adc2005c00081250032127c09b822703264aac412875f103a466c41087c30c42063c0e181bd04a20b14170800d055208742b0800280335b8400b800100360a8410a8019003a063c09b814d005609440e983a8803b000400b801b042a5b840108561071a040400e82128043006c15082150002006407f80172dc2007c00881a5036206ec0d4814b034e0944162975b0c3e208441287c30ebe003449781988033000400b801b042a5b8400c8101042600740ea80ca803b0b84b70812511521af441280228033000400b801b042a5b8400c818f026e0b84001856111521af441280272eb1000e0008017000610740c94003842a000400b813705c20a84015818f04a200440b0861f276a1574331882900be010c0c2803b08b6000a00cc001002e006c10a822702b25b841c680110032034422d84c100060ff401d81e5004e007417081db2ac61e24410881d01265bd48cd80fd19ae4dd200ec141028a092c0db4019803608540ac96e1002e00042618027089a116c1ac914f003a082c1a680190289006e00d8013a13e004a00dd6e1002e00040cb8173071a08bc008814309d612348f688210d2205f43eb94292dca07e41ff80410301005e0108159093a006c0078587002e261c10f81d7000200942d1802908b613041fe802d2cce1f8c3f0917f2d361754024918b03a2004c04e402d893a056400d8025001e000401f8709019900a60008032804b0004009800a802f005c01281592bed00962ac85530ac2261c10f8001004a003c1c4838b044606a4080821305c6004c0b982c504a2559c2ed868d075201d4079879d246d00960ac849d0037103c39e8e7701a1005e08280090002348c08280f90ab2087c007800b071205cc080881b0c4205c200ac0d104bd000e008802501a218c4001860f02b25b84007822f00020d6c0138017005a145400a8137028a0504005820707fe0d24176801b2236403c18390aa802b183c008835b000208bc013802d011214542c38227003e076c3458821103e20943be87870f861e543af802f002a47bc120823f01820f6c1ee8035003a0eac4d083250bf200a484a8657051e0324bd1816d09d60f0417082c5062500be11780110002089c01381db0d1620943af881f0f2a20843e1802d0a2a101c1ff85bf038605840c981250a3e145cb7983c100860eb401782ed057a006c0938e64805f063c0e1819700560b84128800c805b089c01681db0d1620843e186b904ee0302016c137028a05041ff8914802f000411796e1004e009406881590962005c325894905e60c82013c1d3026e05142448212802f) (q (ReplayFast.packedGroup 3 0x3c01d80088027000400b80190016006c00182e1093e089c243925f10421f0c0098dd8801b000400b80190016006cb70800305c2127c113848724be20748cd800d002b15841c688a90201003600081e50032002c0ed8017093e089c243801b05c2497c40f882100065b84b7a80fd001a00e40a38829083a05b2006c2e124be0b14128882103ca5bd40ed88250ebe1f0c348974901920b840f3892f01060032005c01b00065b8400c849f002e00040858213028a0e3420e80110282002c0db81a3025d002e00c849f0002005c00196e104260e3400f814b00360a84005803b0029004e00196e1002e000411e80cb0192) (ReplayFast.packedGroup 1 0x5000e005c00096e10032121c24f82270006006c00582e124be20748cd80150022006c150800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34612 : (runProg 6 (evenMask 217) (s34612,get4 s34612 0) p34612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s34612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7459,(R u1 Z4 1)⟩,⟨Z1129,(R (R Z4949 u15 15) u90 90),Z1129,Z1129⟩,⟨Z2036,(R (R Z5555 u107 107) u120 120),Z2036,Z2036⟩,⟨(R u57 Z2948 57),Z6549,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z228,(R Z4165 u86 86),Z7643,Z228⟩,⟨(R u91 Z1387 91),(R Z5068 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z5729,Z2356,Z2356⟩,⟨(R Z3205 u110 110),Z6823,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4400,(R Z7747 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),(R (R Z5188 u86 86) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2644,Z5868,Z2644,Z2644⟩,⟨Z3471,Z7024,Z3471,Z3471⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R Z4677 u120 120),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u68 Z1863 68),(R Z5337 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z6301,Z2753,Z2753⟩,⟨Z3680,Z7296,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R Z7484 u110 110),(R u65 Z30 65)⟩,⟨Z1169,(R Z4997 u15 15),Z1169,Z1169⟩,⟨(R u57 Z2100 57),Z5578,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),Z6622,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z315,Z4209,(R Z7659 u64 64),Z315⟩,⟨Z1447,(R Z5103 u86 86),Z1447,Z1447⟩,⟨Z2441,(R Z5790 u107 107),Z2441,Z2441⟩,⟨Z3257,(R Z6862 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z686 78),(R Z4497 u120 120),Z7780,(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),Z5227,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z5998,Z2674,Z2674⟩,⟨Z3533,Z7192,Z3533,Z3533⟩⟩,⟨⟨(R u91 Z961 91),Z4701,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R Z5371 u90 90),Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z6358,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3732,(R Z7361 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4076 u15 15),Z7528,(R u4 Z148 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z5025 u15 15) u107 107) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,(R Z5675 u107 107),Z2198,Z2198⟩,⟨Z3088,Z6678,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R Z7687 u64 64),(R u4 Z347 4)⟩,⟨Z1499,(R Z5136 u86 86),Z1499,Z1499⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z5814 u107 107),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3335,(R Z6916 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4544,Z7821,Z748⟩,⟨(R Z1761 u66 66),Z5266,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2713 u120 120),Z6070,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3583,Z7231,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),(R Z5406 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2880 u64 64),Z6442,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3776,Z7425,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4116 u15 15),Z7615,(R u68 Z173 68)⟩,⟨Z1310,(R Z5048 u15 15),Z1310,Z1310⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6753,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4301 u90 90),(R Z7717 u64 64),(R u1 Z404 1)⟩,⟨(R u32 Z1557 32),(R Z5166 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,Z5837,Z2582,Z2582⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z4616 u107 107),(R (R Z7845 u64 64) u110 110),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5302,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6214,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3620,Z7254,Z3620,Z3620⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4928 u15 15) u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2008,Z5527,Z2008,Z2008⟩,⟨(R u57 Z2929 57),(R Z6492 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3826,Z7442,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7465,(R u1 Z8 1)⟩,⟨Z1146,(R Z4968 u15 15),Z1146,Z1146⟩,⟨(R Z2052 u48 48),Z5560,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),Z6557,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4173 u86 86) u120 120),Z7647,(R Z253 u14 14)⟩,⟨(R u91 Z1391 91),(R Z5072 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z5740,Z2412,Z2412⟩,⟨Z3211,Z6829,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),Z4411,(R Z7753 u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1617 32),(R Z5194 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2659,Z5914,Z2659,Z2659⟩,⟨Z3495,(R Z7030 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4684,Z917,Z917⟩,⟨(R u53 Z1879 53),(R (R Z5354 u90 90) u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6310,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3686,Z7332,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3930,Z7502,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,(R Z5001 u15 15),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5582 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6638 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z328,Z4229,(R Z7666 u64 64),Z328⟩,⟨Z1469,(R Z5109 u86 86),Z1469,Z1469⟩,⟨(R Z2453 u107 107),(R Z5802 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3261,(R Z6883 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4505,(R (R Z7793 u64 64) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1735,Z5232,Z1735,Z1735⟩,⟨Z2679,(R Z6014 u110 110),Z2679,Z2679⟩,⟨Z3539,(R Z7198 u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R (R (R Z5386 u90 90) u107 107) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6374,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3738,(R Z7387 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4088 u15 15) u107 107),(R Z7551 u64 64),(R u4 Z152 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5030 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2214,(R Z5679 u107 107),Z2214,Z2214⟩,⟨Z3095,(R Z6694 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z361 68),(R Z4268 u90 90),Z7695,(R u68 Z361 68)⟩,⟨(R u32 Z1504 32),(R Z5142 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2507,(R Z5824 u120 120),Z2507,Z2507⟩,⟨Z3352,Z6935,Z3352,Z3352⟩⟩,⟨⟨Z752,Z4549,(R Z7827 u110 110),Z752⟩,⟨Z1782,(R Z5280 u107 107),Z1782,Z1782⟩,⟨(R Z2717 u120 120),(R Z6086 u110 110),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4912 u15 15) u86 86) u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z5410 u90 90),Z1977,Z1977⟩,⟨(R Z2884 u64 64),Z6454,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3783,(R Z7430 u110 110),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4124 u86 86),(R Z7626 u64 64),(R u1 Z180 1)⟩,⟨(R u91 Z1368 91),(R (R Z5052 u15 15) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2304,Z5705,Z2304,Z2304⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6785,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4307 u90 90),(R Z7722 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1591 91),(R Z5170 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2601,Z5856,Z2601,Z2601⟩,⟨Z3422,Z6993,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4633 u120 120),(R (R Z7851 u64 64) u110 110),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z5307 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z6238,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3637,Z7273,Z3637,Z3637⟩⟩,⟨⟨Z1079,(R (R Z4933 u15 15) u120 120),Z1079,Z1079⟩,⟨Z2016,Z5531,Z2016,Z2016⟩,⟨(R u121 Z2934 121),Z6510,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3830,Z7447,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R Z7470 u110 110),(R u1 Z14 1)⟩,⟨Z1153,(R Z4974 u15 15),Z1153,Z1153⟩,⟨(R u112 Z2061 112),Z5564,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2977 121),(R Z6565 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),(R Z4179 u86 86),(R Z7651 u64 64),(R (R Z277 u66 66) u86 86)⟩,⟨(R u32 Z1405 32),(R (R (R Z5079 u86 86) u90 90) u107 107),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5745,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3235 u64 64),Z6837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z641,Z4416,(R Z7762 u64 64),Z641⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5202 u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2663,Z5970,Z2663,Z2663⟩,⟨Z3503,(R Z7035 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z942 u27 27),Z4689,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z5359 u90 90) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z6326,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3692,Z7340,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3966,Z7510,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,(R Z5007 u15 15),Z1181,Z1181⟩,⟨(R u106 Z2176 106),Z5586,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,(R Z6650 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z333,(R Z4239 u120 120),(R Z7674 u110 110),Z333⟩,⟨Z1473,(R Z5113 u86 86),Z1473,Z1473⟩,⟨(R u112 Z2488 112),(R Z5806 u107 107),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u112 Z3296 112),Z6906,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z737,Z4512,Z7801,Z737⟩,⟨(R u106 Z1740 106),(R Z5254 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2690,Z6034,Z2690,Z2690⟩,⟨Z3559,Z7204,Z3559,Z3559⟩⟩,⟨⟨(R u4 Z984 4),Z4721,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1944,(R Z5391 u90 90),Z1944,Z1944⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3743,Z7405,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4100 u15 15),(R Z7566 u64 64),(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),(R Z5034 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,Z5685,Z2252,Z2252⟩,⟨Z3099,(R Z6706 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z371 68),(R Z4283 u90 90),(R Z7701 u110 110),(R u68 Z371 68)⟩,⟨(R u32 Z1511 32),(R Z5147 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5828 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z6944,Z3359,Z3359⟩⟩,⟨⟨Z756,(R Z4597 u107 107),(R Z7832 u64 64),Z756⟩,⟨Z1803,Z5286,Z1803,Z1803⟩,⟨(R u53 Z2723 53),Z6174,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3595,Z7243,Z3595,Z3595⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,(R (R Z5414 u90 90) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z6470,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3789,Z7434,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4136 u86 86),Z7634,(R u65 Z206 65)⟩,⟨(R u91 Z1374 91),(R Z5056 u15 15),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2320,(R Z5720 u107 107),Z2320,Z2320⟩,⟨Z3178,Z6791,Z3178,Z3178⟩⟩,⟨⟨(R u4 Z555 4),Z4376,(R Z7732 u64 64),(R u4 Z555 4)⟩,⟨Z1595,(R Z5180 u86 86),Z1595,Z1595⟩,⟨Z2610,Z5860,Z2610,Z2610⟩,⟨Z3430,(R Z7015 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z871,Z4640,Z871,Z871⟩,⟨(R u4 Z1838 4),Z5312,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6262,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3644,Z7278,Z3644,Z3644⟩⟩,⟨⟨Z1090,(R (R Z4938 u15 15) u90 90),Z1090,Z1090⟩,⟨Z2024,Z5537,Z2024,Z2024⟩,⟨(R u121 Z2939 121),(R Z6530 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3835,Z7451,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,Z7476,(R u65 Z24 65)⟩,⟨Z1160,(R Z4978 u15 15),Z1160,Z1160⟩,⟨(R Z2079 u120 120),Z5574,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3000 57),Z6606,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4185 u86 86),Z7655,(R Z303 u15 15)⟩,⟨(R u32 Z1413 32),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2431 112),(R Z5749 u120 120),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3245,(R Z6847 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z680 78),(R Z4477 u107 107),(R Z7768 u64 64),(R u78 Z680 78)⟩,⟨Z1659,(R Z5207 u90 90),Z1659,Z1659⟩,⟨Z2668,Z5986,Z2668,Z2668⟩,⟨Z3524,Z7188,Z3524,Z3524⟩⟩,⟨⟨(R u91 Z952 91),(R Z4695 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1911 117),(R Z5365 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z6342,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3725,(R Z7352 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4057 u15 15) u90 90),Z7516,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1186,(R Z5011 u15 15),Z1186,Z1186⟩,⟨(R (R u106 Z2183 106) u110 110),Z5660,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3075 u64 64),Z6662,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R Z7681 u64 64),(R u4 Z340 4)⟩,⟨Z1495,(R Z5130 u86 86),Z1495,Z1495⟩,⟨(R u112 Z2498 112),(R Z5810 u107 107),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3318,Z6912,Z3318,Z3318⟩⟩,⟨⟨Z744,Z4532,(R Z7817 u64 64),Z744⟩,⟨(R u106 Z1749 106),(R Z5259 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,Z6054,Z2700,Z2700⟩,⟨Z3568,Z7227,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z990 4),Z4728,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,(R Z5396 u90 90),Z1954,Z1954⟩,⟨(R u117 Z2846 117),Z6409,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3754,Z7421,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4109 u15 15),(R Z7577 u64 64),(R u68 Z162 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5044 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5695,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3103,Z6725,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z378 68),(R Z4293 u90 90),Z7710,(R u68 Z378 68)⟩,⟨(R u78 Z1536 78),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5833 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z4608 u107 107) u120 120),(R (R Z7839 u64 64) u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨(R Z1816 u107 107),Z5298,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2728 53),Z6194,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3615,Z7250,Z3615,Z3615⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4921 u15 15) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,Z5521,Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z6482,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3803,Z7438,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4153 u86 86) u107 107),(R Z7639 u110 110),(R u65 Z214 65)⟩,⟨(R u91 Z1379 91),(R Z5062 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2344 u110 110),(R Z5724 u107 107),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3182 u64 64),(R Z6805 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z599,(R Z4388 u107 107),(R Z7740 u64 64),Z599⟩,⟨Z1599,(R Z5184 u86 86),Z1599,Z1599⟩,⟨Z2634,(R Z5864 u120 120),Z2634,Z2634⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩,⟨⟨Z885,Z4648,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z5332 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6286,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R (R Z7289 u64 64) u110 110),Z3651,Z3651⟩⟩,⟨⟨Z1099,(R (R Z4944 u15 15) u90 90),Z1099,Z1099⟩,⟨Z2028,Z5541,Z2028,Z2028⟩,⟨(R u121 Z2944 121),Z6541,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3854,Z7455,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7460 u64 64),(R u1 Z5 1)⟩,⟨Z1132,(R (R Z4950 u15 15) u90 90),Z1132,Z1132⟩,⟨Z2040,(R Z5556 u107 107),Z2040,Z2040⟩,⟨(R u57 Z2950 57),Z6550,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4168 u86 86),Z7644,(R Z249 u14 14)⟩,⟨(R u91 Z1388 91),(R (R Z5069 u86 86) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5730,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3207 u110 110),(R Z6825 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4405 u120 120),Z7748,(R u78 Z627 78)⟩,⟨(R u32 Z1611 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2645,(R Z5869 u120 120),Z2645,Z2645⟩,⟨Z3472,Z7025,Z3472,Z3472⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4680 u120 120),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1864 68),(R Z5338 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6302,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3682,Z7297,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7487 u64 64),(R u65 Z33 65)⟩,⟨Z1172,(R (R Z4998 u15 15) u120 120),Z1172,Z1172⟩,⟨(R u57 Z2102 57),Z5579,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z6626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z317,Z4211,Z7661,Z317⟩,⟨Z1455,(R Z5104 u86 86),Z1455,Z1455⟩,⟨Z2442,(R (R Z5792 u107 107) u120 120),Z2442,Z2442⟩,⟨Z3258,Z6872,Z3258,Z3258⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z4500 u120 120),(R Z7781 u64 64),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1706,Z5229,Z1706,Z1706⟩,⟨Z2675,Z6002,Z2675,Z2675⟩,⟨Z3534,Z7194,Z3534,Z3534⟩⟩,⟨⟨Z966,Z4703,Z966,Z966⟩,⟨Z1926,(R Z5372 u90 90),Z1926,Z1926⟩,⟨(R u53 Z2808 53),Z6361,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3733,Z7371,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4080 u15 15),(R Z7530 u64 64),(R u4 Z149 4)⟩,⟨Z1205,(R (R Z5026 u15 15) u107 107),Z1205,Z1205⟩,⟨Z2207,(R (R Z5676 u107 107) u120 120),Z2207,Z2207⟩,⟨Z3090,Z6682,Z3090,Z3090⟩⟩,⟨⟨(R u4 Z351 4),(R Z4257 u90 90),Z7688,(R u4 Z351 4)⟩,⟨Z1500,(R Z5137 u86 86),Z1500,Z1500⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z5815 u107 107),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3337,(R Z6931 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4545,(R Z7822 u64 64),Z749⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R Z2714 u120 120),Z6074,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3585,Z7232,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4907 u15 15) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R Z5407 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),(R Z6446 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3778,Z7426,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4117 u15 15),(R Z7617 u64 64),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R Z1311 u10 10),(R Z5049 u15 15),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2296,(R Z5702 u120 120),Z2296,Z2296⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6779,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,(R Z4303 u90 90),(R Z7719 u110 110),Z493⟩,⟨(R u32 Z1562 32),(R Z5167 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2583,(R Z5853 u120 120),Z2583,Z2583⟩,⟨Z3386,(R Z6981 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R Z4617 u107 107),(R Z7848 u64 64),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R Z5303 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R Z6218 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3632,(R Z7256 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4929 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,(R Z5528 u120 120),Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6493,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3827,(R Z7443 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,Z7466,(R u1 Z11 1)⟩,⟨Z1150,(R (R Z4970 u15 15) u107 107),Z1150,Z1150⟩,⟨(R Z2055 u48 48),Z5561,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2973 121),Z6558,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4175 u86 86) u120 120),(R Z7648 u110 110),(R Z254 u14 14)⟩,⟨(R u91 Z1392 91),(R (R Z5074 u86 86) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2413,Z5741,Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z6830,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4412,Z7756,(R u78 Z634 78)⟩,⟨(R u32 Z1618 32),(R Z5196 u90 90),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2660,Z5954,Z2660,Z2660⟩,⟨Z3498,(R Z7031 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R Z938 u27 27),Z4685,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1881 53),(R Z5355 u90 90),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),Z6314,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3689,Z7334,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3938 u107 107),Z7503,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R (R Z5003 u15 15) u107 107),Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R Z5583 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z6641,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z329,Z4233,Z7667,Z329⟩,⟨Z1470,(R Z5110 u86 86),Z1470,Z1470⟩,⟨(R u112 Z2485 112),(R (R Z5803 u107 107) u120 120),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3263,Z6902,Z3263,Z3263⟩⟩,⟨⟨Z732,Z4507,(R Z7795 u64 64),Z732⟩,⟨(R Z1736 u42 42),Z5233,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2680,Z6018,Z2680,Z2680⟩,⟨Z3540,Z7199,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z978 4),(R Z4713 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1938,(R (R Z5387 u90 90) u107 107),Z1938,Z1938⟩,⟨(R u53 Z2818 53),Z6378,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3739,(R Z7396 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4092 u15 15),Z7555,(R u4 Z153 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5031 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2215,Z5682,Z2215,Z2215⟩,⟨Z3096,(R (R Z6698 u64 64) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z365 68),(R Z4272 u90 90),(R Z7696 u64 64),(R u68 Z365 68)⟩,⟨Z1505,(R (R Z5144 u86 86) u120 120),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5825,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z6938,Z3353,Z3353⟩⟩,⟨⟨Z753,Z4552,(R (R Z7829 u64 64) u110 110),Z753⟩,⟨Z1787,(R (R Z5281 u107 107) u120 120),Z1787,Z1787⟩,⟨(R Z2718 u120 120),Z6094,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4913 u15 15) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,(R Z5411 u90 90),Z1978,Z1978⟩,⟨(R Z2885 u64 64),Z6455,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3784,Z7431,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4125 u86 86) u90 90),(R Z7627 u110 110),(R u1 Z182 1)⟩,⟨(R u91 Z1369 91),(R (R Z5053 u15 15) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2316,Z5706,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6787,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u107 107),(R Z4308 u90 90),Z7724,(R (R (R Z541 u73 73) u76 76) u107 107)⟩,⟨(R u91 Z1592 91),(R Z5171 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,(R Z5857 u120 120),Z2607,Z2607⟩,⟨Z3424,Z6995,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z854 65),(R Z4635 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R Z5308 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6250,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3639,Z7275,Z3639,Z3639⟩⟩,⟨⟨Z1081,(R Z4934 u15 15),Z1081,Z1081⟩,⟨Z2018,(R Z5533 u107 107),Z2018,Z2018⟩,⟨(R u121 Z2936 121),Z6514,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3831,Z7448,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,Z7471,(R u1 Z15 1)⟩,⟨Z1154,(R (R Z4975 u15 15) u120 120),Z1154,Z1154⟩,⟨(R u112 Z2065 112),Z5565,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6567 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z281,(R Z4180 u86 86),Z7652,Z281⟩,⟨(R u32 Z1406 32),(R (R Z5080 u86 86) u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z5746,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3237,(R Z6838 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z645,Z4420,(R Z7763 u110 110),Z645⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5204 u90 90) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2665,Z5974,Z2665,Z2665⟩,⟨Z3505,(R Z7036 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z943 u27 27),Z4691,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1905 117),(R Z5360 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),Z6330,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3696,(R Z7342 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4052 u15 15) u86 86),(R Z7511 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R (R Z5008 u15 15) u120 120),Z1182,Z1182⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5654 u107 107),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3072,Z6654,Z3072,Z3072⟩⟩,⟨⟨Z334,(R Z4240 u120 120),Z7675,Z334⟩,⟨Z1474,(R Z5114 u86 86),Z1474,Z1474⟩,⟨(R u112 Z2489 112),(R (R Z5807 u107 107) u120 120),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u112 Z3302 112),Z6907,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z738,(R Z4520 u107 107),Z7806,Z738⟩,⟨(R u106 Z1743 106),Z5255,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2694,Z6042,Z2694,Z2694⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z986 4),Z4724,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,(R (R Z5393 u90 90) u120 120),Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R Z6398 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3745,Z7409,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4104 u15 15),Z7567,(R u4 Z157 4)⟩,⟨(R u57 Z1253 57),(R Z5035 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5686,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3100,(R Z6710 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u68 Z372 68),(R Z4284 u90 90),Z7702,(R u68 Z372 68)⟩,⟨(R u32 Z1513 32),(R (R Z5157 u86 86) u107 107),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5830,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z6945 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z757,(R Z4599 u107 107),Z7834,Z757⟩,⟨(R Z1813 u107 107),(R Z5288 u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2724 53),Z6178,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,Z7245,Z3596,Z3596⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z4918 u15 15) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1984,(R Z5415 u90 90),Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z6474,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3799,Z7435,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4141 u86 86),Z7635,(R u65 Z207 65)⟩,⟨(R u91 Z1375 91),(R (R Z5057 u86 86) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2321,(R (R Z5721 u107 107) u120 120),Z2321,Z2321⟩,⟨(R Z3179 u64 64),Z6794,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4377,Z7735,(R u4 Z563 4)⟩,⟨(R u91 Z1596 91),(R Z5181 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2611,Z5861,Z2611,Z2611⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩,⟨⟨Z875,Z4641,Z875,Z875⟩,⟨(R u68 Z1848 68),(R Z5328 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6266,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩,⟨⟨Z1093,(R (R Z4940 u15 15) u90 90),Z1093,Z1093⟩,⟨Z2025,(R Z5538 u120 120),Z2025,Z2025⟩,⟨(R u121 Z2940 121),Z6533,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3837,(R Z7452 u64 64),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7477,(R u65 Z26 65)⟩,⟨Z1161,(R Z4991 u15 15),Z1161,Z1161⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z6610,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z304,(R Z4188 u86 86),(R Z7656 u110 110),Z304⟩,⟨(R Z1418 u27 27),(R (R Z5085 u86 86) u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2435 112),Z5750,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3246,Z6848,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z681 78),(R Z4479 u107 107),Z7776,(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5223,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z5989,Z2671,Z2671⟩,⟨Z3527,Z7189,Z3527,Z3527⟩⟩,⟨⟨(R u91 Z954 91),(R Z4696 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),(R Z5367 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6346 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3727,Z7354,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4059 u15 15) u90 90),(R Z7518 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),(R (R Z5021 u15 15) u107 107),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2193,Z5661,Z2193,Z2193⟩,⟨(R Z3077 u64 64),Z6666,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4245,(R Z7682 u110 110),(R u4 Z341 4)⟩,⟨Z1496,(R Z5132 u86 86),Z1496,Z1496⟩,⟨(R u112 Z2499 112),(R (R Z5811 u107 107) u120 120),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3319,(R Z6913 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z745,Z4536,Z7818,Z745⟩,⟨Z1750,Z5260,Z1750,Z1750⟩,⟨Z2701,Z6058,Z2701,Z2701⟩,⟨Z3570,Z7228,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z999 68),Z4729,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z5403 u90 90),Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z6422,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3756,(R Z7422 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4112 u15 15),Z7586,(R u68 Z163 68)⟩,⟨(R u121 Z1279 121),(R Z5045 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5697,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3104,(R Z6730 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z379 68),(R Z4296 u90 90),(R Z7711 u64 64),(R u68 Z379 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5162 u86 86) u107 107),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2560,(R Z5834 u120 120),Z2560,Z2560⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4609 u107 107),Z7840,(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1817 u107 107),(R Z5299 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2729 53),Z6202,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3616,Z7251,Z3616,Z3616⟩⟩,⟨⟨Z1044,(R Z4923 u15 15),Z1044,Z1044⟩,⟨Z1998,(R Z5523 u107 107),Z1998,Z1998⟩,⟨(R u57 Z2926 57),Z6486,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3806,Z7439,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4156 u86 86) u107 107),Z7640,(R u65 Z218 65)⟩,⟨(R u91 Z1381 91),(R (R Z5064 u86 86) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2345 u110 110),Z5726,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,Z6818,Z3183,Z3183⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4389,Z7742,(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1603 u96 96),(R Z5185 u86 86),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2635,(R Z5865 u120 120),Z2635,Z2635⟩,⟨Z3447,Z7020,Z3447,Z3447⟩⟩,⟨⟨Z887,Z4673,Z887,Z887⟩,⟨(R u68 Z1857 68),(R Z5334 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z6290 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3671,Z7290,Z3671,Z3671⟩⟩,⟨⟨Z1100,(R (R Z4946 u15 15) u90 90),Z1100,Z1100⟩,⟨Z2029,(R Z5551 u107 107),Z2029,Z2029⟩,⟨(R u121 Z2945 121),Z6542,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3858,Z7456,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7462,(R u1 Z6 1)⟩,⟨Z1135,(R (R Z4951 u15 15) u90 90),Z1135,Z1135⟩,⟨Z2042,(R Z5557 u107 107),Z2042,Z2042⟩,⟨(R u57 Z2951 57),(R Z6553 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4169 u86 86),Z7645,(R Z250 u14 14)⟩,⟨(R u91 Z1389 91),(R Z5070 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5738,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3208 u110 110),Z6826,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4408 u120 120),Z7749,(R u78 Z628 78)⟩,⟨(R u32 Z1612 32),(R Z5191 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R Z5870 u120 120),Z2649,Z2649⟩,⟨Z3475,(R Z7026 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z4681,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1871,(R Z5339 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z6306,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3683,Z7299,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3886,(R Z7488 u64 64),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1175,(R Z4999 u15 15),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5580,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3026 121),Z6630,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z321,Z4212,(R Z7663 u110 110),Z321⟩,⟨Z1461,(R (R Z5106 u86 86) u107 107),Z1461,Z1461⟩,⟨Z2443,(R Z5793 u107 107),Z2443,Z2443⟩,⟨Z3259,(R Z6873 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4501,(R Z7786 u64 64),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1712,Z5230,Z1712,Z1712⟩,⟨Z2677,Z6006,Z2677,Z2677⟩,⟨Z3536,Z7196,Z3536,Z3536⟩⟩,⟨⟨Z970,Z4704,Z970,Z970⟩,⟨Z1928,(R (R Z5382 u90 90) u107 107),Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z6362,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3735,Z7375,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4085 u15 15) u107 107),(R Z7542 u110 110),(R u4 Z150 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5027 u15 15) u107 107),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2210,(R Z5677 u107 107),Z2210,Z2210⟩,⟨Z3091,(R Z6686 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z352 4),(R Z4260 u90 90),Z7691,(R u4 Z352 4)⟩,⟨(R u32 Z1501 32),(R (R Z5139 u86 86) u107 107),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z5816 u107 107),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3339,Z6933,Z3339,Z3339⟩⟩,⟨⟨Z750,Z4547,Z7824,Z750⟩,⟨Z1771,(R Z5277 u107 107),Z1771,Z1771⟩,⟨(R Z2715 u120 120),Z6078,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3586,Z7236,Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4909 u15 15) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),(R (R Z5408 u90 90) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2882,Z6450,Z2882,Z2882⟩,⟨Z3780,Z7428,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z175,(R Z4119 u15 15),Z7620,Z175⟩,⟨(R Z1313 u10 10),(R Z5050 u15 15),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2297,(R Z5703 u120 120),Z2297,Z2297⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6781,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4304 u90 90),Z7720,(R (R Z514 u15 15) u27 27)⟩,⟨Z1568,(R (R Z5168 u86 86) u120 120),Z1568,Z1568⟩,⟨Z2585,Z5854,Z2585,Z2585⟩,⟨Z3388,Z6982,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R Z4620 u107 107),(R Z7849 u110 110),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z5304,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6222,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3633,(R Z7261 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4931 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,Z5529,Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z6494,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3828,Z7444,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7467 u64 64),(R u1 Z12 1)⟩,⟨Z1151,(R Z4971 u15 15),Z1151,Z1151⟩,⟨(R Z2056 u48 48),(R Z5562 u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2974 121),Z6561,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4176 u86 86) u120 120),Z7649,(R u78 Z263 78)⟩,⟨(R u91 Z1393 91),(R (R Z5076 u86 86) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z5742,Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z6831,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4413,(R Z7758 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1620 32),(R (R Z5199 u90 90) u107 107),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2661,Z5962,Z2661,Z2661⟩,⟨Z3500,(R (R Z7033 u64 64) u110 110),Z3500,Z3500⟩⟩,⟨⟨Z940,Z4687,Z940,Z940⟩,⟨(R u53 Z1885 53),(R Z5357 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6318,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3690,Z7335,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z3958 u120 120),Z7504,Z88⟩,⟨Z1179,(R Z5004 u15 15),Z1179,Z1179⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5584,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6642,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z330,Z4236,Z7670,Z330⟩,⟨Z1471,(R (R Z5111 u86 86) u120 120),Z1471,Z1471⟩,⟨(R u112 Z2486 112),(R Z5804 u107 107),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3291,Z6904,Z3291,Z3291⟩⟩,⟨⟨Z733,Z4508,(R Z7796 u64 64),Z733⟩,⟨(R Z1737 u42 42),Z5234,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2683,Z6022,Z2683,Z2683⟩,⟨Z3543,Z7200,Z3543,Z3543⟩⟩,⟨⟨(R u4 Z980 4),(R Z4716 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,(R (R Z5388 u90 90) u107 107),Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z6382,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3741,(R Z7397 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4097 u15 15),(R Z7556 u64 64),(R u4 Z154 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5032 u15 15) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2242,(R Z5683 u120 120),Z2242,Z2242⟩,⟨Z3097,Z6702,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4280 u90 90) u107 107),Z7699,(R u68 Z366 68)⟩,⟨Z1507,(R Z5145 u86 86),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5826,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨Z754,(R Z4591 u107 107),Z7830,Z754⟩,⟨Z1788,(R Z5282 u107 107),Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R Z6098 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,Z7241,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4915 u15 15) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1979,(R (R Z5412 u90 90) u120 120),Z1979,Z1979⟩,⟨(R u57 Z2914 57),Z6462,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3786,Z7432,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4127 u86 86) u90 90),(R Z7632 u64 64),(R u1 Z186 1)⟩,⟨(R u91 Z1370 91),(R Z5054 u15 15),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2318,Z5707,Z2318,Z2318⟩,⟨Z3158,(R Z6789 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),(R Z4311 u90 90),(R Z7728 u110 110),(R u4 Z551 4)⟩,⟨Z1593,(R Z5178 u86 86),Z1593,Z1593⟩,⟨Z2608,(R Z5858 u120 120),Z2608,Z2608⟩,⟨Z3425,(R Z7000 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z859,(R Z4636 u120 120),Z859,Z859⟩,⟨(R u4 Z1836 4),(R Z5309 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6253,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,Z7276,Z3641,Z3641⟩⟩,⟨⟨Z1087,(R Z4935 u15 15),Z1087,Z1087⟩,⟨Z2021,Z5534,Z2021,Z2021⟩,⟨(R u121 Z2937 121),(R Z6518 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3832,(R Z7449 u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7472,(R u1 Z16 1)⟩,⟨Z1157,(R Z4976 u15 15),Z1157,Z1157⟩,⟨(R u112 Z2067 112),Z5572,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6568 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z291,(R Z4181 u86 86),Z7653,Z291⟩,⟨(R u32 Z1407 32),(R (R Z5082 u86 86) u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2429 112),(R Z5747 u120 120),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3243,Z6839,Z3243,Z3243⟩⟩,⟨⟨(R Z651 u73 73),Z4469,(R (R Z7765 u64 64) u110 110),(R Z651 u73 73)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5205 u90 90),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2666,Z5978,Z2666,Z2666⟩,⟨Z3506,Z7173,Z3506,Z3506⟩⟩,⟨⟨(R u91 Z948 91),Z4692,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),(R Z5361 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z6334 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3719,Z7344,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4055 u15 15),Z7512,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1183,(R Z5009 u15 15),Z1183,Z1183⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5655,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R Z3073 u64 64),(R Z6658 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4241,Z7676,(R u4 Z335 4)⟩,⟨Z1481,(R Z5127 u86 86),Z1481,Z1481⟩,⟨(R u112 Z2490 112),(R Z5808 u107 107),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R (R Z3312 u96 96) u120 120),Z6910,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z739,Z4524,(R Z7807 u64 64),Z739⟩,⟨Z1744,Z5256,Z1744,Z1744⟩,⟨Z2695,Z6046,Z2695,Z2695⟩,⟨Z3564,Z7224,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z987 4),Z4725,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,(R Z5394 u90 90),Z1947,Z1947⟩,⟨(R u117 Z2844 117),Z6402,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3749,(R Z7410 u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4105 u15 15) u120 120),Z7571,(R u4 Z158 4)⟩,⟨(R Z1256 u27 27),(R Z5042 u15 15),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2266 u42 42),Z5693,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3101,Z6714,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z373 68),(R Z4289 u90 90),(R Z7704 u64 64),(R u68 Z373 68)⟩,⟨(R u32 Z1515 32),(R (R Z5159 u86 86) u107 107),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z6958 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4600 u107 107),(R Z7837 u110 110),Z758⟩,⟨Z1814,Z5289,Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6182,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4919 u15 15) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,(R Z5416 u90 90),Z1986,Z1986⟩,⟨(R u57 Z2920 57),(R Z6478 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3800,Z7436,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4145 u86 86),Z7637,(R u65 Z208 65)⟩,⟨(R u91 Z1377 91),(R Z5059 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2334,(R Z5722 u107 107),Z2334,Z2334⟩,⟨(R Z3180 u64 64),Z6798,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4379,Z7736,(R u4 Z564 4)⟩,⟨(R u91 Z1597 91),(R Z5182 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z5862,Z2613,Z2613⟩,⟨Z3443,Z7017,Z3443,Z3443⟩⟩,⟨⟨Z879,Z4644,Z879,Z879⟩,⟨(R u68 Z1851 68),(R Z5329 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z6270,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3647,Z7281,Z3647,Z3647⟩⟩,⟨⟨Z1097,(R (R Z4941 u15 15) u90 90),Z1097,Z1097⟩,⟨Z2026,Z5539,Z2026,Z2026⟩,⟨(R u121 Z2942 121),Z6537,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3839,Z7453,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R Z7478 u64 64),(R u65 Z27 65)⟩,⟨Z1163,(R (R Z4993 u15 15) u107 107),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z5576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z6614 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4192 u90 90),Z7657,(R Z306 u15 15)⟩,⟨(R u91 Z1429 91),(R (R Z5086 u86 86) u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2436 112),Z5751,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3247,Z6857,Z3247,Z3247⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z4480 u107 107),(R Z7778 u110 110),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u65 Z1689 65),Z5224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,Z5990,Z2672,Z2672⟩,⟨Z3530,Z7190,Z3530,Z3530⟩⟩,⟨⟨Z956,Z4697,Z956,Z956⟩,⟨(R u117 Z1914 117),(R (R Z5369 u90 90) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6350,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3729,Z7356,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4060 u15 15) u90 90),Z7520,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),(R (R Z5023 u15 15) u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,(R Z5672 u107 107),Z2194,Z2194⟩,⟨(R Z3078 u64 64),(R Z6670 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4247,(R (R Z7684 u64 64) u110 110),(R u4 Z345 4)⟩,⟨Z1497,(R (R Z5134 u86 86) u120 120),Z1497,Z1497⟩,⟨(R u112 Z2500 112),(R (R Z5812 u107 107) u120 120),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3331,Z6914,Z3331,Z3331⟩⟩,⟨⟨Z746,(R Z4540 u120 120),(R Z7819 u110 110),Z746⟩,⟨(R u106 Z1752 106),(R Z5264 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2706,Z6061,Z2706,Z2706⟩,⟨Z3581,Z7229,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R (R Z5404 u90 90) u120 120),Z1966,Z1966⟩,⟨(R u117 Z2848 117),Z6426,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3763,Z7423,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4113 u15 15),(R Z7587 u64 64),(R u68 Z169 68)⟩,⟨Z1290,(R Z5046 u15 15),Z1290,Z1290⟩,⟨(R u106 Z2282 106),(R Z5698 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6749,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z384,(R (R Z4297 u90 90) u120 120),Z7713,Z384⟩,⟨Z1553,(R (R Z5163 u86 86) u107 107),Z1553,Z1553⟩,⟨Z2576,Z5835,Z2576,Z2576⟩,⟨Z3382,(R Z6970 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4612 u107 107),(R Z7841 u64 64),(R u1 Z814 1)⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6206,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3617,Z7252,Z3617,Z3617⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4925 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2001,Z5524,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z6487,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3808,(R Z7440 u110 110),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4157 u86 86),Z7641,(R u65 Z219 65)⟩,⟨(R u91 Z1384 91),(R Z5065 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2346 u110 110),Z5727,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3197,Z6820,Z3197,Z3197⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4392,(R Z7744 u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1607 32),(R Z5186 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2636,Z5866,Z2636,Z2636⟩,⟨Z3469,(R Z7021 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z888,Z4675,Z888,Z888⟩,⟨(R u68 Z1860 68),(R Z5335 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6294,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,(R Z7292 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1101,(R (R Z4947 u15 15) u90 90),Z1101,Z1101⟩,⟨Z2030,(R Z5553 u107 107),Z2030,Z2030⟩,⟨Z2946,Z6545,Z2946,Z2946⟩,⟨Z3859,(R Z7457 u110 110),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7464 u110 110),(R u1 Z7 1)⟩,⟨Z1141,(R Z4967 u15 15),Z1141,Z1141⟩,⟨Z2046,(R Z5558 u107 107),Z2046,Z2046⟩,⟨(R u57 Z2953 57),(R Z6554 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z251,(R Z4172 u86 86),Z7646,Z251⟩,⟨(R u91 Z1390 91),(R Z5071 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z5739 u120 120),Z2401,Z2401⟩,⟨(R Z3209 u110 110),(R Z6828 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z629 78),Z4409,Z7751,(R u78 Z629 78)⟩,⟨(R u32 Z1614 32),(R Z5192 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2658,(R Z5871 u120 120),Z2658,Z2658⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z4683,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1874 53),(R Z5352 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z6309,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3684,Z7301,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3910 u90 90),Z7499,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,(R Z5000 u15 15),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5581 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3027 121),Z6634,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z327,(R Z4220 u107 107),Z7665,Z327⟩,⟨Z1464,(R Z5107 u86 86),Z1464,Z1464⟩,⟨Z2447,(R Z5794 u107 107),Z2447,Z2447⟩,⟨Z3260,(R (R Z6880 u64 64) u110 110),Z3260,Z3260⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4503,(R Z7791 u110 110),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1734 u42 42),(R Z5231 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6010,Z2678,Z2678⟩,⟨Z3538,Z7197,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R (R Z5384 u90 90) u107 107),Z1935,Z1935⟩,⟨(R u53 Z2810 53),Z6370,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3737,Z7386,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4087 u15 15) u107 107),(R Z7545 u64 64),(R u4 Z151 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5028 u15 15) u107 107),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2212,(R Z5678 u107 107),Z2212,Z2212⟩,⟨Z3094,(R Z6690 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z353 4),(R Z4267 u90 90),Z7694,(R u4 Z353 4)⟩,⟨(R u32 Z1502 32),(R Z5140 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z5823,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩,⟨⟨Z751,Z4548,(R Z7826 u64 64),Z751⟩,⟨Z1773,(R Z5279 u107 107),Z1773,Z1773⟩,⟨Z2716,Z6082,Z2716,Z2716⟩,⟨Z3587,(R Z7237 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4910 u15 15) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R Z5409 u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2883 u64 64),Z6453,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3782,Z7429,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4120 u15 15),(R Z7622 u64 64),(R u1 Z176 1)⟩,⟨(R Z1314 u10 10),(R (R Z5051 u15 15) u120 120),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2299,(R Z5704 u120 120),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6782,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4305 u90 90),Z7721,(R Z515 u15 15)⟩,⟨(R u91 Z1590 91),(R Z5169 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2599,Z5855,Z2599,Z2599⟩,⟨Z3390,(R Z6991 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R (R Z7850 u64 64) u110 110),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5305,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6234,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3635,Z7272,Z3635,Z3635⟩⟩,⟨⟨Z1078,(R Z4932 u15 15),Z1078,Z1078⟩,⟨Z2014,Z5530,Z2014,Z2014⟩,⟨(R u121 Z2933 121),Z6506,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3829,Z7445,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z7468,(R u1 Z13 1)⟩,⟨Z1152,(R Z4973 u15 15),Z1152,Z1152⟩,⟨(R u112 Z2058 112),Z5563,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6562,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4177 u86 86),Z7650,(R u78 Z269 78)⟩,⟨Z1394,(R (R Z5077 u86 86) u90 90),Z1394,Z1394⟩,⟨Z2418,(R Z5743 u120 120),Z2418,Z2418⟩,⟨(R Z3234 u64 64),Z6833,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z639,Z4415,Z7760,Z639⟩,⟨(R u32 Z1623 32),(R Z5200 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2662,Z5966,Z2662,Z2662⟩,⟨Z3501,Z7034,Z3501,Z3501⟩⟩,⟨⟨(R Z941 u27 27),Z4688,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),(R Z5358 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),Z6322,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3691,Z7337,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3962,Z7509,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,(R Z5006 u15 15),Z1180,Z1180⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5585,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6646,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z332,(R Z4237 u120 120),(R Z7672 u64 64),Z332⟩,⟨Z1472,(R Z5112 u86 86),Z1472,Z1472⟩,⟨(R u112 Z2487 112),(R Z5805 u107 107),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u112 Z3293 112),Z6905,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z736,Z4509,Z7797,Z736⟩,⟨(R Z1738 u42 42),(R Z5249 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,(R Z6026 u64 64),Z2684,Z2684⟩,⟨Z3550,(R Z7201 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z982 4),(R Z4720 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R (R Z5389 u90 90) u107 107),Z1942,Z1942⟩,⟨(R u53 Z2821 53),(R Z6386 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3742,Z7400,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4099 u15 15),(R Z7562 u110 110),(R u4 Z155 4)⟩,⟨Z1235,(R Z5033 u15 15),Z1235,Z1235⟩,⟨Z2250,Z5684,Z2250,Z2250⟩,⟨Z3098,(R Z6705 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z367 68),(R Z4281 u90 90),Z7700,(R u68 Z367 68)⟩,⟨Z1509,(R Z5146 u86 86),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5827,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z6943,Z3357,Z3357⟩⟩,⟨⟨Z755,(R Z4592 u107 107),(R Z7831 u64 64),Z755⟩,⟨Z1789,(R Z5283 u107 107),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6100 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,Z7242,Z3594,Z3594⟩⟩,⟨⟨Z1023,(R (R Z4916 u15 15) u86 86),Z1023,Z1023⟩,⟨Z1981,(R (R Z5413 u90 90) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2916 57),Z6466,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3787,(R Z7433 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4128 u86 86) u90 90),Z7633,(R u65 Z202 65)⟩,⟨(R u91 Z1373 91),(R Z5055 u15 15),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2319,(R Z5719 u107 107),Z2319,Z2319⟩,⟨Z3177,Z6790,Z3177,Z3177⟩⟩,⟨⟨(R u4 Z554 4),(R Z4312 u90 90),(R (R Z7729 u64 64) u110 110),(R u4 Z554 4)⟩,⟨Z1594,(R (R Z5179 u86 86) u120 120),Z1594,Z1594⟩,⟨Z2609,(R Z5859 u120 120),Z2609,Z2609⟩,⟨Z3427,(R Z7008 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z864,Z4637,Z864,Z864⟩,⟨(R u4 Z1837 4),Z5311,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6254,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R Z7277 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1088,(R Z4936 u15 15),Z1088,Z1088⟩,⟨Z2022,Z5536,Z2022,Z2022⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3833,Z7450,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7475 u110 110),(R u1 Z18 1)⟩,⟨Z1158,(R Z4977 u15 15),Z1158,Z1158⟩,⟨(R u112 Z2071 112),(R Z5573 u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨(R Z302 u15 15),(R Z4184 u86 86),Z7654,(R Z302 u15 15)⟩,⟨(R u32 Z1412 32),(R (R Z5083 u86 86) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2430 112),(R Z5748 u120 120),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3244,Z6845,Z3244,Z3244⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4472,(R Z7767 u64 64),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5206 u90 90),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,Z5982,Z2667,Z2667⟩,⟨Z3522,Z7178,Z3522,Z3522⟩⟩,⟨⟨Z950,(R Z4693 u120 120),Z950,Z950⟩,⟨(R u117 Z1909 117),(R Z5362 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6338,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3721,Z7347,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4056 u15 15),Z7514,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1184 32),(R Z5010 u15 15),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5659 u120 120),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3074 u64 64),Z6661,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4243,(R Z7677 u64 64),(R u4 Z339 4)⟩,⟨Z1485,(R (R Z5129 u86 86) u107 107),Z1485,Z1485⟩,⟨(R u112 Z2497 112),(R Z5809 u107 107),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩,⟨⟨Z743,Z4529,(R (R Z7814 u64 64) u110 110),Z743⟩,⟨(R u106 Z1746 106),Z5257,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2696,Z6050,Z2696,Z2696⟩,⟨Z3566,(R Z7226 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z989 4),Z4727,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,(R Z5395 u90 90),Z1949,Z1949⟩,⟨(R u117 Z2845 117),Z6406,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3750,Z7412,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u120 120),Z7576,(R u68 Z160 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5043 u15 15) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5694 u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3102,Z6716,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z377 68),(R Z4292 u90 90),Z7706,(R u68 Z377 68)⟩,⟨Z1518,(R (R Z5160 u86 86) u107 107),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5832 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4604 u107 107),(R Z7838 u110 110),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1815 u107 107),Z5290,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2726 53),Z6193,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3614,(R Z7247 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z4920 u15 15) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1992,(R Z5417 u90 90),Z1992,Z1992⟩,⟨(R u57 Z2921 57),Z6481,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3801,Z7437,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4148 u86 86),Z7638,(R u65 Z212 65)⟩,⟨(R u91 Z1378 91),(R Z5061 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2342 u110 110),(R Z5723 u107 107),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3181 u64 64),Z6803,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4380,Z7738,(R u4 Z566 4)⟩,⟨(R u91 Z1598 91),(R (R Z5183 u86 86) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z5863 u120 120),Z2623,Z2623⟩,⟨Z3445,(R Z7018 u110 110),Z3445,Z3445⟩⟩,⟨⟨Z882,Z4645,Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z5331 u90 90) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6274,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3649,(R Z7287 u110 110),Z3649,Z3649⟩⟩,⟨⟨Z1098,(R (R (R Z4943 u15 15) u90 90) u107 107),Z1098,Z1098⟩,⟨Z2027,Z5540,Z2027,Z2027⟩,⟨(R u121 Z2943 121),Z6538,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3841,Z7454,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7483 u110 110),(R u65 Z29 65)⟩,⟨Z1165,(R Z4996 u15 15),Z1165,Z1165⟩,⟨(R u57 Z2097 57),(R Z5577 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),Z6618,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4200,Z7658,(R Z307 u15 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5087 u86 86) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2437 112),Z5752,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3256,Z6861,Z3256,Z3256⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4489,Z7779,(R u78 (R u74 Z684 74) 78)⟩,⟨(R u65 Z1698 65),(R Z5226 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z5994,Z2673,Z2673⟩,⟨Z3531,Z7191,Z3531,Z3531⟩⟩,⟨⟨(R u91 Z958 91),Z4700,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1917 117),(R Z5370 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z6354,Z2806,Z2806⟩,⟨Z3730,Z7359,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4068 u15 15),Z7523,(R u4 Z145 4)⟩,⟨(R u32 Z1200 32),(R (R Z5024 u15 15) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,(R Z5674 u107 107),Z2196,Z2196⟩,⟨Z3085,(R Z6674 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z346 4),Z4248,(R Z7686 u64 64),(R u4 Z346 4)⟩,⟨Z1498,(R Z5135 u86 86),Z1498,Z1498⟩,⟨(R u112 (R Z2501 u110 110) 112),(R (R Z5813 u107 107) u120 120),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3333,Z6915,Z3333,Z3333⟩⟩,⟨⟨Z747,Z4541,Z7820,Z747⟩,⟨(R u106 Z1755 106),Z5265,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2707,Z6062,Z2707,Z2707⟩,⟨Z3582,Z7230,Z3582,Z3582⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4904 u15 15) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),(R Z5405 u90 90),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2878,Z6430,Z2878,Z2878⟩,⟨Z3775,Z7424,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4115 u15 15),(R Z7596 u64 64),(R u68 Z170 68)⟩,⟨Z1299,(R (R Z5047 u15 15) u120 120),Z1299,Z1299⟩,⟨(R u112 Z2285 112),Z5699,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6752,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4300 u90 90) u120 120),Z7715,(R u1 Z398 1)⟩,⟨(R u32 Z1555 32),(R (R Z5164 u86 86) u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,Z5836,Z2581,Z2581⟩,⟨Z3384,Z6972,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4613 u107 107),(R Z7842 u64 64),(R u1 Z825 1)⟩,⟨(R u4 Z1822 4),Z5301,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2734 53),Z6210,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3619,(R Z7253 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4926 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z5526,Z2003,Z2003⟩,⟨(R u57 Z2928 57),(R Z6490 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3823,Z7441,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z225,(R Z4160 u86 86),(R Z7642 u64 64),Z225⟩,⟨(R u91 Z1386 91),(R Z5067 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2347,(R Z5728 u120 120),Z2347,Z2347⟩,⟨Z3199,Z6821,Z3199,Z3199⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4397,Z7745,(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1608 32),(R (R Z5187 u86 86) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,Z5867,Z2639,Z2639⟩,⟨Z3470,(R Z7023 u110 110),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z4676,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z5336 u90 90) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z6298,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3677,Z7295,Z3677,Z3677⟩⟩,⟨⟨Z1102,(R (R (R Z4948 u15 15) u90 90) u120 120),Z1102,Z1102⟩,⟨Z2033,(R Z5554 u107 107),Z2033,Z2033⟩,⟨(R u57 Z2947 57),Z6546,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3860,Z7458,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34612 ok34612)
