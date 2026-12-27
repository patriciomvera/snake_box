import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s36625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 972880883537870868) (lf 90117)) (node (lf 1318945) (lf 1135009369739460666) (lf 140750106263600) (lf 1318945)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1022435875822960708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1384581) (lf 3424579) (lf 7231916392896497319958) (lf 1384581)) (node (lf 12416589993) (lf 1135026961925505114) (lf 140750643249220) (lf 12416589993)) (node (lf 59928820162573) (lf 9150621000632472748108) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 7231844329804901122060) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3408249) (lf 8191183115727181119514) (lf 1543675923)) (node (lf 3288719401) (lf 8412526032412612132894) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151174) (lf 124807321583628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 8559964868217642598414) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 918829990555516974) (lf 140750240350240) (lf 1269787)) (node (lf 1107989974287171734) (lf 9150422825756193669166) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826975) (lf 1022413883174158368) (lf 1826975) (lf 1826975)) (node (lf 9445854497302812360888) (lf 140747018567694) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335429) (lf 3326229) (lf 972858889278717972) (lf 1335429)) (node (lf 1351717) (lf 1035940073541779532) (lf 140749300170800) (lf 1351717)) (node (lf 12027736550504451858438) (lf 9371864826031473524794) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136905372803301) (lf 17181728848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 3342673) (lf 882808891124514838) (lf 10403045515)) (node (lf 12550791339) (lf 1135032459349426276) (lf 140750642348100) (lf 12550791339)) (node (lf 14966907023) (lf 9150611998930776129622) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 792710506405560332) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 999883785980575770) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 8043699237328807100446) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 1022425976594284558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 7231844330904412749838) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776339) (lf 837768495663366196) (lf 8560289137286418513952) (lf 102815008776339)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 140752388292768) (lf 124805576261668) (lf 140752388292768) (lf 140752388292768)) (node (lf 1711436586065756252) (lf 5903651739295679725588) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 303109) (lf 3195173) (lf 7305604289999667413014) (lf 303109)) (node (lf 25841275035683) (lf 981902372551442437) (lf 140750240546872) (lf 25841275035683)) (node (lf 5973286981) (lf 9150611983537613340730) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 140753059471464) (lf 893003) (lf 893003))) (node (node (lf 1679501) (lf 3195229) (lf 1044917583902015510) (lf 1679501)) (node (lf 12684927117) (lf 1117024658043895920) (lf 999917870841036888) (lf 12684927117)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 8560172032700990390284) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47830836371475) (lf 810734803271188510) (lf 747685505248051232) (lf 47830836371475)) (node (lf 11363716797751741530148) (lf 9150566932148176764958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711885001) (lf 1022425976996937748) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 6789194530728616263694) (lf 17114800375) (lf 17114800375))) (node (node (lf 103364428988556) (lf 1080962875676033076) (lf 1044939578161299492) (lf 103364428988556)) (node (lf 12685107381) (lf 9372062977818008420398) (lf 12685107381) (lf 12685107381)) (node (lf 107598382910851810972958756) (lf 1022425978875985968) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358756543) (lf 6493992585651732906004) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335879) (lf 3424565) (lf 8191075027137100775446) (lf 335879)) (node (lf 3288670247) (lf 1144031962022789206) (lf 17181425852) (lf 3288670247)) (node (lf 13758980291) (lf 8855401037858544992332) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3309929) (lf 8191075029336124031002) (lf 3288473615)) (node (lf 97318524510375) (lf 1144052852877934716) (lf 97318524510375) (lf 97318524510375)) (node (lf 14161584277) (lf 9372063007504822370404) (lf 14161584277) (lf 14161584277)) (node (lf 958515) (lf 7231790287708884205582) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 1035914784774340638) (lf 7969822190140798730272) (lf 3825410069)) (node (lf 12819308723) (lf 9372062969021915398174) (lf 12819308723) (lf 12819308723)) (node (lf 191321265094732) (lf 137998776369174) (lf 191321265094732) (lf 191321265094732)) (node (lf 13872496542763149099064) (lf 140750105985038) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357582479) (lf 963872583899070522) (lf 103365233836070) (lf 88521357582479)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 124807724630084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 7231916391796985692180) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 882809990501924884) (lf 90119)) (node (lf 1319071) (lf 963882476215304197) (lf 140750240481328) (lf 1319071)) (node (lf 11953940559313576148996) (lf 9298239976024551850036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 140752723673156) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646737) (lf 3162439) (lf 792716003963699222) (lf 1646737)) (node (lf 1400875) (lf 1144034161180262490) (lf 12751437904) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9298239989218691383372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 8560009903114404757516) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 3539321) (lf 104463940059162) (lf 1812127763)) (node (lf 7583703057) (lf 9297969747952281223198) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 1022435872064864268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 6125012664882062114830) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 1026916381478387758) (lf 8560172043696106668064) (lf 50031738740763)) (node (lf 3825639449) (lf 8043699246124900122670) (lf 3825639449) (lf 3825639449)) (node (lf 14967070879) (lf 1022424878290599968) (lf 14967070879) (lf 14967070879)) (node (lf 9445854496202495295672) (lf 5903633724897170210836) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1335431) (lf 3277079) (lf 140747421122580) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1117004865827602437) (lf 140749300269104) (lf 10773348921001831055364)) (node (lf 127008023060679) (lf 8855401027962940342330) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 1044959922616074328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624369291) (lf 3211609) (lf 1044938477710147606) (lf 13624369291)) (node (lf 11879669925) (lf 1080990361923141637) (lf 999907975236288582) (lf 11879669925)) (node (lf 130855441318030) (lf 9298194958719975735382) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 846777894411108364) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243022085866012676) (lf 3539327) (lf 1153049058291286042) (lf 1243022085866012676)) (node (lf 12550840499) (lf 9150503881753393463326) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 1044959917650018318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 8191075022739054264334) (lf 2072821) (lf 2072821))) (node (node (lf 10805797005) (lf 918833289090400308) (lf 792723699739787300) (lf 10805797005)) (node (lf 1414197357163397146) (lf 9298140893534214635566) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 811075) (lf 140752723410980) (lf 811075) (lf 811075)) (node (lf 9445872513900345131196) (lf 8191048004439824875540) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1351813) (lf 3162407) (lf 1153006177068728342) (lf 1351813)) (node (lf 10847144907794660253702) (lf 1026938371710943318) (lf 8560172056890246201400) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 9150620990736868098106) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 9961376916589078724614) (lf 3244383) (lf 1044917583902113814) (lf 9961376916589078724614)) (node (lf 846773498378748044) (lf 1135039056553410672) (lf 140752387293276) (lf 846773498378748044)) (node (lf 6107586579) (lf 9298239996915272777818) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856689) (lf 1044912086343876620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671562903) (lf 918821190502694917) (lf 855780696961450016) (lf 10671562903)) (node (lf 101716973740197) (lf 8855464062964560855070) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961290) (lf 1044959918052671508) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783975) (lf 8191147080333092323342) (lf 17114783975) (lf 17114783975))) (node (node (lf 18144022454287) (lf 1135006070465789957) (lf 90166128148516) (lf 18144022454287)) (node (lf 1548469) (lf 8043618184630142189620) (lf 1548469) (lf 1548469)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099197104318) (lf 738671708118220820) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 335889) (lf 3359035) (lf 6789140491931134230550) (lf 335889)) (node (lf 3825541157) (lf 1035947767908483077) (lf 1044943977818423366) (lf 3825541157)) (node (lf 1794251) (lf 8412697194487219961932) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 6493929530858903093260) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3285391) (lf 8560027925209495666714) (lf 5435957261)) (node (lf 97318524477583) (lf 7895990176750040891422) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 9372026979807314968678) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 1153002877996924942) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 1134993975837704197) (lf 882808891795603488) (lf 5973155865)) (node (lf 16577454265) (lf 7896017207143898185774) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451415) (lf 1022407285701640218) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456441) (lf 882783597659455502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014032031895) (lf 1035930177937129530) (lf 882796791798988838) (lf 105014032031895)) (node (lf 21475295280) (lf 9298122882434240004148) (lf 21475295280) (lf 21475295280)) (node (lf 9076870068535266394310) (lf 16845865052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3449251) (lf 792714904452071444) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 1044939577087557652) (lf 155659)) (node (lf 2617548835) (lf 981896874993221637) (lf 8560172052492199690288) (lf 2617548835)) (node (lf 15369543875) (lf 9372080995515052818484) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 140752723689542) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7379454317793767374980) (lf 3375437) (lf 846777895082197014) (lf 7379454317793767374980)) (node (lf 3959775267) (lf 1080989262411497477) (lf 122058542137436) (lf 3959775267)) (node (lf 112713499443340) (lf 9372081008709192351820) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072813) (lf 1153011673955860492) (lf 2072813) (lf 2072813))) (node (node (lf 10403094675) (lf 3391869) (lf 140750240301082) (lf 10403094675)) (node (lf 16174686383) (lf 8043618172535514284062) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 140752723214348) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 1080959577006932014) (lf 87967104892960) (lf 10671579275)) (node (lf 11511308765289616048152) (lf 9298077843139431333934) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248805081) (lf 124805307924512) (lf 17248805081) (lf 17248805081)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3277083) (lf 8560289130689348747284) (lf 1597579)) (node (lf 11342749859) (lf 1135019264605519877) (lf 104466222612536) (lf 11342749859)) (node (lf 15503909063) (lf 8412697184591615311930) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 138003608223836) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 3342681) (lf 104463671722006) (lf 9887797105876965343236)) (node (lf 11476967565) (lf 1117019160485757030) (lf 8560289158177139441734) (lf 11476967565)) (node (lf 62127843418185) (lf 9298276023513268551766) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089199) (lf 8191183108030599725068) (lf 2089199) (lf 2089199))) (node (node (lf 1220755) (lf 119855827861509) (lf 7305649331493499338784) (lf 1220755)) (node (lf 1466531) (lf 8486466131094915432478) (lf 1466531) (lf 1466531)) (node (lf 14564384921) (lf 1022405086275698708) (lf 14564384921) (lf 14564384921)) (node (lf 2007221) (lf 6789140487533087719438) (lf 2007221) (lf 2007221))) (node (node (lf 12684845197) (lf 981883683739484212) (lf 828752497564123172) (lf 12684845197)) (node (lf 105016045559963) (lf 9371972905825460846638) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 14093884496544902529118) (lf 6789122476433113088020) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3309867) (lf 6789122477532624715798) (lf 188423)) (node (lf 127005338443943) (lf 1035945571099918422) (lf 1044936275599687736) (lf 127005338443943)) (node (lf 14564270277) (lf 9298239979323086733370) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 8559928838321111941132) (lf 614443) (lf 614443))) (node (node (lf 11745239183) (lf 3391845) (lf 1153049058022850582) (lf 11745239183)) (node (lf 1062952877562298508) (lf 1144046255808168048) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1728659) (lf 9372081016405773746266) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 8560289126291302236172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429708439) (lf 963857187447488519) (lf 792721501521838112) (lf 14429708439)) (node (lf 134702591025317) (lf 8855473070163815612446) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825607806998102042) (lf 1022405086409916438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023655) (lf 828740402130911246) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 1144013270325116980) (lf 1044925280483508260) (lf 52229017165839)) (node (lf 12819325103) (lf 9297996781644673400884) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 1022425979412856888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067257) (lf 1153011674492731412) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 79791760605869320014184452) (lf 3506491) (lf 8560027923010472411158) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1080983766262743130) (lf 127555966140496) (lf 7046897705)) (node (lf 1679437) (lf 9298140910026889052236) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 8559964867118130970636) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 3457393) (lf 855780696558796826) (lf 9731956877)) (node (lf 131403519221903) (lf 8855220868584682405918) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098997070428668052) (lf 9298276037806919712880) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 6493929531958414721038) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 1144001175226662917) (lf 1044938478381236256) (lf 14563877015)) (node (lf 12819259543) (lf 9150395804158429397038) (lf 12819259543) (lf 12819259543)) (node (lf 1576329145188302878) (lf 1022424877887946778) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 136905641238745) (lf 1153030365788028942) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 1080966174210916410) (lf 846777896827027504) (lf 105014031999119)) (node (lf 175925618933792) (lf 8855419039062914973748) (lf 175925618933792) (lf 175925618933792)) (node (lf 1908841) (lf 15235268688) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 855785094202720276) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 1153029266679037972) (lf 548883)) (node (lf 12013838499) (lf 1026932874152804428) (lf 1153030368069730352) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8486421110491804434490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 16845078608) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3211601) (lf 7969822184643240591382) (lf 1812062219)) (node (lf 1400995) (lf 1117018059967332357) (lf 140752388079710) (lf 1400995)) (node (lf 129756131000460) (lf 9150566962934502342742) (lf 129756131000460) (lf 129756131000460)) (node (lf 8523751535) (lf 7231916387398939181068) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 3506557) (lf 999883785980477466) (lf 12013723795)) (node (lf 1080961229026295952) (lf 9150422816960100646942) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 6125039686479826386958) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 1135002772535476270) (lf 8560262115688654241824) (lf 14698111123)) (node (lf 16711622825) (lf 8486466139891008454702) (lf 16711622825) (lf 16711622825)) (node (lf 17181688024) (lf 140754333990944) (lf 17181688024) (lf 17181688024)) (node (lf 2056379) (lf 7969669061156398088212) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 6051225692985136201750) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 1144026463994478597) (lf 1044938479991849016) (lf 15369314469)) (node (lf 5436416071) (lf 9298140900131284402234) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 17181728860) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155211) (lf 3473755) (lf 891795194960723990) (lf 1155211)) (node (lf 15906250917) (lf 1144040757645852677) (lf 17180622928) (lf 15906250917)) (node (lf 12396716465226405969936) (lf 8855464095949909688410) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 140750105968652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 783713205506916382) (lf 6494001599448057430048) (lf 12147957909)) (node (lf 1482805) (lf 9371909846634584522782) (lf 1482805) (lf 1482805)) (node (lf 1777865) (lf 1022418280415428628) (lf 1777865) (lf 1777865)) (node (lf 8121147479) (lf 1153011674090078222) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684796045) (lf 1035926877187244037) (lf 103365099618340) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 9150666020136072118318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930162274341) (lf 140752723427366) (lf 59930162274341) (lf 59930162274341)) (node (lf 14093884496544902529118) (lf 720657309608706068) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3244337) (lf 7305631311597431685142) (lf 1237127)) (node (lf 15503581351) (lf 1117010364392734806) (lf 8560289150480558047288) (lf 15503581351)) (node (lf 6107537483) (lf 9372080998813587701818) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 6420178585566483398790) (lf 3408231) (lf 7231844337501482516506) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 1144050653720461432) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569923) (lf 9150666049822886068324) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011597586608) (lf 5903624714399380570126) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214797335) (lf 1026907585385365534) (lf 846777895753285664) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 9150666011339979096094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331803290) (lf 1022425977131155478) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 66527500640313) (lf 1153022669206519822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 52228882882575) (lf 918836587491065914) (lf 1153018272770555942) (lf 52228882882575)) (node (lf 140200551866543) (lf 8412634130898297126964) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 138001058070584) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050865) (lf 8560036929110215540756) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1384583) (lf 3408193) (lf 747680007689912342) (lf 1384583)) (node (lf 15637749927) (lf 1117012563415990362) (lf 17181409372) (lf 15637749927)) (node (lf 51132727140421) (lf 9150611993433217990732) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 6125039685380314759180) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 3424627) (lf 1153018271965249562) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 6862999530218191224862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 1022405085738827788) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 837765197128482862) (lf 972881983854805024) (lf 12416458905)) (node (lf 855785096216887446) (lf 8043618181331607306286) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827031) (lf 1130525562596212762) (lf 1827031) (lf 1827031)) (node (lf 141303956185273) (lf 8560262105793049591822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104918) (lf 1116994971229945914) (lf 8560118009296671146032) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 8855464075059188760628) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 17181728958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260681) (lf 8191183112428646236180) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 103364025876500) (lf 155653)) (node (lf 2214846489) (lf 1144016568389681157) (lf 104465416454192) (lf 2214846489)) (node (lf 55530505150531) (lf 9298194940028278063156) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642341) (lf 124807723843652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646725) (lf 3195205) (lf 7305703369191469744150) (lf 1646725)) (node (lf 15637815465) (lf 1144034160575987717) (lf 999907981678854214) (lf 15637815465)) (node (lf 51132458639373) (lf 9298194953222417596492) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 7305631306099873546252) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 3424633) (lf 8560117997202043240474) (lf 1812111379)) (node (lf 3288719377) (lf 8486313008707584557086) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038939215151126) (lf 1022424876948422668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 1153003977508569102) (lf 2056419) (lf 2056419))) (node (node (lf 32437673615379) (lf 963865986695086126) (lf 882793493264105504) (lf 32437673615379)) (node (lf 1107989973884518550) (lf 9297996778346138517550) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114587295) (lf 1022418281220735008) (lf 17114587295) (lf 17114587295)) (node (lf 9445854497302812229816) (lf 8560289127390813863950) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597573) (lf 3162391) (lf 81370035126292) (lf 1597573)) (node (lf 55528894275619) (lf 1080976068271767557) (lf 1153040263674527792) (lf 55528894275619)) (node (lf 13490512067) (lf 8043744288718243676218) (lf 13490512067) (lf 13490512067)) (node (lf 132506789388489) (lf 17181925456) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3408215) (lf 103364159995926) (lf 11476787339)) (node (lf 11745452171) (lf 1135032459483644004) (lf 140750642446404) (lf 11745452171)) (node (lf 16040648847) (lf 9298185951520720978006) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 8191147079233580695564) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3441023) (lf 140747823874074) (lf 1220629)) (node (lf 3959840803) (lf 8412634118803669221406) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 124804099866638) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 7305631307199385174030) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776331) (lf 918833285130780677) (lf 1153043561135718432) (lf 102815008776331)) (node (lf 32439015923739) (lf 8486484154289517969454) (lf 32439015923739) (lf 32439015923739)) (node (lf 17181638816) (lf 1022435873675477028) (lf 17181638816) (lf 17181638816)) (node (lf 1711436586065690716) (lf 6493947549655459119124) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 565253) (lf 3227941) (lf 693636811356061718) (lf 565253)) (node (lf 10846892702916925472774) (lf 981902375437156438) (lf 882806687403638840) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 9298185936127558189114) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 140754334580840) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3244381) (lf 140747555340310) (lf 1171471)) (node (lf 15906349221) (lf 1135039055815114757) (lf 1044953867785830488) (lf 15906349221)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 13577312604388730732592) (lf 1153029266142167052) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256524826167014998022) (lf 810734797835190279) (lf 8560036935707285307424) (lf 10256524826167014998022)) (node (lf 11363716797751741530132) (lf 9298140884738121613342) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 124804502519828) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 7231916388498450808846) (lf 16712130791) (lf 16712130791))) (node (node (lf 103364831641740) (lf 1116991671687872517) (lf 882795692287361060) (lf 103364831641740)) (node (lf 1548475) (lf 9372080992216517935150) (lf 1548475) (lf 1548475)) (node (lf 107598678058756990325784612) (lf 124806381568048) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9445881521099734106334) (lf 6789140490831622602772) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335877) (lf 3473717) (lf 8560009908611962896406) (lf 335877)) (node (lf 3825541159) (lf 1144031962157006934) (lf 107764756643908) (lf 3825541159)) (node (lf 14698520779) (lf 9150548943038434689100) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 5903633720499123699724) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3359083) (lf 8560009910810986151962) (lf 5435957263)) (node (lf 105015240155307) (lf 6641611579735509680158) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449541) (lf 9372081021903331885156) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 666610815545278478) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 1080950781048127518) (lf 828750298540867616) (lf 5972893717)) (node (lf 12416606359) (lf 9372080983420424912926) (lf 12416606359) (lf 12416606359)) (node (lf 191323345494106) (lf 1044959918186889238) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956300009) (lf 104463134851086) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 105014166282391) (lf 981886982408585274) (lf 140750106181670) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 8043744285419708792884) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 15235252304) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260675) (lf 7305703368091958116372) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 104463537405972) (lf 155655)) (node (lf 1319065) (lf 963882479369502796) (lf 882802289357127728) (lf 1319065)) (node (lf 11953940561512800755716) (lf 9372026952319524274228) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 124807857963078) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3211591) (lf 8191147084731138834454) (lf 1384601)) (node (lf 3154468899) (lf 1035953265466703877) (lf 122058542137424) (lf 3154468899)) (node (lf 100344827939109294114947084) (lf 9372026965513663807564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422773267) (lf 3187075) (lf 972881983452151834) (lf 3422773267)) (node (lf 11216124826914795094032) (lf 9371756724247253647390) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 124803965747212) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 6493947546356924235790) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 1035923578652311557) (lf 891800692518862880) (lf 10404224882845061103626)) (node (lf 8120639541) (lf 8412634127599762243630) (lf 8120639541) (lf 8120639541)) (node (lf 17114587351) (lf 1022425977802244128) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 6051207677487115059220) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597575) (lf 3162395) (lf 8560262109091584475156) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1117004866700378188) (lf 8560289146082511536176) (lf 88255274414891845003001860)) (node (lf 14430036163) (lf 9150548933142830039098) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803273) (lf 140752723837016) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 140750106050582) (lf 7453250302387237781643)) (node (lf 12685025451) (lf 1080990363332509798) (lf 1044943972181082182) (lf 12685025451)) (node (lf 130856783528078) (lf 9150666042126304673878) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718439) (lf 7231952416195958210572) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086067363844) (lf 98965106622469) (lf 6493992592248802672672) (lf 1243022086067363844)) (node (lf 12148170915) (lf 9298077834343338311710) (lf 12148170915) (lf 12148170915)) (node (lf 1549304248486395928) (lf 140752723230734) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549813) (lf 8560009904213916385294) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894363) (lf 963869285229969460) (lf 8560081973902582349860) (lf 12684894363)) (node (lf 11585104749883086422042) (lf 9371927869829187059758) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 140754334023716) (lf 1876195) (lf 1876195)) (node (lf 1153060609606910140) (lf 8559982885914686996500) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1613957) (lf 3227943) (lf 6051252714582900473878) (lf 1613957)) (node (lf 10847144907794593103878) (lf 1026938369496236039) (lf 1153029269094957112) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 9298194943326812946490) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 9961448974183116652550) (lf 3277151) (lf 140747555438614) (lf 9961448974183116652550)) (node (lf 1062952877965000868) (lf 1144046255204073477) (lf 140753058463836) (lf 1062952877965000868)) (node (lf 1761491) (lf 9372026973210245202010) (lf 1761491) (lf 1761491)) (node (lf 141303419347121) (lf 140746884251660) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429659287) (lf 918821194462494750) (lf 7231916398394055458848) (lf 14429659287)) (node (lf 103916265447589) (lf 9150611968144450551838) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 140752723279892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783959) (lf 8560081961807954444302) (lf 17114783959) (lf 17114783959))) (node (node (lf 52229017165851) (lf 1135006071070359604) (lf 999889283538616356) (lf 52229017165851)) (node (lf 16980091061) (lf 8486340042399976734772) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 140752723509296) (lf 134705812644005) (lf 134705812644005)) (node (lf 9408965512754617893054) (lf 7969732111551181389844) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598033) (lf 3391803) (lf 846766899965755414) (lf 598033)) (node (lf 7046766629) (lf 1035947769988956250) (lf 140750777450566) (lf 7046766629)) (node (lf 1663115) (lf 8486484170782192386124) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 6789077436038792790028) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 3375473) (lf 747682205907861530) (lf 3288604689)) (node (lf 131403519221927) (lf 8043564129339985739806) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154915823812) (lf 9298276032309361573990) (lf 134154915823812) (lf 134154915823812)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 1134993976442454046) (lf 103364831084576) (lf 10268893333)) (node (lf 12416508055) (lf 8043591159733843034158) (lf 12416508055) (lf 12416508055)) (node (lf 52232909938719) (lf 1130494776270176282) (lf 52232909938719) (lf 52232909938719)) (node (lf 141303956283625) (lf 8560172033800502018062) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076311) (lf 1080966172666970117) (lf 1044926379995037734) (lf 122606218076311)) (node (lf 21475295264) (lf 9371909858729212428340) (lf 21475295264) (lf 21475295264)) (node (lf 9076870068535266394278) (lf 127558584074344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 8191147083631627206676) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 140750240251924) (lf 286731)) (node (lf 2886000675) (lf 981896877879017548) (lf 1153029268558086192) (lf 2886000675)) (node (lf 13758963909) (lf 7896125300132025040954) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659657) (lf 140754334302278) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1138699) (lf 3440973) (lf 7231952421693516349462) (lf 1138699)) (node (lf 3959775243) (lf 1080989263820882020) (lf 127556100358236) (lf 3959775243)) (node (lf 1062962225558880396) (lf 8412697199984778100822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 747674509326467084) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 3416479) (lf 882790194729222170) (lf 12013707411)) (node (lf 132503030849705) (lf 8412553054010376405022) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 1022398488803180558) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 693632413309550606) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550660251) (lf 1080959575597105159) (lf 999887084515360800) (lf 12550660251)) (node (lf 12416622761) (lf 9371864819434403758126) (lf 12416622761) (lf 12416622761)) (node (lf 14967054497) (lf 137999447457824) (lf 14967054497) (lf 14967054497)) (node (lf 2072827) (lf 846759203250028564) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1153043560330412052) (lf 1335443)) (node (lf 12148056227) (lf 1135019265209892940) (lf 103366441697336) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 8486484160886587736122) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 127558583386204) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482449645572) (lf 3359067) (lf 1044939577221775382) (lf 1207006482449645572)) (node (lf 12684976269) (lf 1135033558256893957) (lf 1153049061244076102) (lf 12684976269)) (node (lf 62127843418129) (lf 9372062999808240975958) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 8560117989505461846028) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 131950455947269) (lf 738678305187987488) (lf 12147925139)) (node (lf 1466515) (lf 8855401012569777553438) (lf 1466515) (lf 1466515)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 738668409583337486) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 981883683873701940) (lf 8560118002699601379364) (lf 10805747853)) (node (lf 105015911276699) (lf 8855473078959908634670) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 124805710479398) (lf 1876069) (lf 1876069)) (node (lf 1720444884832141422) (lf 846764700808249364) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 319495) (lf 3359023) (lf 846764700942467094) (lf 319495)) (node (lf 15503532199) (lf 1080981567239487574) (lf 999900278654992440) (lf 15503532199)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1152999579327774732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938911371) (lf 3424613) (lf 6493974574551758274586) (lf 96217938911371)) (node (lf 1062952877964951692) (lf 1135043453861691397) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 1153043559793541132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7895918115861830975622) (lf 963857190736281630) (lf 8191147090228696973344) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 9150620975343705309214) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 1022413882503069718) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023639) (lf 828740402936217614) (lf 2023639) (lf 2023639))) (node (node (lf 17044242358287) (lf 1144013269854748679) (lf 1153049058962374692) (lf 17044242358287)) (node (lf 12819325087) (lf 9371783757939645825076) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 124806918438968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067249) (lf 6494001592850987663380) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1106053) (lf 3522875) (lf 6494001593950499291158) (lf 1106053)) (node (lf 11342766245) (lf 1080983766396960858) (lf 17181409360) (lf 11342766245)) (node (lf 44535388921925) (lf 9371927886321861476428) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 6493947545257412608012) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 3482023) (lf 7231916395095520575514) (lf 10805715087)) (node (lf 105015105872015) (lf 9150368773764572102686) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154513055892) (lf 9372063014101892137072) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056437) (lf 6789077437138304417806) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 1144001175697211422) (lf 140750106132512) (lf 10805780629)) (node (lf 12013854871) (lf 9297969756748374245422) (lf 12013854871) (lf 12013854871)) (node (lf 14967070935) (lf 124804905173018) (lf 14967070935) (lf 14967070935)) (node (lf 136905641238713) (lf 999877188910710798) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218043535) (lf 1116994970222804997) (lf 7231952435987167510576) (lf 122606218043535)) (node (lf 1597507) (lf 9150566944242804670516) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 15235268700) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178761) (lf 7231952420594004721684) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 891794095449096212) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1026932871938015239) (lf 96763197915184) (lf 12013854883)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 138003608223824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885902347) (lf 3244369) (lf 828744800982728726) (lf 2885902347)) (node (lf 1532075) (lf 1117018060839911524) (lf 140753059168360) (lf 1532075)) (node (lf 14966939847) (lf 9298140915524447191126) (lf 14966939847) (lf 14966939847)) (node (lf 7584210991) (lf 7305703363693911605260) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3539325) (lf 1044919782925271066) (lf 14161207443)) (node (lf 1466419) (lf 9297996769550045495326) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022407284896333838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 6493974567954688507918) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 1135002772669693998) (lf 999887084515459104) (lf 12550627467)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 14899937440) (lf 1022408385884373028) (lf 14899937440) (lf 14899937440)) (node (lf 2072701) (lf 675621314140225556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3277089) (lf 6493947550754970746902) (lf 1089541)) (node (lf 15369412773) (lf 1144026464464650316) (lf 140750106329144) (lf 15369412773)) (node (lf 5973286983) (lf 9371927876426256826426) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1044959923018727518) (lf 909421) (lf 909421))) (node (node (lf 13758472331) (lf 3490139) (lf 8560181045397803286550) (lf 13758472331)) (node (lf 12685025421) (lf 1144040758115811430) (lf 1044957166320730192) (lf 12685025421)) (node (lf 1513271052884082704) (lf 9298185953719744233562) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13577312605488510992464) (lf 104463000633356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1482901) (lf 783713199668314119) (lf 6789149504627947126816) (lf 1482901)) (node (lf 31339638579237) (lf 8412697169198452523038) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040025) (lf 124807187431444) (lf 2040025) (lf 2040025)) (node (lf 8523800679) (lf 747675608838094862) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 1035926879268028468) (lf 140750106165284) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 9298239972726016966702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 64328208785445) (lf 1022418282294476848) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358953183) (lf 720657310414012436) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1368199) (lf 3309873) (lf 720658409120333846) (lf 1368199)) (node (lf 8486285992611741450374) (lf 1135024762163740677) (lf 1153049060304551992) (lf 8486285992611741450374)) (node (lf 6107521091) (lf 8043744298613848326220) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 6493920523659648335884) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3424615) (lf 7305631313796454940698) (lf 1187857)) (node (lf 11142328842871013457958) (lf 1144050653854679160) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14698569875) (lf 9298240002412830916708) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 6493920524759159963662) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1035914782559158277) (lf 7231952427191074488352) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 9298239963929923944478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 124804636737558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466164312) (lf 103363623125006) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960966121102983182) (lf 918836583665713159) (lf 846777896155938854) (lf 10551960966121102983182)) (node (lf 140200551866527) (lf 8855355988668131672116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 6789194534027151147028) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1646727) (lf 3473729) (lf 6789194535126662774806) (lf 1646727)) (node (lf 11879653541) (lf 1135026961187028997) (lf 1044957171957956702) (lf 11879653541)) (node (lf 44535388872717) (lf 9298185946023162839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 6493974566855176880140) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3539315) (lf 846777895350632474) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 7527082316872943042590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 1022407284762116108) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 675618014800035854) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 837765192095219719) (lf 104464342810656) (lf 14563942553)) (node (lf 1107989974287270054) (lf 8412553062806469427246) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 17114587351) (lf 1044959918455324698) (lf 17114587351) (lf 17114587351)) (node (lf 141303956054201) (lf 1153040261392826382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8191210140627843104910) (lf 1135009369000722437) (lf 1153022671488221232) (lf 8191210140627843104910)) (node (lf 13624713411) (lf 9150611980239078457396) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 17181925566) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 1044938477575929876) (lf 286725)) (node (lf 2214846481) (lf 1144016568860000314) (lf 104465416552496) (lf 2214846481)) (node (lf 11953832472922519257092) (lf 9371981916323250487348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 1022439174357893188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253521) (lf 3227973) (lf 792716003158392854) (lf 1253521)) (node (lf 15637881001) (lf 1144034161046044762) (lf 140750777466950) (lf 15637881001)) (node (lf 59929625468941) (lf 9371981929517390020684) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177933) (lf 720652911562194956) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422724115) (lf 3449251) (lf 882808891392950298) (lf 3422724115)) (node (lf 7583703087) (lf 8855247890182446678046) (lf 7583703087) (lf 7583703087)) (node (lf 103367511405016791359471638) (lf 1022425976460066828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 5903651735997144842254) (lf 2056403) (lf 2056403))) (node (node (lf 50029859659795) (lf 963865986829303854) (lf 882793494069411872) (lf 50029859659795)) (node (lf 1515577) (lf 9371783754641110941742) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 124807187529760) (lf 14967070935) (lf 14967070935)) (node (lf 9187586568371679461560) (lf 1153043559927758862) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1138823) (lf 3211543) (lf 999880487445594132) (lf 1138823)) (node (lf 55528894308389) (lf 1080976069681348684) (lf 999895880608481328) (lf 55528894308389)) (node (lf 14430052551) (lf 8412679170193105797178) (lf 14430052551) (lf 14430052551)) (node (lf 132506789388457) (lf 124809066020952) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3424599) (lf 103364160094230) (lf 13624270987)) (node (lf 12550758563) (lf 1144039658604183652) (lf 1153049061109858372) (lf 12550758563)) (node (lf 130856783528134) (lf 8855473100950141190230) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114734831) (lf 8560081960708442816524) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243006692703223812) (lf 3473791) (lf 8560289133987883630618) (lf 1243006692703223812)) (node (lf 3959840787) (lf 8486421095098641645598) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882073) (lf 1022435872199081998) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 720654011073822734) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539877081226) (lf 918833288956182580) (lf 1153049058693939232) (lf 8043618172539877081226)) (node (lf 1414197357163462698) (lf 8855419035764380090414) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 827491) (lf 124805576359972) (lf 827491) (lf 827491)) (node (lf 14020088513050675347548) (lf 6789095454835348815892) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3260709) (lf 693636812161368086) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 981902375571374166) (lf 882806688208945208) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 5460875833932270125068) (lf 909411) (lf 909411))) (node (node (lf 25840603750411) (lf 3342685) (lf 8560262110191096102934) (lf 25840603750411)) (node (lf 15906152589) (lf 1135039056419192944) (lf 140751984623704) (lf 15906152589)) (node (lf 5839151171) (lf 9371981937213971415130) (lf 5839151171) (lf 5839151171)) (node (lf 132507192074417) (lf 972854491232206860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517438318590189256710) (lf 810734803405406238) (lf 6789194540624220913696) (lf 84023517438318590189256710)) (node (lf 11363716796102272647188) (lf 9371927861033094037534) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52233044189211) (lf 124804502618132) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130775) (lf 792711605111881742) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 1116991672560844852) (lf 1153029267752779812) (lf 1302559)) (node (lf 16980091067) (lf 7527109350565335220276) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099734106302) (lf 7231862348601457147924) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598021) (lf 3277113) (lf 1153009475603660822) (lf 598021)) (node (lf 7046766631) (lf 1026940568519524357) (lf 999906882033008708) (lf 7046766631)) (node (lf 13758980235) (lf 9298122895628379537484) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 6051207673089068548108) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3391851) (lf 1153009475872096282) (lf 2214731789)) (node (lf 97318524510351) (lf 6862972508620426952734) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564237461) (lf 9150666050922397696102) (lf 14564237461) (lf 14564237461)) (node (lf 974931) (lf 8191020979543525720078) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1116979577059786757) (lf 8191183119025716002848) (lf 3825475609)) (node (lf 12819308711) (lf 6862999539014284247086) (lf 12819308711) (lf 12819308711)) (node (lf 191323345494092) (lf 140754333909014) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956299993) (lf 999903580411117582) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 122606352326807) (lf 1026922978548154426) (lf 104464745463846) (lf 122606352326807)) (node (lf 3825606689) (lf 8855401024664405458996) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 124809066807384) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293443) (lf 792714903646765076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 104463537504276) (lf 286727)) (node (lf 1319057) (lf 963882476215304199) (lf 882802290162434096) (lf 1319057)) (node (lf 13490495683) (lf 9298276004821570879540) (lf 13490495683) (lf 13490495683)) (node (lf 108807751488355205487591464) (lf 1022435875957178438) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646745) (lf 3227975) (lf 8560081966206000955414) (lf 1646745)) (node (lf 3959808043) (lf 1035953267547095140) (lf 17181425744) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 9298276018015710412876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 738667310071709708) (lf 1941733) (lf 1941733))) (node (node (lf 5570256915) (lf 3219847) (lf 104463940157466) (lf 5570256915)) (node (lf 11879702697) (lf 7527109338470707314718) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 137998105280524) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 6789095451536813932558) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 1035923580733145134) (lf 8560181050895361425440) (lf 10404368998033136959498)) (node (lf 8120639529) (lf 8855355985369596788782) (lf 8120639529) (lf 8120639529)) (node (lf 14967038111) (lf 124805307826208) (lf 14967038111) (lf 14967038111)) (node (lf 1040507) (lf 6124994653782087483412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3195163) (lf 1044916484390486036) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1117004865827602439) (lf 1153043562209460272) (lf 10773348927598900822020)) (node (lf 15503777987) (lf 9298122885732774887482) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803241) (lf 140754334449752) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3277145) (lf 104463671623702) (lf 1155085)) (node (lf 11879669901) (lf 1080990361923141639) (lf 140750776565830) (lf 11879669901)) (node (lf 130856783495310) (lf 9298239994716249522262) (lf 130856783495310) (lf 130856783495310)) (node (lf 1958119) (lf 828739302619283468) (lf 1958119) (lf 1958119))) (node (node (lf 10268876947) (lf 98964972404743) (lf 6789140497428692369440) (lf 10268876947)) (node (lf 12148170899) (lf 9371864810638310735902) (lf 12148170899) (lf 12148170899)) (node (lf 1777879) (lf 140754333843470) (lf 1777879) (lf 1777879)) (node (lf 2007269) (lf 1153009475066789902) (lf 2007269) (lf 2007269))) (node (node (lf 10403094669) (lf 963869285364187188) (lf 1153018272636338212) (lf 10403094669)) (node (lf 11585104749883086422042) (lf 8855464071760653877294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 1139548161054703804) (lf 6051252713483388846100) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1105927) (lf 3309863) (lf 6125039690877872898070) (lf 1105927)) (node (lf 11342766243) (lf 1026938371845161046) (lf 101161244426296) (lf 11342766243)) (node (lf 14564270279) (lf 9371981919621785370682) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 639588118269378572) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3318163) (lf 8560289131788860375062) (lf 96216999387275)) (node (lf 1062946280492531852) (lf 1144046255673950320) (lf 1153049062854688862) (lf 1062946280492531852)) (node (lf 1794259) (lf 9298276025712291807322) (lf 1794259) (lf 1794259)) (node (lf 141303419314353) (lf 8560262104693537964044) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546515) (lf 963857187447488517) (lf 7305703374689027883040) (lf 10671546515)) (node (lf 103916265447573) (lf 9298185920734395400222) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 140754333892628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089207) (lf 1153018271159943182) (lf 2089207) (lf 2089207))) (node (node (lf 18144022421519) (lf 1135006071204577332) (lf 1044925280483409956) (lf 18144022421519)) (node (lf 16980091061) (lf 8855274923874838855732) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 140754334122032) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067261) (lf 8191093040436098662420) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598041) (lf 3440955) (lf 738672807629848598) (lf 598041)) (node (lf 3825606697) (lf 1035947770123173978) (lf 118759872987216) (lf 3825606697)) (node (lf 14698504387) (lf 8855419052257054507084) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 675616915288408076) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 3408241) (lf 6789194537325686030362) (lf 5436088337)) (node (lf 105015240155279) (lf 8412499010814847860766) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761350267028) (lf 9372063008604333998182) (lf 118761350267028) (lf 118761350267028)) (node (lf 679987) (lf 6051207674188580175886) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 1134993975837704199) (lf 103364831182880) (lf 10805780631)) (node (lf 16577405079) (lf 8486313017503677579310) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451359) (lf 1022413882771505178) (lf 69825364451359) (lf 69825364451359)) (node (lf 141303956283609) (lf 1153029266276384782) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014032031887) (lf 1080966174076698682) (lf 8560262118987189125158) (lf 105014032031887)) (node (lf 21475229728) (lf 8412697181293080428596) (lf 21475229728) (lf 21475229728)) (node (lf 9076843046387410583718) (lf 17181728956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 8560081965106489327636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 7305793440084505690132) (lf 548875)) (node (lf 3422871587) (lf 981896878013235276) (lf 891809488611885104) (lf 3422871587)) (node (lf 15369576645) (lf 8043699252721969889338) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659625) (lf 124809065988176) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1006739467) (lf 3457357) (lf 7305739397988488773654) (lf 1006739467)) (node (lf 10994520702000933650442) (lf 1080989262411497479) (lf 17181425756) (lf 10994520702000933650442)) (node (lf 129756131049612) (lf 8486484176279750525014) (lf 129756131049612) (lf 129756131049612)) (node (lf 1957999) (lf 6789194529629104635916) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3441021) (lf 8191237158922709663770) (lf 14161191059)) (node (lf 16174686377) (lf 8486340030305348829214) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 1022399588314824718) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 693632414114856974) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698143899) (lf 1116988374025961518) (lf 1044923081460154400) (lf 14698143899)) (node (lf 12416622745) (lf 8043744282121173909550) (lf 12416622745) (lf 12416622745)) (node (lf 17248805025) (lf 1044959918857977888) (lf 17248805025) (lf 17248805025)) (node (lf 2089211) (lf 7305586274501646270484) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3178785) (lf 1153049057888632852) (lf 1597587)) (node (lf 15369281699) (lf 1135019264605519879) (lf 103366441795640) (lf 15369281699)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 138004279394396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1207006482650996740) (lf 3391835) (lf 140750240268310) (lf 1207006482650996740)) (node (lf 12685025445) (lf 1135033558861054054) (lf 1044953867785797712) (lf 12685025445)) (node (lf 1513271052884082760) (lf 9372081014206750490710) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1958063) (lf 1153022669072302092) (lf 1958063) (lf 1958063))) (node (node (lf 12147957909) (lf 136348502523909) (lf 8560027928508030550048) (lf 12147957909)) (node (lf 12550824099) (lf 9150548917749667250206) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 1022408384810631188) (lf 16711885015) (lf 16711885015)) (node (lf 8523817079) (lf 8191093037137563779086) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894357) (lf 1026919677798285317) (lf 1153022670682914852) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 9150620984139798331438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 64328477483045) (lf 1022435873809694758) (lf 64328477483045) (lf 64328477483045)) (node (lf 1720444884832141406) (lf 7231844334202947633172) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 581639) (lf 3408175) (lf 855771900197208086) (lf 581639)) (node (lf 11745419427) (lf 1080981567373705302) (lf 1044936275599786040) (lf 11745419427)) (node (lf 15638143177) (lf 9298276008120105762874) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 5534689831825006821388) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 3457381) (lf 6789122479731647971354) (lf 11745222795)) (node (lf 1433647) (lf 1135043454465704056) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 9298194966416557129828) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837104) (lf 1153049057351761932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1253401) (lf 981871589111578654) (lf 8560081971703559094304) (lf 1253401)) (node (lf 6936804533563976614036) (lf 9298194927933650157598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967331868874) (lf 1022418280549646358) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2039929) (lf 8191183109130111352846) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 1144013270459334708) (lf 6789194543922755797030) (lf 52228882915351)) (node (lf 17114325179) (lf 7896125296833490157620) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751857) (lf 747678907372978196) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1187975) (lf 3350935) (lf 846767999477399574) (lf 1187975)) (node (lf 11879653543) (lf 1117012562409111557) (lf 140751985410136) (lf 11879653543)) (node (lf 51132458688581) (lf 8486529206778466173004) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194661) (lf 6789095450437302304780) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3359091) (lf 792718202181648410) (lf 11879456911)) (node (lf 131404458745999) (lf 9297942726354516951070) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154915709076) (lf 9372081028500401651824) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007267) (lf 846759202847375374) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 1144001175831429150) (lf 882809991307231264) (lf 12416393365)) (node (lf 12819161239) (lf 7527109347266800336942) (lf 12819161239) (lf 12819161239)) (node (lf 1827035) (lf 1022435873004388378) (lf 1827035) (lf 1827035)) (node (lf 136905641107641) (lf 1044913185855504398) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592727) (lf 1116994971095728186) (lf 828759093828583472) (lf 122608365592727)) (node (lf 4765294659) (lf 9298140896832749518900) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 16845881436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 7305739396888977145876) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 7969885233938512265236) (lf 1138821)) (node (lf 12013887651) (lf 1026932874287022156) (lf 999895880608383024) (lf 12013887651)) (node (lf 56630687883331) (lf 9150503897146556252218) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835915977) (lf 127558583386192) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3260753) (lf 8191183113528157863958) (lf 9597722763)) (node (lf 1400971) (lf 1117018060974129252) (lf 8560181070686570725444) (lf 1400971)) (node (lf 13624729743) (lf 9371927891819419615318) (lf 13624729743) (lf 13624729743)) (node (lf 8523735143) (lf 792710505600253964) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 3359103) (lf 140747823775770) (lf 12013756563)) (node (lf 3959857203) (lf 9371783745845017919518) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1022418280012775438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 6789122473134578204686) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 1144009971790233646) (lf 1044923081460252704) (lf 14698111115)) (node (lf 136901614280857) (lf 9150548926545760272430) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752388292768) (lf 1022418281489170468) (lf 140752388292768) (lf 140752388292768)) (node (lf 14020088513050675347548) (lf 8191029990041315360788) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 106501) (lf 3326241) (lf 6789095455934860443670) (lf 106501)) (node (lf 8412526037914533249156) (lf 1144026463994478599) (lf 882809992917844024) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 8486529196882861523002) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1130531064717836382) (lf 893027) (lf 893027))) (node (node (lf 1187981) (lf 3539291) (lf 972859988790345750) (lf 1187981)) (node (lf 15906349233) (lf 1144040758250029158) (lf 140752387293264) (lf 15906349233)) (node (lf 1513271052884049936) (lf 9371972930014716657754) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13577312605488510992432) (lf 140750240186380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 783713205641134110) (lf 7305658338692754096160) (lf 1237015)) (node (lf 31339638464533) (lf 8486484145493424947230) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777817) (lf 124807321649172) (lf 1777817) (lf 1777817)) (node (lf 8523800663) (lf 8191102044336818536462) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364831690900) (lf 1035926879402246196) (lf 104464611147812) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 9372026949020989390894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 124807187660848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358953151) (lf 8191075026037589147668) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1630343) (lf 3375413) (lf 7969714098252183502870) (lf 1630343)) (node (lf 1384489) (lf 1135024762768031830) (lf 107764891746372) (lf 1384489)) (node (lf 6107521035) (lf 8412679180088710447180) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 846758103201513484) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3457383) (lf 720660608143589402) (lf 1140973581)) (node (lf 11142328842871013457934) (lf 1144052852273938437) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14564352197) (lf 9372026978707803340900) (lf 14564352197) (lf 14564352197)) (node (lf 958563) (lf 6789068429939049660430) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 1035914784640122910) (lf 7305739403486046912544) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 9372026940224896368670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 1022435872735952918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 103363623223310) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357615255) (lf 918836587625283642) (lf 8560118003799113007142) (lf 88521357615255)) (node (lf 12819226783) (lf 9150503893848021368884) (lf 12819226783) (lf 12819226783)) (node (lf 57731273252903) (lf 140752723574840) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124410608) (lf 846773496901402644) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1187973) (lf 3522881) (lf 846773497035620374) (lf 1187973)) (node (lf 12416524453) (lf 1135026961791287386) (lf 140752388063326) (lf 12416524453)) (node (lf 59929625501773) (lf 9371972922318135263308) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315693645) (lf 6789122472035066576908) (lf 7315693645) (lf 7315693645))) (node (node (lf 792721505079378060) (lf 3252619) (lf 7231952423892539605018) (lf 792721505079378060)) (node (lf 8781505959233624260750) (lf 7896017198347805163550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 675618015605342222) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 918829990421299246) (lf 999903581619077152) (lf 14564139161)) (node (lf 1107989974287270038) (lf 8486340039101441851438) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14967038111) (lf 1022407286104293408) (lf 14967038111) (lf 14967038111)) (node (lf 136904835801273) (lf 999877188910809102) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843072142) (lf 1135009369605242938) (lf 103365904826416) (lf 8191210140627843072142)) (node (lf 13624729795) (lf 9298185932829023305780) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1022425980218163268) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326217) (lf 882808890990297108) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 140750106034196) (lf 548869)) (node (lf 1297054836638023696) (lf 1144016568994218042) (lf 999903582692818992) (lf 1297054836638023696)) (node (lf 97926681079912863791333380) (lf 9150666023434607001652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 1044959921273897028) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384593) (lf 3342661) (lf 7969786155846221561878) (lf 1384593)) (node (lf 8560118009301034123428) (lf 1144034160575987719) (lf 118760007204944) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 9150666036628746534988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974509) (lf 720652912367501324) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 3473785) (lf 140750106083354) (lf 5570207763)) (node (lf 7583703081) (lf 9150395795362336374814) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038389123694614) (lf 124803965648908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056371) (lf 6051225688587089690638) (lf 2056371) (lf 2056371))) (node (node (lf 50029859659787) (lf 981880385204600878) (lf 8191237162221244547104) (lf 50029859659787)) (node (lf 3825639465) (lf 7896125293534955274286) (lf 3825639465) (lf 3825639465)) (node (lf 17114587355) (lf 124807321747488) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302006923448) (lf 1153049057485979662) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1204359) (lf 3227927) (lf 1044916484390387732) (lf 1204359)) (node (lf 10773132748219717271556) (lf 1080976069815566412) (lf 1044931877553274928) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 8486466146488078221370) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 138003205554264) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 3178841) (lf 999902481436360726) (lf 11476885643)) (node (lf 12550758539) (lf 1144039658738401380) (lf 972886377069412422) (lf 12550758539)) (node (lf 122059348295822) (lf 9150621006130030886998) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974511) (lf 1153018271025725452) (lf 1974511) (lf 1974511))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 1153043560733065242) (lf 10182836929063844724740)) (node (lf 1482931) (lf 8855355976573503766558) (lf 1482931) (lf 1482931)) (node (lf 1549287205854838808) (lf 137998239498254) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980549861) (lf 720654011879129102) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 918833285130780679) (lf 6789194542823244169252) (lf 10805797013)) (node (lf 1414197357163462682) (lf 9150566940944269787182) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 843875) (lf 1044959919126413348) (lf 843875) (lf 843875)) (node (lf 1153060609606975724) (lf 693635711844433940) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1220741) (lf 3309861) (lf 8559982887014198624278) (lf 1220741)) (node (lf 10847144904496058220550) (lf 1026938369496236037) (lf 8191237175415384080440) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 8855473085556978401338) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 5534662810227242549260) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 3162463) (lf 999881586957320214) (lf 81604190059559036492267526)) (node (lf 15906349197) (lf 1135039055815114759) (lf 1044957166320730204) (lf 15906349197)) (node (lf 6107586627) (lf 9150666044325327929434) (lf 6107586627) (lf 6107586627)) (node (lf 141303419363505) (lf 999876089399083020) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777027746147745798) (lf 837756401169678366) (lf 846773497706709024) (lf 10256777027746147745798)) (node (lf 11363716797751741415444) (lf 8486529181489698734110) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 51133398278171) (lf 137998642151444) (lf 51133398278171) (lf 51133398278171)) (node (lf 2040055) (lf 792711605917188110) (lf 2040055) (lf 2040055))) (node (node (lf 18144022454295) (lf 1116991672695062580) (lf 972867685371740196) (lf 18144022454295)) (node (lf 16980091067) (lf 7896044232040197341236) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 124806381666352) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099733975230) (lf 7305649324896429572116) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 204817) (lf 3309881) (lf 6493992586751244533782) (lf 204817)) (node (lf 3288670245) (lf 1026940570734198874) (lf 140750643232836) (lf 3288670245)) (node (lf 1663171) (lf 9371909871923351961676) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 6124994649384040972300) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3457387) (lf 738675006653104154) (lf 3288473613)) (node (lf 105015240155303) (lf 7527055295275178770462) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449493) (lf 9298240003512342544486) (lf 16443449493) (lf 16443449493)) (node (lf 974899) (lf 8559955861018387841038) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1116979578067157022) (lf 8560118000500578123808) (lf 5972959257)) (node (lf 12819308695) (lf 7527082325669036064814) (lf 12819308695) (lf 12819308695)) (node (lf 1826911) (lf 1022405086678351898) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 140750240202766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 1035930177802911802) (lf 1044939578295517222) (lf 87421577519247)) (node (lf 175925618933792) (lf 9150548929844295155764) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108608413863) (lf 15235252316) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 7969786154746709934100) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 999903580813770772) (lf 548871)) (node (lf 1335331) (lf 963882479503720524) (lf 8191237171017337569328) (lf 1335331)) (node (lf 13758931139) (lf 9372062981116543303732) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404901) (lf 1044959921408114758) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646761) (lf 3342663) (lf 1153018271696814102) (lf 1646761)) (node (lf 3154468875) (lf 1035953267681312868) (lf 140751985426520) (lf 3154468875)) (node (lf 129756131049668) (lf 9372062994310682837068) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980484301) (lf 8560027917512914272268) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 3375485) (lf 999903581216423962) (lf 10134659219)) (node (lf 11879702673) (lf 7896044219945569435678) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1044959917515800588) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 855768601125404686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671579283) (lf 1080959575597105157) (lf 972865486348484640) (lf 10671579283)) (node (lf 8120639513) (lf 9150503890549486485550) (lf 8120639513) (lf 8120639513)) (node (lf 17114587295) (lf 1022435873407041568) (lf 17114587295) (lf 17114587295)) (node (lf 1007707) (lf 6493929535256949604372) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335435) (lf 3244315) (lf 140747421220884) (lf 1335435)) (node (lf 10773348927599102173188) (lf 1117004866834595916) (lf 1153049059767681072) (lf 10773348927599102173188)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 124809468690524) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1206973497100812292) (lf 3293529) (lf 972881983183716374) (lf 1206973497100812292)) (node (lf 12684976293) (lf 1080990363466727526) (lf 8560262136579375169606) (lf 12684976293)) (node (lf 1071978770662473870) (lf 9372026971011221946454) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 828739303424589836) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 112159246352389) (lf 7231862355198526914592) (lf 12147925139)) (node (lf 1532083) (lf 8043744273325080887326) (lf 1532083) (lf 1532083)) (node (lf 16711885015) (lf 1022401787740766228) (lf 16711885015) (lf 16711885015)) (node (lf 16443547829) (lf 6493992582353198022670) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845205) (lf 981883680853491717) (lf 828752496758816804) (lf 12684845205)) (node (lf 105016045559987) (lf 9150611976940543574062) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3326247) (lf 6493974572352735019030) (lf 122887)) (node (lf 11745435815) (lf 1035945568885194759) (lf 999900278654894136) (lf 11745435815)) (node (lf 15638012103) (lf 9150666026733141884986) (lf 15638012103) (lf 15638012103)) (node (lf 1007659) (lf 8190993956846249820172) (lf 1007659) (lf 1007659))) (node (node (lf 10671497359) (lf 3375461) (lf 1153043560464629782) (lf 10671497359)) (node (lf 1062952877965000844) (lf 1144046255204073479) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728707) (lf 9372063002007264231514) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837160) (lf 140746884349964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 963857190602063902) (lf 792721500716531744) (lf 14429642899)) (node (lf 101716973625493) (lf 9371972897029367824414) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584816600607743361050) (lf 1022401787874983958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 846777894545326094) (lf 16577781975) (lf 16577781975))) (node (node (lf 52229017165847) (lf 1144013269854748677) (lf 140748494864420) (lf 52229017165847)) (node (lf 2072765) (lf 9150422829054728552500) (lf 2072765) (lf 2072765)) (node (lf 130307497435301) (lf 124807187726392) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358969585) (lf 8560027921910960783380) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 598057) (lf 3473723) (lf 738672808435154966) (lf 598057)) (node (lf 7046832169) (lf 1080983764853276677) (lf 122058407919696) (lf 7046832169)) (node (lf 14698504331) (lf 9150566957436944203852) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 8191029985643268849676) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 3441009) (lf 846773497304055834) (lf 5436219409)) (node (lf 131404458762415) (lf 8486285987109820284958) (lf 131404458762415) (lf 131404458762415)) (node (lf 134154915823764) (lf 9372081023002843512934) (lf 134154915823764) (lf 134154915823764)) (node (lf 111830139851395718072385586) (lf 6124994650483552600078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 1134993976576671774) (lf 999902482107449376) (lf 12416393367)) (node (lf 12819259559) (lf 8855247898978539700270) (lf 12819259559) (lf 12819259559)) (node (lf 69825364418591) (lf 1022418280818081818) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956283577) (lf 891790797719519246) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122606218076303) (lf 1080966172666970119) (lf 1044926379995136038) (lf 122606218076303)) (node (lf 175925618933792) (lf 8486484157588052852788) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870067985174806694) (lf 17181925564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 1153018271562596372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 882786896194338836) (lf 286739)) (node (lf 11208532131) (lf 1026932871938015237) (lf 8191246178216592326704) (lf 11208532131)) (node (lf 15369609413) (lf 8412634134196832010298) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 15234465872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812045835) (lf 3178833) (lf 828744800177422358) (lf 1812045835)) (node (lf 1433771) (lf 1080989263955099748) (lf 1044957172092174430) (lf 1433771)) (node (lf 1062962225558880396) (lf 8855419057754612645974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 855780695619272716) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 3473789) (lf 8560172040397571784730) (lf 10403111059)) (node (lf 16174686353) (lf 8855274911780210950174) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1022401787338113038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 1153006176531857422) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 1135002771930857477) (lf 140748226428960) (lf 12550627475)) (node (lf 16711622837) (lf 8412679163596036030510) (lf 16711622837) (lf 16711622837)) (node (lf 17248755873) (lf 140752723378208) (lf 17248755873) (lf 17248755873)) (node (lf 2056411) (lf 675621313334919188) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3211553) (lf 5903651740395191353366) (lf 1597603)) (node (lf 12148088997) (lf 1135019265344110668) (lf 999902483718062136) (lf 12148088997)) (node (lf 4899528773) (lf 9150566947541339553850) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 17180680284) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731940491) (lf 3440987) (lf 882787995705966614) (lf 9731940491)) (node (lf 11879620749) (lf 1135033558995271782) (lf 127550328897616) (lf 11879620749)) (node (lf 1513254010118275088) (lf 8486529214475047567450) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1974385) (lf 103363488907276) (lf 1974385) (lf 1974385))) (node (node (lf 1253525) (lf 138547525812229) (lf 1153011675298037792) (lf 1253525)) (node (lf 12550824083) (lf 9298122870339612098590) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 1022413882368851988) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894349) (lf 1026919680013271092) (lf 103365099520036) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 9298194936729743179822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 1044959919260631078) (lf 57731139018789) (lf 57731139018789)) (node (lf 1720444884832075870) (lf 7305631310497920057364) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1171591) (lf 3457327) (lf 7231844335302459260950) (lf 1171591)) (node (lf 15503515811) (lf 1117010364258517078) (lf 140749837140024) (lf 15503515811)) (node (lf 1663051) (lf 9372062984415078187066) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 5903624713299868942348) (lf 1941731) (lf 1941731))) (node (node (lf 11745353871) (lf 3359079) (lf 855771900465643546) (lf 11745353871)) (node (lf 26941189316623) (lf 1135043454599921784) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 5682263785514463297550) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1677910037) (lf 981871589245796382) (lf 1153018272367902752) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 9371981904228622581790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868826) (lf 1022424877619511318) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 66528440295481) (lf 8560117990604973473806) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882915343) (lf 918836583665713157) (lf 8560081975002093977638) (lf 52228882915343)) (node (lf 105015911243935) (lf 8043699249423435006004) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 124806918537272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249050873) (lf 8191102047635353419796) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1253511) (lf 3375425) (lf 7231871356900223533078) (lf 1253511)) (node (lf 12416524455) (lf 1117012563281772634) (lf 122058407919708) (lf 12416524455)) (node (lf 42336231399437) (lf 8855464088253328293964) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 6051252709085342334988) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 3391859) (lf 8191147086930162090010) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9371729702649489375262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 855766402102116366) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 810743599364210734) (lf 104464342712352) (lf 14563877013)) (node (lf 16577454231) (lf 7896044228741662457902) (lf 16577454231) (lf 16577454231)) (node (lf 17114587355) (lf 137999044804634) (lf 17114587355) (lf 17114587355)) (node (lf 141303956185305) (lf 140747018469390) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 122608365592719) (lf 1116994970222804999) (lf 8191183127821809025072) (lf 122608365592719)) (node (lf 97322144410151951708749891) (lf 9371927873127721943092) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273498697) (lf 138003609010270) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227913) (lf 828743700665794580) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 8560181044298291658772) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1035940071326973957) (lf 1044931877553176624) (lf 8338730055520019054755)) (node (lf 12027664485213765386246) (lf 9298077849736501100602) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915945) (lf 138004279394384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3293521) (lf 8560117995003019984918) (lf 10403029131)) (node (lf 11745452195) (lf 1135032458745249797) (lf 1044942872669454404) (lf 11745452195)) (node (lf 14966939791) (lf 8855464093750886432854) (lf 14966939791) (lf 14966939791)) (node (lf 7449927727) (lf 7969786150348663422988) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3383707) (lf 8560262112390119358490) (lf 14161240211)) (node (lf 3557187619) (lf 7896125284738862252062) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 124807187382286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 855771899660337166) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 1144009971924451374) (lf 140748226527264) (lf 14698373275)) (node (lf 1116994424494424216) (lf 9298122879135705120814) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17181687968) (lf 124807187562532) (lf 17181687968) (lf 17181687968)) (node (lf 1711436586065756268) (lf 8559964871516177481748) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 172037) (lf 3178789) (lf 855768601662275606) (lf 172037)) (node (lf 1368103) (lf 1144026464598868044) (lf 104465953423416) (lf 1368103)) (node (lf 5436416069) (lf 8855464078357723643962) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 140752723886174) (lf 1007725) (lf 1007725))) (node (node (lf 13758505101) (lf 3178845) (lf 999881586957221910) (lf 13758505101)) (node (lf 15906250893) (lf 1117024657909678192) (lf 140753058463824) (lf 15906250893)) (node (lf 12396716465226405969936) (lf 8855473103149164445786) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 882782498147827724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47830836387863) (lf 810734797835190277) (lf 747685504442744864) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 8855419026968287068190) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711884953) (lf 1022424877485293588) (lf 16711884953) (lf 16711884953)) (node (lf 7986798679) (lf 1153012773601722382) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690892) (lf 1080962875541815348) (lf 104464611246116) (lf 103364831690892)) (node (lf 12685107381) (lf 9298276001523035996206) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 1130511270421233712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358887615) (lf 8560009907512451268628) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 204807) (lf 3391797) (lf 720658409925640214) (lf 204807)) (node (lf 2751782949) (lf 1135024762902249558) (lf 12752224348) (lf 2751782949)) (node (lf 1679563) (lf 8486466156383682871372) (lf 1679563) (lf 1679563)) (node (lf 1958115) (lf 666609716033650700) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3228009) (lf 720660608948895770) (lf 2214731791)) (node (lf 11142328842871013425166) (lf 1144052852743716988) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14564352149) (lf 9298276031209849946212) (lf 14564352149) (lf 14564352149)) (node (lf 958547) (lf 846758103335731214) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 1035914782559158279) (lf 828750297735561248) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 9298275992726942973982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725718605901) (lf 124804636835862) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466033208) (lf 999902480899489806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357615247) (lf 963872583764852794) (lf 1153022670817132582) (lf 88521357615247)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 140754334187576) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162371) (lf 855780696156143636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253509) (lf 3547567) (lf 855780696290361366) (lf 1253509)) (node (lf 15637749925) (lf 1135026961187028999) (lf 140753059151976) (lf 15637749925)) (node (lf 51132727140365) (lf 8855473095452583051340) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 846764700271378444) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3375481) (lf 828746999200677914) (lf 1204243)) (node (lf 1450033) (lf 8043591150937750011934) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1022418279878557708) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8191029986742780477454) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 918829986595848199) (lf 1044939577892864032) (lf 7969822190145161576596)) (node (lf 1107986675349635222) (lf 8855274920576303972398) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2089183) (lf 1022408385615937568) (lf 2089183) (lf 2089183)) (node (lf 9445854497302812360920) (lf 1044913185855602702) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140077751713934) (lf 1135009369000722439) (lf 999902483181191216) (lf 8191210140077751713934)) (node (lf 14161600707) (lf 9371972909123995729972) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 124807723745348) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178765) (lf 103364025778196) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p36625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9a9efc911122621e29eed3d10ce14f6e3539348a7b31e2c48e89210fe21f9c48788b526694f5e265851aa7ab064c9c0c3d30f324eca1dbc799065e0f4c1db536d899e134401c451f85364f5c28f846917e5147e9c093d517ce147c60785670f324db29ebd38127aa2f9c28f8c0f0ace1e649eb8bf326db15ac58383db0f961c049b653d78ace1e649eb93810a3e303c2b387990dfe4f4a9c0c51f27014f5e0cf855ca7ab147c607874b0ace1e6435893d387aa1f2a472c79d0e3223945fd53a58ea605441c1451fa74a1e6419783bd0a3e2c1c2b69373833e2fca28fc799274a4dca28cc51f0dfe14629e7c6a70ce14e969e793a4a7a311ac2338038a79f064c583856d265a2fca9e6c78d0f3a4f2e9ba93c98f1a1cec34e87b28bc7169c2f153a58f324e942b3856d0ade2fcc9728be6a78f16b435684310e9e17ba9e2c52d0b354f0e22f93a0a7830f7c3e253bf84f209cc2e948e38b5a16c412d48bb8ca6243c48f88e28fdb1fb445d53bd8a7a02429ddc91311694ee6237846d00711186232846100714ede1e287270d1a1e643d65327a64e22d29dac86b12454ece19783bca7631b943d853af8b5e16c401c53ad8f1a1eda9d5c917112b23cc44a53a98d7a4e9e488891311d94e961e98b0691d74b6c47553a3899614729d0c69326914e7e9cd939d8d2230329cdc4590f1a4e6649087e7116a24743f8890f0abe1e7436f8548a72f1a649cac78d0f654e4e0cf8bdd0abe2fca9c8c5ab0e4e1a242e9538f87a60a6c197879926d923962d5868d2691236e3a9815106f9086e32a821b04e6239460682750cca236c33f8bdd271b03041665375a6ce247246dc6550cbe086c13c827311ca30349ba86b1181e236c3c586950f664e2e48e93798fe2243c3cf53758e221c642e98bfaa6df1c3429048e58caa199410d83cf269d236e39d8253180121ae48288da8fd70a3416d421ba6f2086c9c047e987860ed210dc21b17e61e3c9ba823f11ca21ac2b386ad0d4e300460383050b4e1a5433187b3124624943f487eb11b6215c2f182df0836030c253486ba6ea239410d8bf30f1e085c34a823f0d4e301c9c5886b0ca24dba9c5c2d50cca1954165938585a203e418c48e58e764e12435c21b17e61e3c9ba82170d2a199432a823f07862f3c14687b9124224943f387eb10d6239442b83a505b61bac17f8653079e0b3460680c10cfe2f729c4c8f311cd4e1e06082d084374dd410d938584ae30029c1c52d0a2d086e10d873b27031ac460753798d6a2dc210dc5db26ea085c32f86550d4e086c5fd93790c6e114c39685d88437086c60686a7180e169c34a823f0be61c642f088d70fe2243c9bfc67726fb1e2c3cf5379a6ea085c32f86550e5a174a10dc5a726ea086c10b8695047e4df42f085f126f22fec2f986a7180d4de632f865526f14df646d87e912461a5433186610cbe195426687290e1e15543d387bb0ace303c3d8c78d0f614dee39487a6a6f31c9c2e95377837213ba9bac6b5138e1ab412d50f1a29241fc0e390f0a6e70cbc9b6536f8f7224943f5885726dd4dc6146936f860a0b6a9b6c19307794dae2a587a326d322cc9b3c91f121d4d964798856a6c723a43fc45e586661c3c08d837c85d7016c2f282eb04b50d7e0248273042e08f21aac3550df20d7a9b0c819022b243441b4113822a044c387535f86520ed29aec75302a54b3e3a892cea6b71c043868516a6b34d648a2827122a94d66136826f22cd4d5e9ab9199088e463a9abc449088a46529aac04702ea02429a9c73106b14d469a486710f2e06929a7c27504e60b2a9a6d34d231210fc8ca534d888e110c8c1534b89364d2c21983f9091d4d2e225848ea6931e6414d8670a68f1ab422f8670800300540008404a68b09841379142a687016c13b80909f6706b40d88fb2a683118c338533f80ba113c0485197a34a1ae48cb533d8b5a1e543a4870e90832434420533b8026000411350fba67643ec0d48ea8a67706dc0d58e749113242c44453398412160c2ce53378f1621a443887f10fda243c45d93358a96153436f86410f494cce376854ea66318f43d2890f0fe221a447a83a50c9a1bba31ec63d0c864cbe37783a511f22414436532d899a4c3e3cb8575261d4cae35a84aea653247c43453278fce24820ffc15103fd4c960a8851a8b131e5c2c4532386520d72990c7290d224c7e3c983cf0f5916260ca858926314c762d585d0a6371d4c3875319899a155a98bc13b03794c56494887d87da1fbe3f7887c875b06241d653138d221eb2988c7a30c860e92269c79709a61614987c4690aa94c3611d930b8b56105c2ec53098f320a6c1dd53078f324c1619783b4a6071e3498152fd8f1a4bf43f8890f25ee21ac3f3892126071ed43db86db0c761e7a97bc3a70dc24bda980c92125ff244c43552fd8f1a21a448e83a70dce1ed297dc31d07494be634887290f514bde1d486430f3d4bd62298636a5e71e3445988b50fe21f9c48789210f3a18ec3d852f185360ee2977c189051a152c37683aca5db1e640c092eb85364ba61e192e7865e0eea972c46909a61572971c7130cfe1e7a970c71707161d7a96fc78f03120ea296ec87725b7247c48e52d982760d6296bc7290f594b562ad870d07754b4e266855aa5a3156c26c84db00714b3e2d686af04b217ba318c74d0f9518be317808f0c61) (ReplayFast.packedGroup 6 0x1bdc27a517d87fe0fe4275491d87864bc2459c1ab22f5229619b833508c11ee6439887f11791ede3cb937a8ae70a4411343b98f264dea10dc21b0ae60f0c5e7421b8ae62f3c1dc8c0f0436197432c865507aa500c3e247b3920a22922b9c5732739161643f88728ae71ecc2b3869317ba1e442b98c0f0f6e1614487891f1166161c5f9858f08b22c1c0c4854c8f6f157c2bb8bf28ae71ecc2b3868d17f61c643438c070f2219cc34c857327161ec22b9c687180e1a643d985670d262f743c886730e7a2f9c3db939b0ae62fca3d9c69317ba1e449748c0f22fa1614487891f123a4c143d987b917e51ece3438c070d324eb42b48be726661eca982c687180e4ba4607869317ba45f42c2890f123e22cc48b88f311ce1a643468bfb0b4a1e4433984c1099a2fcc22c86530a9e15241d18569260a4ccc5f3517d8abe45f42668bf2a6671cec600865b0caa4b4a982c687180e4ba460786990f221ecc3468bfb0e3216943498bdd0f222474491891f120a243c47c85850dde13048be48dd91e62372974c21b0cb21954a03517d8cb619642af855517e51f9e329938910dd086e10d8687180d086ea06917d123a247c487821b181e1f9c5f983b9179e1a44606855f0b0945f610d8c0f22fa159c3f38bf30ad22f9c32d865527923004969c431094945f610d8c0f0d321e343db940d0436303c3f38bf30ce64e7a71fc4310bd1239648e88690fe31e343d986e707491f9e266865b0cb215d42aa421b84362fcc2c3821b17e6196c32c93f88f73196c32c85548f3b4ca4487451f8d7a0bfc17b421b84362f3c32c86550a3e1a446068585121e247c43488b30d1e2c1c2c183e10c611a3e3c8818925be0e9c32893328b0b1e44339879d0e321a345fd451f8f9a504210dc7b90b0a30345f9940f0cba086c3e086590a3e06049d9451f8b0a2fcc10d858b17ce130c32d87b9181a1e2c28f86730caa152c459891f0d1d1ee61dc8c0f0f9a4f8a347c90f11c9161671f83b90b0e303a1dcc3b9116a1f9c49088b30fe2243c9828c0d0a3e4c0a1dcd305181a1e3471f851f0f722f741dc92e90c8e1a3c2c28bf30a921b943da458587724c146068e3f0a3e16149fa8be68d1f157c2ba8bf287731ee45ee868f0772196c9828c0d0a3e1e649cc92d317e51a3e9828c0d0a3e06048be868ea6e71cec34e87b0a2fb4c1460693930f731a4c1dc46958cce1c242ad43b987860ee2347d37327b24ec21dcc3b903024c14606917d16e20a843c6851f0f32271c4e28197033e066c5f993af27d215342a8855f0dbe1b945ee86950d1e1ee448e87f1121e504a347c677180e0c443475413a60a30343c6879ea7d3115c9b5c6b50ce14c161e3917d16e20a843cc936b26094f862f986bca6d745f49f043b9a2fa2dc4150879907a20ee296ac281073d45f61e192d526e61e648be936b25aa0604350851f0f1a4f643db536ba6d64fa4a08cc0d281f157ca06c69317b94fa6348936b8f324dac96b8c0ca6d7147c96a855f17ba4dac0c086a10f1a1edc48e89210fe21f9c46788b50182157c5ee851f092a126422b8401082e15445fd86df0dd24e1c33d82210b894dae96a89c7138a197433782a5054e4dac606855f17ba065c01c840f091d4dae32e936aa773117c24752e788a6024296ac79925cd4b463cc92d107764b5419a8337277120ae485882aa5f34d8c03852d18f3219bc15282a725a14ba63c693e89c7f4be471f86650f324ba2a04c27f0c6d4be628f821b25f20ec494c52f98a3e086c93e4e3f9c7e0f4428f821b253138fe5b89409181e1a8498c8bf30f1e4be460693e90a3e086c9cc8bdd1c7e4f0a433c8cd10cd502e2618502a7af14b49eb540984361e64a03c74d0f85501634286cea8071c041da54018d321ec297cc3c725f14ffe4738652a7fb1a943e152f984364be29fdc6a905ed4fe62668554a633067c98c53f78e961f0a9fac78b0e7a1ed210dc21b17e6067c10d931917e54fce3f38910a6331e6498c53f1865e236a10dd2ed04354bae3cc92eaa7df1a1c24a53998f1e116433f93988d2b1e6434a86a116e2117c150867084370f0c10d53eb81ae12aa9e9c417091d4c4e3cd87dc87e31e3c9ec83f1276149de0c983b684371e6410d917da626303210dc21b22fa4fac100879b0abe1f745ee868527a545f6100851f0f9a30348be92770abe2f749e9c0c10386166c2728498a2fb1e6432a865d27de4f4a10dc21b07860a6c28f83d50f3245f488783b50b2e069c37c870d09dd4fbe3cc87010f7a0ed21ecc79905420f6435983b50e021f2a9f3c6930d1d086e3cc821b181a0f14989536b8f324b5a10dcc0f04361e3c28f879b0abe1f745ee936b262a4f9a9b5c68505fe4cd614d83c30d1f030416743f191661ec43f886db121e1e7210dc51f0d1e303499a87e710f24fac3e98c070cee4dac5b883d50fa6301c1828799065e18c43a6821b06f60e141f8536b8f1e147c3cc83d90d661f2c3a58be709864daa9f6c91f11654fae28f868f181a4f643c78c0f276222cc3f8890f27d218ec3d153b18f1e15342a5864727614cd63c788b512224cd2347c78f0a3e1e643e687d9181e301c34c93e912421f9c45a854d08b22f7434783c725ad4fa628f87b6a7cf1ed49e487b70d421cf46008b7117ce4f9621892cea7c70f1c97cc79925f14c4e3949312a7c30f445b852e78536)) (q (ReplayFast.packedGroup 6 0xe94434891f119e21742df83410be20e14391878088eb0f9c0bb847708e9124e26185690a9511d63a394430cf61c6c3c584750fd2124c30b8abb131a279c91ec6a1051a23963cf936711c9124e025929b0b6e4a0223ac747288619ec38d87e90ca6124ca1e85f108e9124e33d85a50f16012c2498475055616dc92e47e9865e0a6c3f448e78ad21ec223bc3e70cf61c6c3c588e70c2e11dc4c68e132796279a23bc8e70be20f9c33d87470e36011c02281770ca6384c23a93fd07c206ec00f801d0b0e069223ac67b0b4a1c6c3c580450096281423b899d051a0c741d2845710d2247c467890f0b7a1e9423a84971475239e1f3923d0b6e50f417f867b008e1c6c3c588e720694f2e146831d074a4de69bc8868a47b50f417f867b008e012c38d878b2032239e3cf833d0fcf246c3f783e88ca71e2c9e5879e892711dc22b93ce88ef28144ce828d063a0e9434f87e687cf214c1f393e90c2e2ad402585d1154216ec4e589990d3e199c33485f1008a012402582d1092628cca22867d0e3a16943c8828d063a0e94434886f123e23cc46788e70b7a194c23b84731a0d0f9e42983e6a0130c741a043e787ce012c2e88aa127d217c44cc85a50b76272c38e8e1313fa1e44146831d074a21a448f88cf0b7e19f4a2945b98096011424c43e78b760f9a2d0c92927910f9e02585d11542272c4cc93e90c2e2ad434f85a5008e01140248e1313fa1e44146831d074a21bc47988e707ce0b343378497146619f4329845914fa1c8c9c943e782ee26644fe8791051a272c18e83a510de23cc4738869123e21dc02585d115421c749f48617156a1a7c04080730042096c2d082010be2169402282ff0d8a0f9c1c28723201216e491e4e13808a0124709532f86520f041ae45a18b42214e022804906220a5c16645a18b421dc64e585bb8e4a513a2d0c04b0ba22a842d0871d009216ec3918771235a0f9489b4771808a01241669451053621a44fe891f063a21741a045bb80961744550871d0b420114a2394490ee1168602585d1154216842dd85b9008a0124a1987718e4605dc4cc93e90c2e2ad434f808100e6008412d804b0ba22a842d280450d8a214c3b8831b065e27f43c8828d074a21bc47988e7247b194c22b84930ce228cc155847708e63ada3b8d44f13961d1c3c1877106f5214e3be85a28b4305dc040807327d2185c010825b156a012c2e88aa110a616844cc944f247a1c744e5523d8be24cbc804d44f13961d1c023804b0f065154804833d247951564e585a5008a012c3b8831b065e27f43c8828d074a21a448f88cf0b7a512633e94488ee301fc00f80730e1e0dfc26085090ee2054a997c04700961df4276477187a61dc414689fc8ee30f4c1f089fd15be1e4418e873b265d1686061808100e64fa430b802104b61bc437c87730ee20dec1bf86a700fe007c039945502a615e42d0545580e6008c041815103ea10cc2564853a7d2185c02585d11542515417f87230b4a17c455a8999289e272c38e869f10a6514aa27c0470092513aa2ac045009250cea1986d4a89f0c9ca275453808a012ca24ca3308be124a429c67d0b7a233c48f885328920b72a28c047008a01241668289053627f43c883a506360c744e5944f872e0d6aa26c25f1b6d50a6a148070a89701c4a1480b4a89301140248289051a511416854478092012c8e25445878627f2709c29b1c25510e35287c4a87b011402486d128671994166525b8d4617aa8dad25b236a16dc925540da65221da9f4c6a70d9d4e4e26684f2a71714ec3bf45d18b561742716c32f06f5174639086210ba1384e1e182d082ef05dc023804b0e0a1bcc6cc4ddf8a5e145a6d5c8f311a9366629d84f09017013c485880b019135963ca879905da0f8a6a6c69d0bbd1fde47e87f700e120f6450820710ea20f2455c4bd0a6f4e4c03841778de61beca06938b0c5a198436a9433286e185c35b8e231b3222ac3be8e2d012214dc0b881771a9a50f47098439007e35940288ddf02ca388c07686610daa0c449f4820f288636ac134833d27b301c49ec8226a8870ad46f754418e3219ec2d2835b0442509ea1385bea87f234c4828914a87b10cc01b831127d31c1c37d825b06fd38b604293e89157388c37986fb286e366407687551c5a11140b384bd113623f4455852aa87705bc048543985ce096aa1bd411281e1e0aa1ac8a71047242c411540f82f2503aa19c6610cd650c602b942f80ba12a247bc91311ee1bba3fcc7f900e150661039419104d22a64548819921a2062a16c31d068550ae03880af285350543fa542791a6241448a879ea84b04040a248018a7e024208ac1151001508e02c805b0705508638e88f9920a23e4377485f9226217aa0fc8fd1155507641a941b9216202aa0cc8fd1071505e44c9415921a2002a09c1f506fd50460bd940f81f60242a06c661280f18ac3675403817a0b3a9f4c6f30df61e04315862d0cd6198418b8091267e015c25453e38a7e1e0a9ecc8410fe94ece38286f309dd1fe63fc812511d220729d8c43b273f14ac9b1c07126c622b29c9d3930fed4e7622281670a5612fc9cdc8ab272723f444d538b8cc21b3a421c8fd10854e265528aa701214dee96e83e8a66716042d0530582fa0242978c15b02d2140a3dcc3a90f721542974c38306f6045c0b7815289eb099c11344ed89da) (q (ReplayFast.packedGroup 6 0x518e22f94618d164f4aa2fc45f0949516633f87a4a73b1a2c9ce54518e26512e33f855f284a51069b487a4a8731ac49ae54258986157ca07c4590a91501e358857f0f854ffe1418632a78311642a6539d8e5a105c98e5387850618da9a5c6b10f854cee3d98500894f198c253533187f210ca992c5f50eb54c463ef87e2a5ef0154a2c52e9807a512a94dc78b28811ee63c887b89f671e2c9984d4d8f164c42051c0570145247e2d594068c7f508c974463d8c7e18f2489c78b25ed2436076939c921701749a543ad8f220eb2482c5a728a1240e3a9932491fb1e5c94d44778f2a11da47dc79527811fa63c887e891eb0144a1248f38b4e3532478c05b287123a6140940e89271e342494573808215ca27ac04109e92386349938691af099c99d48d383523eca1d4c791075116f62d285bc8bbf169c2ef422d808208b2114c041045108ae020822a844f010411344078086101a202c043080910260218408816700f405940af807a02ba058c03d016102d601e80b4828f01440a3414580a205120a1c0510285049e01f8126818f013c06340cb809e032a064c04f019109160298244848f014c123424380a6090a125c053049504ae01f812a8817010c205422f808208ba124c053049104a601f8128824b00fc092441f80aa107a210c05508411ed63c687b48bc3169c2f048d1922623423fdc91f0ff5227648f88d6803723a400d484591d22112402c8e9100920464748810911b23a444e47e191fa1f82442c8fd1109212e47e884a904f23f4413481b91fa206a43fc8fd111920ce43f8832919b23cc9ff48c791e623c21fbc90507ed2316482890290c3241443048c1920a234a43ac8751189221e43a8886916321d445848a190ea2282447c875111d0a56466829491072334470485b919a216a426c8cd1099211e4668846910324344604851921a220a416c90d10591f7e48587de9093242c46347fd92162122377c8fb0ddd1fee47a86ee87ef22041fb429590a20a52038c7fd00e11fd63fd80708fe71fd403847e38fe601c200dc7e300351f963f2801a8fc31f8400d487390e621fca2ec9290f61516e2b68189074e1bb43c683a90ca21b9c32487b1116b248448988b50aa10e963c883a4874f1e441d343ab8f220eaa3d2c78b0f491e8e3c587a2a5c71e2c971454d8f1e15322a8c78f0aa115263c785488a971e3c2a5454f8f1e153a2dfc5a50b7d170e2d285c28b8316942e045c58b4a17129e5c6872795510e3ca9442a4b716b492d53fd8d0a235299ac693266916e634285b8923b1e6448e53f78f2a4ff29aec79527ed4b5e02c935c85d709d417547938f264b5a9dfc5ab277d4b963cb92e4a6bf1e649af425b80b6096a219c05d08651f1e3ca87c68f8b1e543e247c98f2a1f223e1c7950f851f2e3ca87ca8c631e5431845598f2e15622abc7970aad0ef63cc83bc8abb1e5c2ae45558f2e15522adc7970ab54fe63cb93f8843f16c410f45ef8b5a17ba0a9c05902a5036602b80d88ba716ac2e945d78b56175a2f6c5ad0bd917ae2d685ea8bd316b42f4423d809208f220cc04b08310ed63cc83b487771e641dd45d58b5617522ecc5ab0bb11eb63c987ac8f571e4c3d547a98f261ea23d3c7930f4d50ce3c59432a38b01248e245d18d021742429c68710a51a563cb869491c7016c47147df8fbe006aa2cc4391155028e06c80a3014a19c2a2bcf87039244a21ffc4330b5e0ffc38744d589aa135c01c54558cd2199c05593aea827504c1bd5453a2e648ec1f29200a8a31a742f0544f8dea1bf43bf54498e4218843bf5447865e0f4c9d254338f1e1e346684e3f8e8a1a9c2d686171c7d509e02e8518a80f16c4334823d05994f8e39193e2a7970c5c46a53798e761cf465453258afa4c9292ec39b24b91e2614d83c303520b3a3c3c7870de21e22400c54110014d9e0b8816f0f054bee35392dd88be12aa94dc723099a1c3a92ec399012148f63a3862d07321e028e2c079005208f286fd0df20be074c79351378d4e501a2d0c87310fe16827e8c78b26f123963c588e488eb011c02584749b331c6433d937c8f3f16b43cf48df85360b320bbc85302ed11d629d84ec82ef05dc38486f5008e012c6cc43e7808a0124168417787ce012c2e8817708ea237c70985bb0f1626dc4bb89a10cf61c6491e48df8e8e16ec46f89d092231a9c2564869a5ba0faa42bc82b03151e863c587a08fd30a3497d479f8c2e1d0c92d447587ce1e2c02585d10e8e11d47e88e130f3e262442b89e48f3f08041f3867b0e361e2c02280490ca61e7c4878911123e244c434887907da0bfc16687e905124bec4f34fd182ee1d1c46f804b0ba22a940bb874711be0f9c709867b0e361e2c4ce93cb140911d63a383e70f16012c2e8817708ea262446f8aa510ae384c4f248578d42012c2e8828d063a0e94437887311e621fc42b892927922a3430b925b0fd23a4611f82ff05b5237e2bf93fc91ab1a9c36a47e98c2e1a8c368447787aa510a23ac3e70eaa11d423b867b0b4a1c6c3c58047008a00ec024804b0d6e194c89b91c51fa23a443cf815f01ca245c48888f31226235443c85bf0be2110ca1e82ff07d20e1c30688df11c223f446688030ff602bc004807088ef0f9c23a8e130e8e11dc33d85a50e361e2c3f485f1284d1fa635286ce88ef19ec2d2871b0f162674502828d063a) (ReplayFast.packedGroup 6 0xeea986c69326195836231846d0831520649289231b5623142df875d04425202b05c23b0d1a0b2ab04c8d111d9555eaab8922ac0f180c2df96030eb9581630185bcac072344480549fa93e241ab00c32d025e0d62ac8c2d3059e08ccac855ff899a532a1f8c18107e157f637f8784a9870a6ca6155fba5b61ec24c0c97d13024b445c455f9882e13caa6dc68d29b557de1f08152abeb18b40bb8090abe70cf41135347a68e10caaf8c11b02321c3aa73c45f0d6a539aaf7c6af05ed57b6aea87e2abd705c42878152abd3040409355e78c66537c31c44918932196c248483d81da20f425b55e5866a0a941dd55b9886e0fd409295b90809578e2ee8244abc300dc20c872d2bbf08d4aeec68d0ba5576e076889b096d5766072803d02be04ac40e880525f2575e00480b0884317741228421111f223c42755d590461ff40a18243038a0b5406c55d381ca00f402881010ff1574632e866f0929573e0bc80f325cd12b61fa8404894f129c25655cd8d561f2a42dc7f510b60c2aae5c4052b93221c40455c78d6219c2ad6c84310960844ad655c586320a041418786ab871bc437f84eeab831d343e155bf8caa198c24a55bd8e9a4d2aa73c69329cd56ee0ea956d8a8a55b2adcc887104156de0b19578ab6b1d343e355b3a65256c643b83eaab5f06dc166480b8132202aad6c2290be6091a9d4c677275156ae21e87f6ab53023c18c55a78cee569638d937ca6df1d4c0a8936f2749568e3a886af04b217aaad0c8c710f5567e32d866f05955676348872b8e561eb21c0c269008201440ad92f886f30e043808378ab370a1422a877d0c715666108806700d221344338847048e0e442fa822aab2f1374271870e823b047438755958d5a1d442f5559382020492ac8c29d0071216640d8858ab1f024c057558d843208f2ac5c5cb047956262e68638900f01b4035806f044e211c40f88072aff049c00880ae802f01b40358013002e55faac3c8450451561640280b4ab070db41b1870e86e70dcc3875581900602baabfc0af2afb5454092557b842208a2abcc103024955de40888caaaeb23d44128819024955ce00880b0aae301b4037822b2ade04aa41fc2470ffa20faab7c847103d20be04a882eaa870cb401c480faa86203a417c0c92ade2032413c109031a0514413882eaadf5054058556d812e02bcab5c18d10561ffa3f8d2db26521fc2ab4c70b0dfa0dfaab3c7912aca233443789250fe1559637186eb2ac74e54ab0d3010749557e13d823ca7534ea43d25521a7a25482aaec74706f54b9e02592e6aab7111407688aaaab3117ca525557918a1d72aaac5692965554e31d9394aaa350fc2de554f8dce0e92aa6c1090285552e07080df229d55260ba834d073d551e04c80c8aa8b03b40718f1aaa87209c0a14fc5807e010c0208fc489770a5c17c44b5896a01ac25d55418ea217baa9fc6a1051a2392a9ec4451c3914de020825f0a6d54ee1088246aa7338346da85dd1c5154de07a82ed1aca028aa9ac8470fe954ce26a851aaa631cec9e493b511e554be380870d0a3554b60908038aa570a3416e533188964cc2a94c73b279251e4a93c8c5124554961088226a6371e64197931aaa270cbca895523824e206441255218d5a19c214ac2950fc9547e35087b09e3f074c78f551d90c20d0aa8dc26b25f1546638987a0aa2f0cbc1ea94fd29fd5456402881caa270f4415083bcaa230bfc1f7550f8e6a1ed2a76c74729d9543639e87b4aa1709641c1533783124cda16fc23f05bd5426a0b80b0aa0f19fc3d15505822e054aa35c39728d50ed614d83c30769540e4938919275a1ed431d86db0f49540614692dea9ff1d341ea87c4a9fb19941de54fb865e1c3aa76c72529d953e6398870ea9ef1ab43a784310bd153d632883aaa9e71a849d6546b864e51aa47dc74d0d6623eaa78c73711f153be14683aca9db0e5c3c154eb852e0b3aa74c29705f5539e14b8670a9cb039405a538b8e824e2aa71c23b06b9538609d9352a8df1cbca3752d38d5a4b4aa6fc7430bdd537611d8354a88319fca2054db8476174aa6cc731027613c2a6bc5f10bd54c36396930ca9ab1c6c3d050af838e42baa69c2ff266953463fb880ea99f19bc1675337a66e0e9aa66c1db106622f2a65c731027613baa64c4ef09da1cb420c54c78ca21542a62c4cb09dd15369b4854ca98708ec47054c186520d62984c3c3261152fe11d94bd8d1a1762968c19f25a152ee23194a4a973231443654b786521c3a29bc537097152d6056848ca9671cd438992f2a96319ec38c87a4a6bf0a6c9af54af854a52b6153936ca95708cc16553838e9e10c42659382a953118c9fc47b7a7f2196c3db54a78e921aac3e154a58d26030424a52f3a5e6152432086470f4a4dd43d854a38c761ec2a50d2db0a92191c3d8549f9b5616f2a4ec5230eb5526e9ba937ca9330c74a4a5497838e140aa4ad37d29271e741d354918d561d242f785e904f218e2a47c20d0b45523626584eaa91722142055489a7761522a43c405110e01c2a42c7150b79520e44e88fea9030e141ab547f81420362a3ed3f3120151ee1428632a8f31c542fa875ca8ef0f041dd547585420ed2a39d4410a9921ce439945aa8e30c741d3546f84760d5aa36c46927f151ae3928358a8d3051c41187e2a8cf1cb498e5465882e132c296872d09d5)))) (q (q (ReplayFast.packedGroup 6 0xcac01c482f83a220bab40c31d0fd25a041a144878cfe11642af8486a96f1e64a5b576187163664a3e9478aebf4c249a4975d8336065c9d742e585ca5d6e07a80a2aeb34e9c35f5757860a1af2baac6f70dfe1e0aba9c6830771203eb718109101d0b7634d82dc8a0b14040ea8504aea31844ad1574f97824b3c676574d92524eb2ba5c235043d51d61979474ae931be41be57478e261b62ba2c6a30bd15a7e080969eab27055cac952d7a5ae5b0438757438a26054a43fc87f2dd114a697c88ad0a515d06a0a96feae7f1a042e9573d81fe0492210c0d905aa108208fd6ed0865047608f811cae7711fcb9cc0952e714c2e345930aae730374058573786660482b9ac2b10ce15cce1088242ae63010c21f92f8ad135a24058572f889a0242b43c03d01da05640e380512d0e1f8ab96d2f90edb20ec10347658eda1d94af855cb838e081a169c47b2b965b72164c2c90cba0b4a444c889083d5cae2e68634ae5305f4b825727889e10cab92d65d0479172e39885caae471bc41b68358ae4304040ab881b024955de0718545019255dc2b856dd81d25b72b8fc47f01615c7623f96ff812e02c2a0cc15f039e5c4243fc89b113221fca0a96ff0872107a0a2c159038e50640a2571b899a156ab4fc1572d3d5c6606e882eae2f0774a825715abe2054ab89c37106ee1c3ab4fc125102e208cb4f5711820223620f3c1e72db55c3e08781f102a55c361b483610e1d5c2e13f933eae0350544289700902b2054a0d88a1106a12dc0368206ae1313342ab497592ea25cc048570789fe55d2b82c285073d5c0e26f84e72b055c0624184052dff005405855ab80aa56aab7ec01f004e02421a8c01d004a02421a4c35106921c3ab74c439096d07ae0f596e8adf7006400884832b9602c2b7cc48301610fee1fd8418aae7226c44c881b282a55cc09356f78e8a1d0c219484380aa0fd4a43422980de005c1148843108a200c40e80af00220492b7ac34904795bce1428634ade3073cb3f56efa6625bb635685eaadd7057cabc56e98a1a5b6ab73c7f700160492b72c5cd08315b8e0e995468ff300fc3fc56e1807e058c22287f8adbf07b4a3f56dd88f602c2b3cc6872cf15b6e0b89504adb3011407b8090aa1310fc071847b012a542425c488b886e0fd420f840510a2222ab6bc6b10f955676389937ca873162ca1c43cb87965672251c68127d10bc624e84a30ce10b9617282f10ce15b5608195b8ada707aca8256d182060cf409356cf811602342f38636ab13114cac445cb8b960d7ab66c1710a1a054ab65c211108e089ab64c053087a17743fa884d048d5b1e020815d00a21124a8d414382b204240e3941902855b1608196c382c604944548526ad83144408d81528457097c108822aad7f0a1413e85d2ad7b132c297872309e155d60ab810103aa55d246cc20726c20492063c099018d234646888d8a69f4d3c478837c9b7b36f41f28dcead7702849d756af8cd25abab5cc3972d055ade02c805b2ad15ad605580f501a60c62b59d6a11b9d5ac606f8d22ad5f0b44b5182cead5b1ae46c6531f8d221bd498f56ab82ae5a7e0808142a89b17cc6404e07ad3e381c21f8e1c9b37366ca268da6ad5303c404e80d8ad4f0394b52c097015d5a8e2d585b12abd5a8669d833d1b3d366e13582651b355a7e22384431bfd5a76020826b088e014c9ecc21127b15a6eb4d87f29a0f03940768d06aaff1fdc3f98803103255fab4dc81902555a6607a82ed06315a5e32f8667094937261a796829b6f5a546e482611b6d5a5613782651b59142e226850aad17039404b968aad27233443783aaad23021c042839ead1f0234047839ead1b1ae46e35435828a50d4293568b815e5a2608a8206ad0f208c0a156858b5616b41428635011a0e7ab41c5ab0b6259c2712cdd70eb23892b40d32910b959fe0ac81449c57390471587591bb959f61c58bd8acf716ac2d8827f0479152e261854aacf30c5c36a56778b5616b4a3d93ff2cd9220e44187f48a1716b42d7850b086559a602396688b4316843f456759bb60f946e4567382fa0244140827d059959c613e823cacdf360c6be833d1a6159b66cb8ddd07ca372ab35c3110da159a6088809f275d599e046808b0c65599645e8585074d598e1e787270f5906760ce81990071163e358858f0c61598634c87352729536e39794daacb70144b2d8f02a6c74d8c293565f86be5976346931cacb7014c79f83751ecd59667a683e51eb10dce96b8372acaf08f41af827f0bd559562ec827f2639594e34982d0ac0b1c54b02565181e651fab27c4c30aa159361ea8630abf757ec47f4811902220c2a7cc4cb29f11b66a4d87b08daf1b6432a86d6ac9705b40a95649a6d2153ab23c7a52c8b51f43ad56438bbe1d6c20d85230a2d590644e890eac7f245c46386baac7b10c43a7851691cf1cf4473563b8e8e53eab1cc68d059d58de301875aa9f71e64a7d554385320a74aa1530b8e5a4c2ab1ac58d02a21462b19d6030eb558c69ca8649074958be3ae88c511dd58b61c59008ac57180c35e56298c9a0e8c47b535d8d4a4d72b13d527272958962bf94a6ac470e2c18e88f712021d72b10c5770f85587e37f84cf0efe58762298418ac370624a385619a81a0fa2b0bc7950e9a5856193870eac27105c2e856118be24e72b07c7cd077152b638695e5295a) (ReplayFast.packedGroup 6 0xe2c2ec4472e5957f637b95fca8ef0ca4a3b585b888e1fdac2cc7430bd1615e37c87010f096156c018ba4b0a7074c7be54d1aa8e0594a6858518be2568a2f7c05b00ba17bac27c66f059954ae182869b307254ac0e483ecafe71a5cbf9584d904a20b6416818ab097600c5b85849833e5ec2a0bd417096d611e1e192d0b08b085c12d58438d2e17ec39b85e0a83b0324a0e8206ad13025c0729688a6c34d8410342df8d561d2416f85eab08317ec39b875cafb70f54bed54d1888e5342c0dc5a7303560fe0c0820103791f9642687e4b07b0cc4bdf583b88d25c6aa85c3dd2a1560e614683a8829305240bf58378a46166ac1ac3c9018257449f356bfaed61b4a397c3c90e5e52fca6d823b29c651bcb5f8453059202f49aa58338afa05440fc5831866600e2c17d6ef0bd95ed635a84690aea136c14f97b4b05b568c662582b8a9e19441d458298e721d72c13c75104b20dfabe6d5a32f9a4b3ac12c36505f5608e35a84a4b0433ab423c8eaa811702340458638b03f0f74bea581d8c9623e2c0dc73f11f1535e9b288c705b61af411f94d6b0330304adf5619851a0c14b0c83a4af6f0cacbdb58178d561d242f558158d624b72c09c791116e22f447c85850c9a0eaac08c1890f71603e3fb95dab01b02e40df580b8afe5b5abdbc2992f6d602632d866f05a1601eb0484010921601602480450591600e35983df0c6131ee33c867518f5600622f8494ac5719d4b1557ff806a0692bfec11d0349538e39794e2a683493423d8eaea1131a149a04f47a2a23d1c0e69088aff706b4168519b84660b42853cb5b060a2bd2793cf2720be07648cd4f5f9ebe429c0e88ef49ebf073c0e68f5eaff35e648b2905103b23c72bccd799213a074477957f78182070abfad0d522ca0754828535f877e4d7a912d225039e42221f7c87b07dd5fce2fd86bca1df47fc0e590eeafe333c466d85f519cd5fbe3018cea8abb1bfc2ae56078cea581ab04c6750c065814b0486bcafdb117c9f557eb8d361af2bf4c7430bd542967ae916d039a4292a3ac3d128e95f9e03888a1096d5f965b0838b16155f8e02e842f0071236e19788db288e09dc12d57e18be633baaf7c2592bdd542e3a8950aaf6b5ed42aa57df8bf6335abeed6550c6e4c72bedd3070cca18c2becc7370d2e17ec2f094830eb921fe23f887eafaf4efc2e992f50bb15f562c080d703f55f4e2b793f4a7d71ad49f543d785420f5c1de57d18ada1ed2be7c56d2759522647384c30ad2522449057cd850a113c31c57cb8d0e1b52748c6a30da63a4492d54ab853252aabe4c16f02a55f1e12c87512b460dec2f897c5870a1d72be1c10f02a55f060608209037d5efe14f8255043d5ef66cc890f26524b6c38c867b292a0ea4373864927295eee33d87190b7d5ee639a871310f221dc9f992db2aa64df2ba3c69b2e8d156634380c111c21254119846089b713640ce85570ab2136c2378038a963095c10f44d989b211b42aa454d88b2157c2a694b0af6f08cc10f57b58e1219c2bd9c1932f630ca498457af8d4e15d425557ad8d0e5eae14d82caaf53180caab9660ad270a3434f87912d255e9ea7f86652f29147e35795a304b217c428f57a5a9365e3e48786492f1d5e8e14b86870ce15e862b68189275a1ed432486470dca1ee29f0c30527c14f6e343846927b5594e19783baaabf1a4cb29955f059d4c563508305262a4eb2a39c4590abe51cab17d62f0d79526ea4d9394aeaf56943ce87e8abeb18acafa55218b5a5482054c66b01515b2e13496caae230564b88487f81d221fa421c43710855b2613296c891b3057c46c55ad84e256b2b0fc4dd2c3d556e0b3955a87ff01741ff52ef8f224bbaae4c43f2b9120be072882eae8f19dcbab480f83a6203a0a2c109028955de04c9576ae031cd4ba3568782125a1ab14c0e52e01572e0ac95caaba70564ae9464f8c9e58a2ab2c6452ac921ce2b68872923f195c48f577588925dd2bb7c1612edd5b460b096d0abe7057c09255cf850a573aaf1c2652bc5530e13495f2a8f30f04a61538b8e6e51e22d4c7d127150fde2d483f6ae5709fcb95577b84fe5deaac5c27f2b155bd613e96f4ae1f05acb87558984fe5622b72c4532dc9549612f9524ac0b19d4b0256638d12598ab57c6572d5d552e071954aaa8b03bcaa249058e76241247ac15711e923ce39d88f291e309d447844778e9a11dabc3c0f12f0d5e7e3ec9752acb7013cb2d458f87c2163aae6c7492b9952fe39794beaf3b1ad406b82fc8153047405481a4af370c14bc95799839a073c7aa5797860a1f9cad3579587aa4c1abb1c32d2ec5229623088a5032e0eeab16c7172c595e4eb0c87e8a9d70c44a7557918b0a246c3d0578fa6520e92bc6d3270f615e2e31d86432ac54c161409304913f0a0c31c45d78e5a175a123d7270bb612dc123884d113d5cae229972aab9303a423d840b2b9202d2bc4c4e109d21c3abc3c09d0d6a0362bc2c05102ba1fdabc1c7210ba55e063538318880f01bc03480b52b92101abbfc5350a315df635a84a8aef7173411e577982d21fdabbbc6870da55dd60b487590a555dce02188850fee003c202577181ea51fa257c6650cde12ba00bc017100d5dbe19e812aaedb524431740c78392031abb5c6550cca0b2a114c06d00d608a2bb4c02b08315d9e05480a70ce15d96396973eaec7)) (q (ReplayFast.packedGroup 6 0x14e41899410b2f365b458a86992f9e24849f995a717963664cbc597d8be265f2b07c6912c1d66061c587170eb965fe34c9488b2fb0e14cbdc7470f0965b6990996d189565e69868c3cb2ef04ecbfb591b922e24546d588c5323565b6cb6858f189965d63a38782b2e714ec2d1596db2da65beaac8c18b2db65b4cb78c3d0e3265a461399718ad2512acb7d969184e1cf42c0932d186615a4a318c192732157ca0092c9188e1f6ca288c48b2db162461958cd8fb65122b1ac72d0ba54f4e340845f27a54e966cc8c3d13ce27a43d0871b2a862f2a9b7d32118950bee18283ec814f05443a9858d0d6a035c1ee81ff03fa63349b78255049e4e94a9996350a36029c212870d05f623a41be53a582f6024422684a6a6df0f742c6936f274a5e7421582a33061633606b86b501f66332cb5c425094d65a629684cb1205646ec8d99271879659e2f88603273a30f2cb2c4cb0a5e146acb1c7cd0f861954b075961aa4e239a9ecc25f27b15e0607a97812eb5657e228804b00ae03d4982549f84225b223c9d38b0bea527a1e2c3c50f2520c634286d28317105c248401b803620c40c548a58d260a6c1e188e10182105c11a88a5092d657609d995b8e620d72cacc53d0b45655e2b5944ab2ab0f0409d99538e625302ca8c6a728094dae150936a890f11042228486b29f048c279594d8d0a1b52ca2c6870d520c4436a5543879204eca5f994529c61044aa1594b82021fe2b05c29706220f24b05594988b22332c6ac5ab31a942263cb9088aaef075cabb59478af24e0ac4bc681312d178e39d85e289331a1424c41a18cd2068263dc67718f552c619894b0ab9f015cae745a98e4616a23d3c7cd0f4d5bd610c96f4abdb014caf654818e2a5202210c2650841651634683c9027652fc11d82d129c6104405c9762ac0717d4b01938a8f271a443c959438c1e4e72c50c15f0ff11e9e2bb99430f4e628437886632c41650e2bb86550cb66506b1086ff0aa964fe34883b8b10f1d24c43593d8412160c2cf593b84fe0d52344c68930f564e630785d4b26f1a5c35d535d8fa64d72c9acb550bf62d6a9aec57b26b964ce14683a4a927524c3d042b98e9e0ae2c88c44926c5580eb019910b2630c44bbb54dd82765372c97c3f9083153d697f93bb29e964b6396965cacd71a1c354966a819f033c07e592b8d4e12a2c94c6990d75625e3519896aaa7240447f93f325b6554ac93c72d273a105c2f8949d09d54f7635393dca86b0574a1a53bd8e5a13cc2778415277904e639884eb09de104c09c592589de13cc29c8418a9eb53d42a85923842e5deac90c5a50cfa6472c8fc41909e564763c886a1051a2332c72d8e510d9646eb0296370802148c27556378e2a58dac8cc8c5314d645e2c0859eb22b1144279413982720242c89c40109e5644638a867d0b7d643e296990d8af21662c85c3c916e563ee35a98faaf43516c98097a0b21315bc64d42f7852e1aa418882f6b20f132c29694cab20b161449488710fda130c2b487b13207191c2a859018d520be2c7fc52d0b3963f633782f8b1f7035c17c58f98a5a58f2c7bc575307663d60d5859e857310c429042a985520ae433858f38c321d3c35184290bd163c606982fa83f7064406981fa88cb02ec2328494ac730a6cb1c58ef8bf623cac76d78b2935637e14698e8b143637c3d3455d8b0e11a42ae98a0b1d71a1c36858e9874a1e743d258e784fa5daac72c8610681638e33b87a4b1c3012c0228496aa3b547448a58df8dee1552b19c6032c665812c6ec5fb0bbd636e39a9400b1b34c9c47358d78d32239ac6ac5ad0c5e3902c33c75130cd634e18e8344a92f15bca4b58d1863a1cd4ab1c6a1051a558a19dc5bf06761d72c67c33b0b7d1cae1e6872ab19b4fac33782fab19706243c894ef30266326436981d0aa14cee99d8922b18f199416757018d425c02c62c6812639630e34382ccaaa7554c3d258c1a5b64ca4b1858bf8bea2412c5ec687059d178e34e85e2af4b0c74bc597a52b4962ee33a88ccb17306f40e1809f03495a4e2d39692b16f0cbcc5ac19f261160c61989830b16749d493f8759247562c639a98acb15f0124023835caf8705acbe141ff87ba07fa377c78d0ddd23de3c892ff11ed62b63509394af8f0f74be3525b8ea2496ac55c699315319dca4d58a790da629a377d5650dde23e42c298a7924658c2ab2c64d2ac962961e09474af235e443f457a38d525e8ac51c0bf092956a604495a8b143161c9a5589f87165e5ac4ec38b2d01626e1f087c58e9a1f12a21c74d07c2510ac4cd27d1ec2076485548f7b0c223dac4bc60f0da562461e49890b12b1a14c0058939ec642c40e6917ab1230c4414b93e6b11f0f24194829b2ebe238411988a4b11b0f84318588b8d625932c44c29b2f2904d61938135072a0d62c43c6ab0bd15fae18297eab10b0e2cad987e8b107163c57858818b1e2c12c3ec30530f961fe1c5979ab0fb1a6c35f587b809601242ec58798e96145ac3bc0f301455efe11a97beb0eb0c9ca37587388c61252c38c14f09ae0482a78c60f2b45068e2d394f083431bf419783d32702068ca1181a1275d61be0b792d4b0db03acc35c26f2e5961a622485288a3f0f7428f57ed8b025fb2c33c6ad0bd151be1e4946eb0cb5d8c387586382ce5a2ac30c64d0dd60e92392c7470e4a0e5c3c2585f80b6) (q (ReplayFast.packedGroup 6 0x15c03c807b13f2278435389f10c6e17eca2b91a493c3017402b89e0a83b017402b86ad13c312a4679865b13ba0ee42af8a00892716442c9856700ba015c29185790aea15fc4f089e3140e130c24983130d5a17bc25487430cb627e41dc94b31401124e39f8567004e009402b80590b0215d42bf8947034a278c50390df0d3a1ec424989230f66525a9c0c6a70cb61b3a678c6773346567246dc3052b4261f230bc61730b10ae6024970a854f05442c683d3270266ec15388db09aa0ae2672c7232635331e22d855091fb1d1c47e4c87812a5072627c47f2e31301e02e972e977319bc32e98e096b305bcb694ac18986606a55fc73d320a516a3d3cabf189e2ee46038b590f4e5e846634abf878a33c45dc87a7198e301c5ac856d15822afc67293991242321c9f988a5338d33ce22f84a8977333cc5dc8c4f19b30f54ce74bb999e6301c5ac874d339e0f7c5dc8cd9280d301e603858f19e565de35088e499571cf4c824c07a64233c49c78c4f336665dc603871b063a1bbc39e9969195565de3d793210fba33c41e49279079208243d38cc70abe65dc64347b78abe51623d3c5750f4e16245ac47a7ae121edc67887a719e6067c627818133a24bf23dbd9c90f6d67462b799d0b3935c240c0858916b21e9c0cf8c4f339267462698caab39333cc2b7873d0f6a248497f87dd28e20f2c603586586f607a41bf47a78aee1364ce49709030213343d38cf108c6321c33f86630aee2b0455f874d0f966194603871b26fa243c994947107aa313ace4c57727f133665608abf0f821f346788cd9198e1334a5484d90aaa321cc32867f2eae301a66cd5010b0a246c6cc99c919b2157ca318c86b39f1d34c0559c98f4667243d059cd8aee136ace5c4cd2581672638d8c070e32336433f930d190d33969d687b527921a8439e8ce517724f9465559c79b323362a7ac56909866414a7a83ab124219243d859c5a7924ed448259c390c2629ace0c31d0e3663a2c32c7310f2e199c23798648f871bfc2a987c2b177095caa04fd18b4a62ea05dc4d126da118405d84969177169433d88bb1b313ece7e883aa8dd31ba436e86e30dd63ecaab0c5ad0b5618d2472c8e533821b84ab059c1a72a1b6c4725631863a58c2cdfc7ed124e22f42c2954eb37b0c743f4871b31c966ee19a82a507793e4e9f694249dbf3e4c0e68edeb37342ac0e68f60b36f3d3c0e69090b2074b6c9f684c30ad2640c47352f3898615a439e92f2a96b19fc22c855f29694d7ebd8819b032e4ebc1df935f06521cc43cc995502760d74119936d2e1966d604f8038b3671bb437286df2f1f5e2cc76978f26f966c63988049008e0d6aad0d5a107d91cbe346872eb35f1f4c9fb405f90361f8402f8126907f084441f9524a7b3014c9ec59ad898606242a8538d8d264e32a75c68729d5590e39b9642b357118c24759a986121fcacd3d2130b6e46b2cd2c5f511e5127612c849cb347243c96d9660b3431a9c252599fa57a165c8c9599d8f66502aa50d3ed29410bde12c82f6b33710ac25257af88d25ebacccc73531b6549cb1b57c1ab462e7ab10cd99121e4ca496d954ea6eb4dd49d6554fa75a1ed4324954e893b19bc24e82fcaba31f4cb10455981825f04ae8818f0ab15cb6076972caa4704040ab9522b32f16042534865908a2192ccac5f316a5664e34c93ac97972f2ca2c59918ad65092c9bc5f3326d663ec1c879d2b3960663499818b31b113ccc3c27f0c71623e3648670b0336064c47598380aa014c2f1485790ae205ab10c6a52c415e36bdc83eaac8f1cdc33b85fb2c8d590633b98432c821e92249c5692f1a124acbcc3db0b061f1aaabc7352aae636acb7c6b70fb965b648b88c72e8d659e2fd85f319bd311e29d87230f05220e3528c468c1b220c306591b8d621292bfec699280715bc39e87b0a6df113421952c188d2161c2aa4c4d8e8a1e12624c40109d5311e34086210d9d30f6343940298675d9cbfe4c2790d2543a60cd5152b252f2e9d3987c96fb02840d24b15826e13b2189c31326dd27a61c583e88627660c6198c47062665b458a89e90ace15b42b58c4d184e1f44624990717960e2cbcb980316f927a61898c3d189a1f44624871332de2484cbc8917122a243c44a886127da27a460c998728a2157c22c8c270a9214b4c8386ed09924b045e5848707165b0c1a149e9862630f462687d1189265bc480997911da1c4c6198c4713d22f2c1c599672e8e1d745be8739300615ec61349e986261f4462485431866311ccb689e713d2641c3988c270e72646c38684d107921cc409d835d06b262e413e859704160834048841309d965e66248c33188e19dcace596f9866311c33b8c4ba7e6567261ecc33188e65b458a86992f9e4e64cbc8c1898670c4ccb68b152f3e1f4c3ed8c4b189a312439a932d186615b461e97d086270c4ccc14c3da73265ba189d96d162a64fc6258313187a243c96d8579184e5f4c2bf8c4cb30f661c2b3996d162a157ca128549184e1b942bd97d11899662e2bc97c2b31319fc9d2c55f0f4530f6c9f8c4b187a30642af93a4987b3664060818b1879661e32385790afe309c4738c4cb30b0f2498b4313862656f462643138626660e9968c32a19f3e140e690ce862765b458a856d0f5e64fc62589e713d24b2494c855f07c630643499979188e167c35485990daa) (ReplayFast.packedGroup 6 0x16b42d785f30b6e2af455d8e0908a21064c51925c83d307a434a824f0b5a16bc2d5862f0dfa1bd43c185352e4e197c333966d0b261292127d31f0b5a16ac0f4862f0eee1a54b5b81990dfa1c24334870b0cae16c42d786f50e060e442ef8adf060a093c5e145df833207a434a8703072216b42d581e90c5e1ddc34a96b703321bf438486690e16195c2d885af0dea0c142ef8aa51762093e27784eb08a618cc13f8279049e0b341bf809d021e00e22efc6770be21c2437a85de8e0716b42d5862f0eee17c438486f519ae33bc33a85df8e3213ac20085bd118224546cc43919b7616b42d5862f0eee37140b487550be21c2437a86970bbe338c33a86bd11de13ac460886b080216f42e086db0e3a09a42f0839110ca54922efc6971b7616b42d5862f0eee37142f886770d7a23bc476886b27e64dfc36d85df087605a42d685ab0c5e1ddc3aa87090dea569c29588af10ce0e4412e863308a613aa34ac5ad0b5607a432f866705064ffc6d3844f095117e6c6a83538b5a0d4a0cec19d0d290ffe0d78131037251521a9c3530c0617cc67643538b5616b4bef8ce083d31bf437a85f9263e0d4c33486570fba0ffc0f482cb036a59b20f4c353263e1f741ff87032d6e011c08793af0cd2195c0f480b9036a0b420f4c5ad263e1f740cc8e4106a60ffc38196b703d205449da8047021e4ebc0498ddd1b5237b46cb82bb040a34446fc80af06ea200cad68db883d3043c02397c30f5a37b415d8df92e1e07a4a2a47adacda078c6fc47038dfa19a438586570b5a16c41be956911e20b2c299c1b905990ffe38586f506b616ac2d68e411b5237746a5833d288d0d4e37e870b0e0616ac2d685b10dea0d4c11e835f011e0dec1bf931f0a66045c0a7814d07fe1eb43ee930907c639046ee8db91c220b54a59453380925adc9d780b900925adc9d785b10b560d4c37e870b06be0dfc1bd823d2d465abc299945503e203549a754b3a88e0e2c2ee974ea69f197c333870b0cae379ebaf83e28bef14d43c245338e161bf41bd83b10142619412783e286a70124b5b870b0dea0d4c1e483591a1e09ec15b931f0bee05ac08793af1b4e51546de830f0122064437e86f52f8637b43ee85330f0936f637e870b0b5a16c412d837b30ca0f8a6d3c0f51b4a0c622fbc6fd0cd21c2c32b85ad0b6217da6d2c6fd0e160bb4174837a9a1f1c2c37a83c906b219a432b82cf036633a66de8d8498933654b568d808f5b1bf437a85f886a70f046f686f529821c2c33483bb022201240d086fd0b6216bc1a987850a6a5f0c0cd985f2ad10d4e32b86f50f5a1f7217cd31f0fb90666566819918a62b44112c65f0cce1c2c32b975e833316ac2d686fd0332089417c8c470c5d08962d58cdd044a1c740cc86fd0e121bd498f8cf50fba0d4c33d937d0f0a245c2f88acf9b56218e62485bc8bef4d3cab443538a761f72112c1990dfa1bd4605822506a60be42fb85f98a761e122fbc3cd0fb90be62d58cdd0b5a33a437e86f505f10d4e60581990dea1c2c112835302760d6a1a9c5ab0be2337438586f506a64c7c94d8cf4844b1bd40cc870b25b106662d58cdd0b5a33a411281992c8e302a0ccd31f19ea0ce411296af2d062b4456686690b6216bc47080b9191600e46f3855f1996066434a4225ab425aec1cb96b907364c7c2d58cdd0b5a33a411285f70bf2302c15d8ad1159a199c3848cf5159e06d40d588e90ab6332c4318d0b1b4a16dc7014d0b8e121bd45dec45109dd2b3e2d58cdd0cf60c7438e838515962b445678acd0cce16c42d78bbd030206bc0ce8ccb10c6342c3d28d451b220394487815f26521fdc1d58803052602ba5dec5ab19ba19ec38e86670e1206ec2ad8123199652cc431c55f294a322a112cc0b05760a041c28ad1159a1c2437a8bbd012210d4112845308aa13aa112c5ab19ba1c7418e8385263e33d433d8acb159e199c38486571a1e369c11297b31b2a5cbc6a494b3068606bc431855b1b56332c2de855f0802125c64557b38cce1c240d5855b1af6332c0c4820916b95cbe0af80e50fee4be4401881d015e5c2e00895f2977b0bfc187979317795aee2d58cdd0b5a33a43d385f5263e5aeaad0c5ab19ba16b467495a12e5e18bc3d385f52e155cbead083972d7216ac66e8c0b0e3a2b4456686670e1219a438586570b6216bc98f82cd19ea03040d880b90372156c645803919960484c38814d195e655c5ae570b8cce1c2433486572e165a0c98f82cd19ea03040d88e330ab6322c2af8ccaae170e5c1e696bb8fba6352ad0c5ab19ba16b467495a12c8f0e5c3d385f50c5e37aaad0c6690cae5a0c165555581724ebaa8ec1172d750be63c087a70bea3902127c65f0cd2093c17c51b9867a46e298dc5ab26351ca6265852d0e5213baa23cc0f17fe17d460253f18cba199436847c78af61f1a9dacb6116ba17ec5ab42a787ae0a9a98dc4cb0e5a4c6a2f1d373276a178a672c4cb19c90f5e03f80470096511c1e993f104ee5eccb5e839e854f0f4c3a9832f2846064c1eb82a6a96754743d254578a5e1dfaa0ec7d707714c962619554a34b19fc38985fb2c7e51624fcc62b0c5a0242013c02713e3017402b84a693c71c4cb23452189961d4c29049e18d4e017402b8cf2928f1cdc99244938d561d242f74027892616442c98027004a16042ba894713c6069429d941d0626))))) (q (q (q (ReplayFast.packedGroup 6 0xd64b514db982be049a432c6690cae219234ac0470d2936be2fa85f30f4d36b60e68d1699db33b46d4c1c7039234526cfc6bd274e4dfa688d9b113a133b66a881d31a31311602385b10b5e028408880388e071c0c70545df8bbe362a484c9090892111c70a4909aa7a38a2454c70929951c0e70e85dd1b65177e6bf85dd1b290e6e24192e8844b22a429541e388aa0a0cab0412fa63e04ba0cccd0308fe37fa09cc38b2f2504be0f183850b5a04bc677813919ee16ac671938b12121fbc0cc8225070a197c32b86d305fe0fa2112c13903c60a142d685ab0c6a11544318ced2d0904e60978ae1044a078c0cc865f0cae04e43bc839b01f21b5209cc2250272066432f86571bd60aec369412f844a078c09c81990e0604bc62285df057637aa622c1e3033204e41128703025e05d402287090b5616bc37a862b0efa13ac20c85df01f227844fc412f8b5616b462282852d0a18d403d812e988b197c32b8c4505021b4a622d5491bd504be02280b9025e4eba381c1e30332197c2d585af11e21c0c4318d0b083231141408830988b078c478870310c608941c281990cbe1c242d585af0dea1064277883102fa0bfc07c88672711218e2d585ad050a3442381c22503c6066438486f50bbe0aec6cf877d09dd177e32f86570da61de436a422583c616b411288630bbe0e4c622834f1b525cac3814da983c6089443185df188a0d2c6cfc1391bd51c0e38485ab0b5a1bd438186349a23114c31a4ced8e125362622c22510c6177c334865707920b422efc1e30272066437e86690e16195cb41968505a20b342ef828125aa0c44aa4816f1a920e0c6b183e3038a5a7a431c19903c65ae4622886303c6066432f86670cae50c41cd486390c60662622c31719d11c0e22a84f087370e6c3bc95f4844b0f0c0f1870b0cd20eec09c81990cce195c0cf82d107ce0894bae8e3327de2b84544855f147d08962d585ad00925ae4bae807b2de5078e2d5822503c61c0c37a8c4519da1c242d780c13249343e39b976099db08943818ce98cd2195c1664c4599d214ce33486570a652ec613c825a95831c24334870b0cae16c42d782cd037202e40d8952c8e0704e40cc87030fcd219605c82d08e070f0c38586fd0332089415d85df06f60c443d686670e1216b45d883e333622b7c4e88abb133a2814a0981510f161c6c3f4831d0aaa29844368ac11509078e0cc85ad0b621c0c43281e28fcf37ac3668dec83c71c0c3d682252d6e066437e865f0cce19a4385865706f6078c3f38c4507c60f9cbaf4c4583320c4438147e78f5a078cb5b81b703564bac1f188530bc11c0e32b82250cd20b2c622822583320894b51967b0e05089602496b703321bf432f86670e16195c68787ad04f60c44471837b0fce05446f3413983321bf437a85f1027208943ed878099af335c1f28dc10bba36b266bcdaf0bba3742622c6690cae56ba478c7090dea13ca432c2750622096a287c5ad0b5e143c21947e78b5a16c447887ad2d6e1bf438586f52d460ad415b8359021e5f0cb87986528a908962f886570332197c11286d286af238c1bd422586ae16ac112819902722a9467096b70cbe199c38586570fce1d646e782b52ebe2ec23f3c1990b5616b46ea8de507160ad45d883bf288d0d5e2d58225033204e43d6817106ae14e418b938886af0c540cc422582721f9c38586f5044a5a8c15a92d8844b0d5c6cf81390fce16b44328199176204e42d688652d6e08921abc1392d6e0d5c2d6886504490d5e11081390fce16b43d688652d6e06641ab8bb1ad6e1bf43858311062a0aec47185e106f50d5e11085ad10ca19a438585ab0cae1bd41ab8dcf288e5a84087955505a11f9e3f3819890cb2aec2fa8ad88fcf17c4381c6570cbe1b4a09cc5f10cae066432f86d310ca0a041c2870303321c242d58bb1154a2a9c67088af188a335c3f392e3027231f23f3c2ff0fcd335e18b8198988b2a9c5528539062e4c125d8c5ad17622af42fa8ada976322bc33387090b56195c2d786f502762b3c29c99250b72125407c9304959f1c2437a84ee915f1c2437a92d502fa05d427748678fce3662432c1990be2218e3ed865f0cae1b3a381c5f10332197c32b87030d9d1eb637e870b0b5a16c41be88f12ad11c0e0cc85ab19c616b467785f50fb633da34ac1b3034e51522f0c6fd0cd21c2c32b82cd0bbe0c4418a837f07c636f40a681f128a9177e3348657059a0c4418a88e287235f8467142f98e7e17820cec5b10b5e06720f4c1f32d9906662d585ad03d20664317947b0efa114c127c7090dea13aa0ccc1e905f20e5c0cc86fd0b5a1bd41c8824f0efe1f5c2ef85f3180a33bcad3891510c20e5c2d685f3180a1c7455d8abd070a197c33387090e16195c37a84ef02460d0c18e975f0625177e37a86fd0722093c3bf87d70cea0e5c38485ad0bbe3014677871d2b4e2b3c48b45df8722093c37a86fd0efe19d41cb86970d2a177c35e46958fae1c2437a88ef0d2a2304608871d10c51a5647788c10e121bd438c88628bf303c4048424f8ef6093c7204391872e0e1432b941d0721177e32b96b90e1219a437a82ff05964ddc16643918b562ffc67195a7122a218438d85ab154e2a9432f86670e121c2c32b85af0dea5294baf9925188a048ca1642f983320be42fc4353ad1a38ca127c3532d7236a433385ab0cae) (ReplayFast.packedGroup 6 0x16ac2d894cb0479177e56780c30842183448481990bbe34a46928d1d1a3609c43ac804110161bf468f81af1a2d202e02a804d1a42112c1ac46fda5f214a441d84f7040e0714be18da88bbf2b3c06184210c1a242402785df0dfa202c6ba8d7b1ad209c402092f9115a5dd2405c909018618342108acf0bbe1bf402781af035a37ac2f0827125f222b4bba8de48dfb013c6e98dd71bb635bc6ce826b035a01043f98cff282a5cea306c16702ca37522f0c041007a33ea2efc0c30392081c4058834884303b4b584357807e010469943538332015c1ac8d0b0332015c1ac808f0dfa1c2c2d685b106a655a412d82f306f90d4e70880c30402015c2d785b10332012c0988039013a0d6404785ab0e12532c11e8413024e0d5c2ef87c106ea0d4c6d392eb0bc10d4e37e86f50f0a197c32b86d32cea156c0768353084211fc6828d0919fe33ec67e81690082527a210ccd70841177e37e819900961c2c1bd88e3123d0d4e37e86f50f0a38941a987a68ab7370c1f28dd2884316ac2d68c7f1902180c63a43578dfa1c2438585172f865c3c0fd835686b3012c38485ab0cae16bc37a841909de119409893ae824f015c02586fd0e1216ac32b85ad0b5e1bd422593310942106428d84ef08ca4d3a061c8a90186165c09381b503661c24a6596ae83ef027405081c0824f165c56740c39152030c0cc8d1903ee049c096c77910c5049e0cc88a90186346409681f708a6049cab08777159d049e6c18d3102c216bc2d584530832015c02586670cae16c413c827f1afe35f4b378495013a00e407f81272d96207a096c5ab0b5e07dc229841900ae012c33386570b6213946c78d8d092a1114078809d007203fc087812d02663544973967b02ba097413c82831afa35fc6c08041042203bcaf641f79b2a0d646be826b0082015c02586690cae3634223860d09ca363c0fb8d81189203bc21097851aa2043c9d7809d0599108607780570096226c6c88131097e4ebc23f809d19f107de3068d8d00ae012c2d885af0ab603a467c809d0072043c3d6860d00ae16bc2d8804b1b1a156c0748cf9013a00e40878d5109ca363c1ac8d7d11c635fc10880f51b2a111c14093550896362c27e84210b3607dc6c3455b86b235f44718d7f042203d430684e51b1e38446ca8d8d088e09ac0208057009616c42d7855b19f2027401c80ff021e35440ae95ec8ab735fc02984e51b1e36546c684471afa09ac020855b25f222b42ef97751b05177e6ca8d7d1afe01042ad821105024d5422596c91b15156e6bf821109ca363c6ca81691b060a049aa844b1b16177c2098d67012e199c38485ad1b22156c23f8c6b016204ec2a288af0fa2200c3ed812f109631fc98a95e28c1b36546c684471a62183467c80e9152a2ab40b081631b06657c6c74aad86b235f44718d7f0422014c6ca826b0082012c3f98819155a55e46b34aad91c635fc07a80570b6216bc050951d0072354407f95ec952b18341ac8ce88c1b34c42d585af0c1a058c6768d8e8c1b363430680ef1b020aec6c2460d9b2a0d646be826b1b1a111c30680570b5e16c4025809d007203fc3fc8d308c1b1c2437a805500a2362c6a8844b0a1e13ba1accd9500ae012c32f86670b56195c2d685b10b5e36342238d891b0609c46de8d3106b22ef401f81611b023124369849501de03c404e803901fe37246c7860d0eaa1fe45568daf152918362288d8d1b0203bc6248d95088e012c2d68d970a5e14fc99880911b1609cc02a85df0c1937266c18d950dfa1bd429187590f0a365a6decd891b06365437e86f509ca38446c787850eb2365c15b82b5037d365e32f865718921b4c3d34d899b92199c6c445f980ae012c33385ab0cae16bc228817d083217e424a48a98186365c0cc88a90cbe199c2d685930a5a34ae99884a49153066445484531b7922a60cc8d2b289e36f404788a92d1e513c32b865f0d9e38ac3d38e211c821ae46d38dca9b7b199c38485ab0cae16bc37a841909de06cc24a4ced88a2378234ac1b525b1030e0cc8dfd0d2a362c2d585af08961064238805d0186197c33387090dea3634255850b1b1e11146de84ef2cd233b46b34dbd8cce195c24a46958332030c34a8dbd01822ef26ffc805015d1a560d986949bfb199c20d865f018612a26fcc1573295204e4268812904f151427f88269bc3106433394a49b9f10ecbbc4dbd81861a526c4d4a5177935c613587f8977b1c242d585af0dea2ef420c46958cce16ac32b85af092a106403d8d0b02621a526abc67b0e32194a676c0e30186197c33385ad266212ac25b8513112e33b44054d3f82da5c5a681c059022e37e2622c7770c5d06661278c450332199c32f84aa902320440c64199849e06647028c458b2238220cccdff033203b468141998332355c6de80571b9e34fc6228d71028a340e6f08d88833337fc02b8dcf1a7e093c7018047021e4ebc049809d1a06066407480b110122284b748dfd089b113428753a789fa05126f0cdcf1a7e06d46f0537798e2307c0c48b2aa69f043c9d741e9821e07a296cc13b2d5d38a60ac82069c23015c6224e01a82a5a926fcc5b10b5e0114cda48e384ea0ba44714ded85da5b7a6f3c0e72d49377623f80b49b73040c6dc4dcf824623c26e2c0ed040d36f627b85ad0b5e13ec27f8e0126de37f26ddc013015d0d6638586f5056a)) (q (ReplayFast.packedGroup 6 0x1c4c971937f142616e45384729808e1ca237ac731064e62ba290c521095e02442b39803102a15b437a93e5103e257241ec2970d220f9a40fc047009614b439484f112d61cb46ab8958902b011c0258567300625cc2b58a610ef714b42764521adfa148426581528a4312bc04886ff0ace600c290877b12aa15bc2658a428ef712bc0488567300615b49eb86f48a4325cc542856b09962982257c5673006016402b805d095e4cac234877b15120f744ba856b0a42298a405c05b00b21c3437f83828ef7016c02b866f0cc60bf2257c05d00b6015c02c85670d6a4cac23484af05fa0f74290877b0ade15b4522477b92a615a44ab46f592ea25542b4894e8cd3505cb9c45f984f2113c2f386328b63112cc974537a98655bcb68450f83760b1c0de450b81c65cc224ac4df09ce1c3a210c74d280d0d5e061840111e1093e0618401049d07c627d810903aa50d20cccd07102a03b415d8de2825b07c417680d8824f505440c8536818704b432f83570332049c33380c3040216b4b36852d0b2234aa096c6571016207c0cc812709ca2ef433384950ef6143c285842100aa10e4096450f86ae049c0cc865f0cd216b42d8825d1b6e17e4c12825a825b030c096815f07fe37e46bd8d031ac5142e3bd850b08720154093817d0cae0d5c405881f033213945de8667092a030c096815f08e2114402580bf26861bd41ff8df9107a35b46818d528a171dec093817d0cae0d5c405881f033213945de8667092a030c096815f08e2114402585ad084202fc9a19695107a14b49988dc0884304b40cc812708a2030c707850b0a1e108241ec03f088e1ae425f889b10365b9a3bdc12702fa195c1ab880b033213945de8667092a114402585ad1b86387413780bf268636cc029883d087a1dec705483d8186066409384e5103e195c5de8667092a04b40af83ff1bf235cc6818d5a9017049c0cc880b0efa218a405c199024e030c22882010b5616b4405862f0eee59da405c3570332049c228865f0b56195c2d686b70daa1ddc31a80791015207e1ab80c3102b03b40758dc29017030c1ab8199024e13945de84711016226c25a855a9017195c0cc812709ca2ef43338495018604b40af804b0cbe206c40a880b0951205640d86570332049c2728bbd0cce1254061812d02be012c32f850b0956202e04e973d275d04b60cc81270b5a04b43bdc52d266104b60cc812709ca2ef423880c31a8a35046a183571a6e03ac21c880b097e226444085650f36195c32f83e51a7234f46a5812d0ef61b4c3ee87c12d2d202e1ab8199024e139469b85ab0b5a1adc35c8d4b188a352237ec1cd2e310d5e32b8199024e13945de866706ae1252210ce3b2832358a1acd5152dfd0d5e37e81b101f20adc0cc812709ca1144061804b0e121c2c1ab80ed0842350c6d08d7300ae0274471995f2dd64ebc6d98dd3103e048419e817101220a0cacc8e1c86af1bf40d88199024e13945de847101860d646a18d2f06ae344c0e4881501860724aa34357856e066409384e506b234cc6a186fd03620d5c5de847108a2030c02587090e16015c04e88e332be4ebc69a8d390242014c12f81650a1e350421c980e86b303e40cc81270186012c1ac8057013a657c9d780ff11b207146d280d886b31bf40d880f9056e066409384510186012c1ac9305101620f44328d4f0332049c228865f0cce143c25448658206072446c483d8186057c0cc812708a2347468b8d231a363454134850f1a42015421c83fe9017030c09e883c86b3030c0af805900ba202c1ac883d820223646d48dac86b3066409384e5177a11c40618d591a2a353c21c83588dfb03e40cc812708a2012c32f86670dfa657ca1793049017030c2108d231ab60734b8847e788724be2381c43d25f11bf60cc81270dfa030c0af85ab056e1394b59812b103611442d68de30e0617c43f393fe8e07030c6f58199024e13945de8471088e576a37ec199024e139469d46f59b6e0adc6cd460d81ea37b22f0d7410fe514deb8580b087ff040c3fc4359839220f21a9c445096e4e6c29341278186066402587090b5616b42d786f5024e114c20c84ef299604dc238967b07fe06b405f86fd06b25584319933f00b2015c026805b0eaa1adc1a984210bc238546d18e0d1b6a10e429b45e1921a35cc70593a71ab50ffe093819908a6195c2d585af0832199c24a435382ce05646ae419d89fa4d8a093c1990dfa1834093804b0cce16ac2d794a508322ef403d813107fe21949d7412f80aa014c6d8412781860d4c0cc85df00ae0d64093812f0fa2202a093c1990dfa015c1ac80c30bbe4c7c454860d0cce19a432b85ad024e067467587db0bc252941658533177917862d680570096199cad482ed294a2ef464181311be637c49d7847f013a34020cec127018608042cd856706a606642ef805706b2012c0ce86fd0cbe199c38486690e16195c2d6880b0fb65d7ca528313177a532c0988e11275e027448f96b52c4216ac2d68cb72f422d1a093c0c30402166c2b39373124a2374cc188a90332049c02b86fd0c1a2424061804b0cce1c24a528bbd299604c49d7809d0bc2247c4718d9b0e0654e40768167273d22a61a9819900ae0d643aa880a8f271c543c9480b8e12532cb4745df8402168a1a9c1990dfa183406182010bbe0d4c2d146fd811e01e41ac460d8e12) (q (ReplayFast.packedGroup 6 0x47ea38fc3cf0ef601f404083188deb11fc9054683879e1ebc23a87dc87cf0c74ab143cf8d7607fc1e7868326422b54c02868705fe0f9c37a829b139604e44fe4683879e07fc34198050d0e05dc1f386cd0e3e0a6c4fe471f8d0607fc3b886bb051a1a840ff831d0fd2558c43787330e764d947488ab48d071a0c38f87a8879f1aec0ff83cf10ca2b5448385bb13960c74ab1873d0e76297471f8ab4920f07fca2248658d0e1aec0ff804500921cd43ea89fd05360efc16689cb315a0bfc1c5937a8fab1cd435d81ff2ac60c741e489ca8f531f543d446bb8ef607fc99089988b730f3cc0244f18cee2a321ebd3f326fd07fe022804b0922011c02584ed0a4616e435d890709e207fc23a83d70d320124515871312e666642f885d714311aee996872d0e461c441eb8047009613b439385230d764dfa0ffc045009612440ff46bb87ae245448788c525b61aec39a963710ca636a35dc3d70d32295c4738a768b730f5c2dc86bb0e224dfa35dc5b907ae19dc34c89070d76284c9bf871308ea29da35dc90709e24e9452145b988ea1aec99685b88d7711d44be872d07ae1a6450980810d6e020c31c879b008e012c27687270a46295c35d8a4892fb11d448792db07ae1a643bd84f1120e16e450989833162295a2dcc90f25b61dec4c398b114ed0f5e2dc83d70e4e294a1ebc77b0b72264435083d714264cb453845b9808e01242dc8731265e16e402594bf0d0e0f5c33f877b12fa25e44f286a10e32526c39a85bb13e925f61eb867f0792012ca5f877b07ce29841449977131116e61eb867f0b7225f4a9f897d0b721a841eb867f26fa526c487873512ba277c4fa497d8e321c6c53e45b987ae19fc3bd89770e36254c4c48d990ca6243c4c692db265216b42dc963112f24f6c4c39971328e260a2dcc77b008e012c39a873d132a5af44c143d794d626fc2dc89a512a6286433d871b0ef625f4350975713b23664a4d890f0e6a1cf496d8a8507ae282a30bc6a30c2d26fe53580470092012c51289bf26162a4c33d8a950e6a1cf43d396bd14a52a5638d877b13221a84a4d4a8d851a65da542c045009612645154a7d92a626da4f3c68114f9277e96d93c90d4262b439e89df051a1fc24efc9e71c7e277a535c3c90de925763438e1287af0f5c39d98ac87af00743bd807d07ae03645358e3f12b929aea79856d2f5e38fc5354a7d8092012cc9c4a6787866012530c047009260141aa82ff070a219a4acd37b2759255634c86bc83fb012402581fc915f1d1cad192cf04b21df41bf955d07ba57aa3cfc23f0f3d214e0288df88ef711d43bd48158e4614ec3ed877e8bab1a042ea44f1808e012c265852d09e11dee40a8a6112b21dec3d78081010622bc4aa88530fba18e45428a670abe4c9453e4a85808a012c9528ed509064b2a53eca7d0bea180c55594f714a529f65498a490bf6651c54649558092012c4aa48af902a29843bd8853265a22bc5384a679542180c5624907808e012c9c946bb8c061a6433e87150e6a0114ccc96372c6615a44838901118e4fcc35d87b708f629742968ecc94c3298440a8ad494c3214c3938a5712b21dec3d3869914264cb453b4a1388b2157ca444959808a012c4ac8491145525663bd80490096256440f8a190d12175c3968953146617c451287130d3225ce39a8047009613b439384f30a46282c266875b32c2284a4acc045009612443bd873512b2148c296897311fe58dc4298a2492e71dec96d932d03fe1ed24acc047009613b231fc2a12a260cbc9f282590ea25e7431f49558e5a52f23bdc91f0ef628ec40fc045009612423bdc91f10a62b34040847501061dec344863915b2255440f95a315761a5c4ac8aa50e2a19e40228049052e1a4416682ff071658ba40fc91f13a2207c3bd4959923e11d456c87372b462aea3bdc91f008e012c3bd89d10e6225649c98a8492b31dec48f8853159a11d456c8adf0e26255403f807d0102020c22c855f0f6e245448788c527da256437280230a9125664e88731008e012c3ad875d0a460e14278870d1a211dee48f8853159a11d456c8adf0e26255403f807d0102020c9968a8508b2157c3db8915121e23149f6877b0e5a008c55286390a92568c37297611575255603f807d0092012c04080830be2180c2eb93888ef7247c23a8ad90e2601fc03e80470096020404180230a921304372877a92a70124025872d0bb31a042ec494f8b4a508248fc57f3005243633b87a2921319fca3948f183ae074c83048e39e52075477548a98e1a13ca41ec6f10dfe13ca290d0d71e3e4152257c26b093b110cae941fd8e4252f2011c4af012214840fe80d70046159c24e883d115210cc25348af99e229f2454d5a308ea18e241ec3dd0092012c396883d0bb2096432e979c90cb29242b48a66893b035c35a83dd12224fac24e843283ff282c2b48a1283fb148406b83dd095e02442b3815103fe07f43a98151008e012c0d586f509965af4279839f2e911d86a3e876090c708240fc483d81ae008c024804b08664fac488865b30f6175439086368ef7527427845218a42159ca364727808e012c3bd46898e4e1a2240fc3cd0de920561e7883c8e530c74c764521895e024402585673006148454289550ade290c9f28a6b0e761a743948a7d1aae4e54533892127e6205453b85bb0ba226c4ad38a70902b) (ReplayFast.packedGroup 6 0x43ba4c6c69727c12626398929a930f1c6cbc849838e2a581a4bec7352f5102a633380a89087010c42149798dee587a4bbc7d3327925ce00e845505065042022c47b2ee6200c0588009002a01124b5d6c106e51f9e07687e692bb4fcc97f831d2b4a190c1d2495387be1acca744941803a5ec41df87310276066c991823326d924e6346872d082e4c2c1108235068a653c05dc01d082e02ea496c73d2f1d241e1c1837b02365f2246fd0cb03a63e0246dc1c91df92196265852f0b75211e02e80590e8a14bc9d1481f8caa196c25447d582ae56e23d4c16702ca1d7a3b8c7710b451deea2f84a72f0e56fa3b8c1b309d914de108853686b71cc41ad475782de5b04ac1471f864e1c7a393c4ff02891c7e3a994f88da310f40fe45e1807a1782204c3f5086e102235dc1d1040d1a3e1c5812a8d13132c3a28dde8d07022404386368c6b1cd439d8cc08b771c8c27745b981ca5bfa282c43f088e4a72220c03f007a395a1aec2d723c90cb69908bc2844f1d14391945683ff46041f2924083fb0104a8d41dd8e620cb41ae40d58356045c0ee8d3f2ca20284a3a84d3034902ae15180d5015505de43885850fda246c2a786410f45020e7a782d723b502069f693290d1d01fe34086212f0501f61fe972680e7007402c943a809718643674045808611ec21f94868077245c3d1401d94d60072010d96d2b4d007e38d98de803b00740fe801f159a1dec010807d01020c640fe877b133a07fc56f95a7121e4ca43f48a67140900763bd801d0076011c4ca403b80760c1402240498cee5d5a00ec0210eaa011401d82ff03fe1dec03f8081060a0e2c1cf89992b4e243c48d93290fde299c4bc831d0b1e1dec03e801d01b224e41f583a7039607242bf8f54808b00ec17f801f008a0124164804b0042007c0ff8ac50ef6264402280492eae19cc33f82cd17722892025c3c313d900ee2c7801f03fe00ec562877b133201f404083190d62008403f8045003a012c06c896b0afe011c96e839f15aa28cc1c5867923ee47cc74a8f4108f6074446d403b8076011e3a087d1280d00ee010877b003e1ac401d87a713220e2cbc989ed0afe593201dc0210ef6569c48d87ef007627a44ca403b8042569c48793290fd25e5c010838b19b227d2010c1fd13a2163c4a0801d0ef601f406c81fd13a21ac42bf92dd134a00ec010934a80771c9c4d581ff139607f44e887d1138a4cb44d8856b28a100860fe874d13a1007e0ff802103fa2744039802103fe272c0bb8083008e1b3417f80210ef625dc4ae89a103fe272c389801f125a07f44e8803b2b3a245c48a890f123636ac46293290fde29f4c9983e907da5eec2de86e706460e3c1c6822728861d6c4238941088208143fa404780421dec4bb895d134207fc4e58713003e24b401d804706020c0c282959d122e24544878dab118a4ca4c9986e706461d743ad838f14fa5eec2de8227088254d2282c1ff004205dc4e5404783fe00844e5804702ef19ec53e404792ba07fc010877b12ee26844e58713003e24b4023804500760124025959d331e245c48a890f123636ac46293290fde64cc1f483ed0dce0c8c1c7838d0eb605dc7f08fc11cb6110411380e52a6905de00f81ff0042272c29b97bb14f9020e01081fd13a21d340ff80211396020c4e281fd13a21a943e9935d335e5744a0289ab0ace26c4a2889a4810707fc01081fd02ee274200fc1fd004227440ff801f00e705dc4e2401f83fe00844e585f1010626dc33d81fd13a21a943bd897700fe02043aa85f5073e26ec3a498870b1e106c4a08d9900e6245448787570eb21ecc994801f1342663cc9986ed0a0a53dc4d5401f80fe007c2dc40738042020c4db81fd13a21a940ff89cb10ce0bfc34387d30da1008603980210b751756261854e8b7707f456c85d5154a279c2dd80828bab07fc0fe8adf07161dec4ce8d99121e1a1c99487e9140a175417f88668bab011402488de8b730f54b26832f2e860df2041c04900961752010c049009618d42ea8073010201fc1cf85b9010618d434180210ef6096c4ca8a9b0cf61a24bab89f48d131d341ea8e2c8d071dec4ca86a50b5a279c3a485e91536366448793290fd227d434393490936593231ac0730ef6020403f839f0b72020c4ca80450092254c54d8d99121e1a1c99487e913ea0a6c23b86cd0599020e04080830d0616cc34486350fa65892344c6830716012402587d323691a0e024804b0d061754341838b0d4a011402587d3280a492c75a8a190906495a341c08101061f4c4a996250c6916ee040808312a618d22dcc07303fe2b541c5877b13321a1c4ae89fd0fa616e4a1e82ff2f2516e603981ff15aa1dec4cc895d13fa1fa443687d30be211d4a1c8a5c88eb231438b838b30510f3e18e98e50fd105de3e7868702ed01ce3a381ff00fe01f403988150fb61a1cafa41ff88ea1a240fe877b00fa01140408083327e1f343ec899d154a2b6456683190c721a6c18286032c12207c9138ea5090628ea0fec77b00fa02041e783190b7207f41e7877b00fa012404081ff06321a0c8d641ff83fe0f3c56283050d7507f60ff83cf158a1aec182868303fe0f3c562877b00fa011c024804b01021c7c18c8fef0b76272c19e83e903fa21ec55088c70cea669c4aa471f8d061c7c0ff8ad500fe0204c0287d513fa0efc4e5839f0716)))) (q (q (ReplayFast.packedGroup 6 0x13e2003c7450a6a6332002c065000a18ac31687db0076001c49780bf8a76523c2d1820b0121001e3ed853b291e168c10589e101210016002800713162a42032c587000a001c0328a910cf6224446792db0b524f2456540658b0e001400387db32a200ec50b867b1122233c96d85a9044e28e4504869d11cd001e01d853b000e288c49787db0ba201fc3109449291e1e1c20a95c304fa4d52003c53b0e42105c9ce868b2c2659542768627126604dc04880bf0315001601d86770a761c8c00288cf121e2244ad3800700ca24ac4d184170d164c2c20fc235017613aa032c3c9299604ec38694e2800f285c4da813b007a00fc1e480c11cb900162c386b7008600f401f8007000a1f442d4806328f6114c80c8ec30372499a002c03b2ab228e450b85f30009001e96d86970076001c2d4939d14721cecbe888e7129265a45044007807617c40028047000d001634b800480c71c8c29d87d10e821e0a003d4631471001644e92db000e001403280630e76239cc56890511e6107c447824289f31e94251932d0a76161c27c94cb0b7626bc09b871b11821f443ed8a8314de24c639d869d315123064d7871b0e4614ec020803f118229bcad3891510c20d1c1c29974918324c429d948f13f21cfe3a3881489f324c429d85870dfe23044d784f9026e1cfc53787db102a168c10689f88e7f1c6c020803f2b4e2454487886125b60d1c1c297550fa24f2454144f98e36161c2658a410e7e14ec2769331126a105c508867f26fa1c6c020803f122a243c43092db068e0e14afe97550c42173455487d114de3f2c54184f92801230629d88c1126b262c53248c1827613b438683970e4a17341ad4893a72a248497f93f30f421b846a647a58f4a4cb453a47a589461e9451480c10946062c4c58a988f4b24d401e80430cfe157c22c848d11262254460891711222a6454d89c30e361e9201dc67f0abe00ec54548d1830260ea251d3210945170e3eb993e89472b4c29d8ad3008e2b742c384a31586287c52d85790d12106c49b8a9f0be6170c46888f2926f15e4344841b008e2b743a287230e7624dc02180c3008200fc54d89c919ca27ec18e9531314e17c44308785070a0cfa50fc04715ba161c2518ac3265a29ec391869d0f1a169c27b85690986239c49289211b56237446393bb0b862a7ca31868d1462116433c88cd0aa20a240c08ab90be25e0c98e82352662287c4cb991d25d627ea50fc181126e010c06186b5143e27ec0c4896901ae665a50fd309143e4d2255cc181126e010c06182f9047e1af4bf582ff132e63ec35a8969031227ec1e193092692579450fc3371449170e33a8a1e89474cb453d804715ba1a7439d89370082010c3ed93cb0d0e128c9f48a9f0be227e455c8a5b0ad21ec44928dab0b861c74a7689c895731c8c3a2857926ce4f5a559d8fd2ef92aa60208043007e3f1c2e69014894718842514949a73a2522545c03d008611642af848c94d3010401f98d2943f010402185f30b8126e602080430e3a17122c3c58726422aca4c5c67b1b3250fc448495b878651d22c3c03d0086556450f867f0b0e2b14534403b912a00ea2c3d559143e19fc2c38aa90086030c3cb8469099a4f6cbd1831313162a349608ab89123010402187190b89161e2c38a1f11224cb453445878086030c35b89b90626256c53487970cee539c4c58a8d1572161ca5449b99516245c4dc937e95172b044dcc71913722a2a560c8c71b56117c33b8043018601042e28a8b0d164d243588ab929a619dcb08895493731c6ca3c89b891231adc4ad83130cee00f4021855f08b21234448889527da245c3db86df0e36153c4dc81812f61256e554867712b6161448d8acc92b72aa4560895b13152b366cc87a31516157ca318a1e92b72aa433b803d0086256c50f8ac58abe11643d193ab0919256e02180c329ce1e5455c945b2fda256a560c6772a02256c2c78a8d15712aee0838124956b039c1308aada852379a00ec01d158127e600e89f895570074ce64aa5803a301a053c01d014d156600e855895430074c0c48a5803a229254dc01d2a852a5600e93bc952700749ee4a85803a60c253ec01d308d068600e81a094ef0074bf14a71803a5ed226dc01d09b529ae00e92d094cf0074bb14a61803a59ca52ec01d2b21295e00e94ae94a70074a564a49803a5482521c01d2a65135600e84d49477007492e4801803a2002519c01d286d28ae00e941091d300744744a25803a4f42230c01d08c1286600e936c941700749d74a05803a4d0a4fec01d267d00e600e803881230074048419d82ba067237ac9fd0dea486c23d920c8deb120c37a49fd9d423a7423c8e988e131c24c8980c293eb00743838337066a0a6c9ee49ed803a4d7a4f3d37526fd096e35986ab04b50d4e0ae84fd06a5017e01f805e93cb19fc5e547e780aa1f9a093c0e5024d007e18e801e93bf039471449d980aa373a45dc78b1175274639e94f4939701049ec498d8cea2632368c0550da127163cc936a8a17013c28549bf8e36402241fc25f107d26ee389964092fb1c544be49b782ae57a2055c46b015504b607a812c8c7f0f4431f47c784be5cca063c0df018d1d2e3a587c69363131c66341358e6204d24d5c731296d2696398960093431cc4b0b41df83be59424cec7312b1526663989480932b1cf4a4b499187ca) (q (ReplayFast.packedGroup 6 0x5b52624c43f07ea0b4a622c053009e3c62612c05500a644f2603cc07184a09bc13091dc984b301c8ea826523f1301e131827104da475a5e5d1df04c247ea5e1c26504e244ea5ded14304c6459a5dcc27130b52ece8fb924f0d7249623a7c74f0a391d86389838b0ec256725ccc45930212b7e81f90d7039a3c3a290c5210392071c77b48f191c623c40e381cb1dfd238e56f88f111c52b7e782903703b2438256ec15902ae3eba56ccc19015d2b560b087f895a72b4c56a8ecf08f23b0a56ac47b08fe4a8a569d2a11d96120c95c4acf84d209b48d6440f881e00e2566c18927da4ca4a6392de910717ecb2147cf8f9e220a565c7310b5a1d44b0a482b852e16ac3468670845b19bc3328577328101a64db881d100a2114117822d00d236ea294c44904e21d64294400188f210fc07484b711362264442941500025be20c6c561118622fc442882b080a00540c644618df21c34275414d805a053406c42eb807e55fa154c21705d6016c22985cd055211841fd4ac5822e5f222dcc0e52d1216e4036941695830404b78492d863a1c6c4964503a5e20fac0ac81670a0523c60e488f095733c2c86981cd20752aa68df923f067a403254fc13d21be071c0e68f1495333c9489f82d7229d2a460b081651f112a2e84290b9216e3e5c0758055086e0ffa53ac4450a5529be07a809094d329a472f80e71fc929a607480ef1cb529965328e5f01da395a532c0e901ca3ee252dd3013325293e02d82790121290687c911d0d7244a2514c043008200f47454a2388b26482237c735330111b63ed8747072e311a1cec46d08de00e211dc7db0a7608eca4794cb13f20e74baa4a1fab6651c21eac3d52b69284622c855093cb0c741d249c9a5c21d7422489c384de4d8a1adc327072e0d6a4dac90f0f4526be13f828506b5268e1f58385126d262e9f583dd0cde289412a979c8977034418784ba930717bc558495f863a253a4a4c60f3189035e12c80d6926f0f24a70493581720702499d91509dd017e9ca930128e1003e14c974a8017003c006800b0012017cac0489d88321cb4277488f807a039c97c482d81d25bfa406c3bb2bca1c2c19b8a928b0f048c27743ef8d1a5e0a16fc1e52f85035e3569541085a035c1ee82fd05460a7c5428039029a542a16cc6ed074d0a3e5bf93e51851062e0c5828f0e9a159c16c99630b1e2d5216cc2d903160a3c3a685670ad60fbcc4583130e9a66bcc01990705be658c5db987f19cd0fbecb18ca885bf658c60142d9808e062c147874d0ace658c675418b851e159cc01874d0b1e0b642b5818b335e011c5da8ca70f4e1ac433b964d06265d5c265852d299630020c5c5670e9a66bc2c782d90ad60a3c2c3856730060b7c5278b990316329216fd80331160c4c0c482df1766663c33f955918fd0b7e0c487130cee663ca4a831d320e2db20c5c6b103165934189418b8cee062a16cc28f05b2011c5a942d9851e159c3a699af16a219dc4af980315de161c358964d0626062ecc7854503150a3e2b383ef113a15ac44e84c3294e1aacb26988d05b21f4458c873930061aacb26988d15ca529c3e98b17060a1a6c33b87d116321c4c3a6878f2ab22c343db855f1256245c48a89e527524d94a6b84b30be2193414782df11f2551c085882d10190b6644e95cd294e1aacc46980305b11ba697d96a931290b6626184930f1e1f443e982d931062bcc33b87130e72567448a890f2652618447c831b063a2b8c33b959d122a2314389813b15362bb430197c513110b66355874d111e0a343d387132ab22c9c33f87b70abe24acbab891712361ba4c74818131021fbc032831b027624cc16c83c926a60d948f0493387da233e1009984913b529c355964d311a124cc01874d0fa6233c44e8ae9161e223c599489d8926233c44e492b88b21edc2af9648919f4f1cc7c84d704ae2894969489da94e1f4c3e886ab2c9a600c3a6889d119e2ddc18286ab2c9a529c3e88c2b0e26600c5bb869b0cee5734c4684930b5a1d343ca892b18261edc2af89172752535c2f88603051217ac612825706de1cb4346870f09a22922495cb770d36518c96e8c252d52601a467c677111e2e74ace890f0102157caac8b86913b30a45cd81890c4e157caac8c6087df159ca53889d0ad61f343e983ef270632b21f7d4a70fa21f34355964d30060fbc9c188c1985a32c45cf987f17d10fbea5387cd0d5659342d6879507de1c7c61643ef8f2a600c2d694a70f9a23042a183ee91831c7c5cf43ef8b5a268419394a70f9a1aacb26988d0e9a1e54146869b060a0f24aac88c118ca134409d867926a662e4a6b838504020fba460c5ad0e3d22762b394a70d565934c46849330061f343e887d315ea2c6c5af8b5b328e61fc59b8b090e720c9cc3f8b0902760f2454d935332b62d341c2822113052246c4f8af8911f0a3434d83050cee535c4378917102764cc370937e8fcb4c8459b47a582a21e0e3a999648dbf09ccc224627b07216140bb891b0dbe1e822d4c2530c36496a27cc3ed281a1fa2251d32119690b7602987e50f8d08ee29d88150dfe532a113c3bf2f620a6c19494e30d1a08ecbfd40c7818e204c121418b851a19dc34d83050f46245c487891b26ca231c99487ef05ba0b6cc3e97eb307254ac1f683e901c60994a6840658f1e652201dc71b14d1001625187a5000a) (ReplayFast.packedGroup 6 0x570c27692b5099e1344265819d10a609848f5840d8172353a0cec43508762814b7792aa813f165c0bc94cb09a2132c1048152802f24dc005817902761cc40d48709013e067435c826f20523b2c71180e7002e430c4298ad9086a10f43028095255a08a47bb805d239e03cc13e8090833b1cc438483391daa40d407392bf2596390c23f80b51006206c4db801721a1027e0058597033a027c35c800b081a06a40d5813b2996570c27684cf09a2132c184826f067213d4ac98853103a112421e88051d8a4a9c057805d2dde024c68e44f5a17a3424736419d813e09bc35c800b081a0bfc2cb813b0352397c01e8f9714d206aca6595c309da408426784d109961124bc28803015e024c6a796ef0339027e0058597126e002c04f80ef158a10340d481ab02760ce4a658d3d099e134440e880509ea01440808b591d9a342e18396e096b303bc56c80b5012611fc2588d4f10a609848f744f581de34ea206cd3f099633e204fcac5035206ac0bc813b0e620ce470f8ec9256e027c07390c12b262b6440e809300260254402884509ea3dd405a91cd00ae03cc241827d01224a7c21a8933081a214c2688d1d04c247aa562c1a905fe04ec5348e61205a409c23f80b5101222842cb813b2056111425b409f8e6204ec38480178e3e34fa005c09f05fe002c520919701d624dc09d8339002e1ae413790291b7220744228ac50696473c5ac90c31a06214a5acc36725192b1604f800b027624dc5ac801785fe29048cb80eb0e620ce481a8e411b72206441b95cb1a5607140e58e4321a21d5c966400b813e465c075893702760ce456280170d7209bc8148ecb02be04ac40e88451a160d2c8e7822f001634e2685c13b0385005e8cb83391a160d2c00b4ac5813e06c4685401781d63b5481a815f060e002c175801723a5277e0e69042813f027ccc248d78f2a57dc3de95f0813f027c49b82ff02762b1469288d70672070c1a58d150d7209bc7428fb920b644cc0738d3110a5235e17f8937013e2b14692813b1a8209bc35c80eb0672070c1a5859113be057c695812b103a201442288d710a6073c3028ec700d2472a46bce6d20da235c05749df84de1ae40758e5f1f2e40947e4803d00a205640e789df106e20e44208d030fed3496c8385391a4935060758ac5013e24dc17f813b0672641c29c85911a4a34d408a815f1a5604ac183881d100a34ec42981cf096253947684d3b9ce23774864411581d640b47cf8e61206211fc0e780b5022a277a69ad027257650648604d2583ce03f40394ac5958a34940d886b922d534960d891709a4709f4cad4ac58362027c19c8d230d722b1469280eb0b2234ac8518d2f839e49ba692c1b102763ffa1a4c73102761c240d887bd023a0d2426697db07c262e2368c6d120352b1607581b1126e04ec56286b91ffd348e0d8809f126e0ce46918d2501d6164469590a9039e49ea692c13b2009348e07581b102764014562c339320e34ac0e28ac49a2b35246978fbe9a27446cb538ec89a1749fc5acc6b924e50f361848852813f57fc49b82ff02760ce435b99072b86166c2d194cb09da133c2688d0b0d7209bc6898b59013e070c1e683c1069607bc07e8d251a6a5bbc0ce803f1a464d5c6128d14833b34440ce4d2584de0bfc19c84350896067401f8d2320b6014468a419d94d2397c8108f97033a406a689d4cb09a21c34382813b0e621c242d1859b037a0f341a58d1302de350a689c26f1a26348c82d9357231e437442996c501c213f479284a12315348e19c80eb02be04ac6a0881d237a42b4b6392869a273e9c7dc90211f92344c7cb80eb2d8e071c3b6409f8362027c5ac8d4f2dde3ffc692826f01d649b469190a29a4b416c8c59357231e040427e96c29a17532c268813b09da168c2cd95c3320e57fc49b82ff0672352468581c303760f341e0834b16b207bc07e8d251a6a5bbc6a28d3a9a4b1adc21a844b1a4a0c1c6a08853216507be0f78b7c9a173524a6584d1099e04ec276859b2b86641c49b83391a9a0d2c98b809f1a9e5bbc5ac8d0b200a00fc69e815f103a0c1c93887e724d1353e02d8d1c9a9b532c386813b1a970f24cad4d4981d603bc8ca4d45867234f440e88450d6e35048f39525238135063e08d409a871cc496b85831a830e5c3ee4d3d825626dc0b190c49a773e7c8158e611f9e3f6480f815d01ce10ec4e54d398c0a0baa69bce8901ce34ba69ac395140934ce08081469a6318141144d2fa26a418c7448267002e214a695c15f26c204aa694c43d10a5067601e8051033934967df8f9f2056398480f8fcf01d6344c028803d087613f413393629a4711244294d21812a2b6268fc1d1039a433268eca670072085ccad4d1b83a207347ce4d19812a07440e68e6e9a2f1ac41b386309a2b3454095881d25f2223c0708e489a2b058c0ab905c9a2705640b38f989a23112421e901c9a174d148cc918d087633a21c9d7b701722862039c39300e51c0e02a87029a13058c224812b05d620740048dfe9a0f1ae417f8ecb1bce2902682c44310a5340e302822e9a0340847dc859720511d963b2815299ff06c492a8eb329ca11fc9284ced81ce33b267ec1092b7533ee7388de7208d24de193893699f3165ca654cedad4a040c401881b025133a67df885320c5335e34293b8998f1a34390931c996f2ee44014c8188f2))) (q (ReplayFast.packedGroup 6 0x1cc2c985970a7208340bd812929b60f2409d86b71a820d245158aa50632015c01192bd25923e14769843d01d211fc3344349879204ec06082b71a990cae1e48d4280e704a4a6d83c90276070c03981dd817203041e4813b299613b426784d11a9e106403d839280e704ec1e481bd03864c8435b807300ae27b429e85390a762ae411b853f1a820774bb58701065609dc2cf932d03dd09de02b81bd0fba164455587cb03da62e2039c3c90276070c05e80c1037a04a4a6d800b067201cc2cf81eb04ee353415b8aac84ef04ec1e4800b0672350455640738a7614e429e83c90276070c05e80c1037a04a4a6d932100161cc435b87dd0b221e540398d4d012200acc92870d29c20d2440540738672097411b8d4106aa18cc13b80730d763e3c7f28fed1fa63f0456e969c9a9b1cc4cad83550e1a05f468ac4f312665da4048443d9a2a4afc21e92ac9a2b111c21c92b2904f075441342259cb63a9474e8e9f1a2a351422381630c1608926a5c0dd01d23d1269ecd3d1006206cac9908e9a93111c13888529a8b564c0958163210d350e193853e9a8309ec14083549a2b345472d4d3d9e9a488469cd73b245134567258ea51d3a39a40718d14958300fc0af812b102e20744118ac101ca34e4a0c908d0e06420a69cd22b0e06485a560ce691d463a6c27f8ac09a6334c407280ed1d3934c673d80e9229d1aee35d9155209e44e4895885304221814ab84d099a6234f469c46bb82be34ac0958d09103220dc35d4d3d81d2038c7244d399d0a03747924d3181ca03b406f8e4c9a4b454486991531a4715142b04d21a1ca3cb40e990649a3b3ee476c8fbb1f7a55dc7d04d19a29e45548278d15888e214a688d05b03b2464a65bc04f007e398c831905f20a25cec0b08cb69a175cec223805102b609c4a144d09839a073c7a446bb9de21aec845482f9fd23f9472d8faf1db63fac23f882e9a0f04042238d70989f398c627905e8197057c695812b2ff2205ca0d80cb19f634240e78e4f1efa341c7c14d099c8e3bf47808d0788fe09c422395d899f73beca0c8f72819734640654cf982ca05647c84ad9838e5c42445c4ff11152ae602b80f1012123c64788ab894d33e8c7f48fe51db655dc7f547678f2a054c46b874d0bc91b0e06f8f768c67552caa28f448bdf391c77d971f1df90d4e7f48fe51cb611fc1a9453f8276348ca7043539fce3f945348f8f06a63f8a206d0d31f4643d481d95452e2104a6005813b0d6e04a443283c919f2070c0e08d3f0bde1df422a87770a7e1d9ca6e835529c209fc3868633081a25cc04880db01e63fbc8478ea715b202547a6440d879201d4206834b063117be1e4813b19f2070c39894cb09da570c361870d08a6105c4d794e128f617bc3bc8a3301f60d2cae24cf9879204ec39880c1017a1b0c3be84550a7e53741aa94e104fe1c3404884f300565872361c13b299613b438684cf2dca656a114c20b041a0242094c13b0d6e0f2409482292b360c9ca7146c18d8618ec3604ced9d2e481c7ef914920fe480c074941896b319dc3898d9e955b3d348ab8fef211e037c0e68d2a816f02dc0dd4a41a4323fbc87c908f2e0e48b2114c13b0e6253841aa870d0451002e49b8397001517be1e4813b299613b438684cf09a2114ccad94e32dca18cc06093e70d2619942f78a5c8017002c49b86b714822ab4acd84dd297d2b1605b80fc955b002c35b83c902512906193800b02761cc435b84f32b12352a384cd990e32554227acfb91f2e073477140d181a203f2206c13b0e6200ac2f7866527ce647a1e6cff71d5a3d44690909686971abc2f74229ab1213ca0f8c597038503860708f24825304eca6584ed0e1a5624cad409f8c6e124c0484017a12e0f9482d400b85fe04ec19c8017013e290400581f10d7240a40818129103a201468341f186723b546769034801707c435c809f001606dc93941f1813e002c0db927e833b083c121409f813e06740058937002e04ec19c81c1069633e4384859704de1ae40f8840d079a11243028ec50452471a206c05104de0bfc5348fa71cbe408401e844902ba2ab20f8c26f1f2e39b407384f4813f002c2cb813b001624dc04f80f7036e067413786b9002e05e4a6584ed0e1a656c13e844b081a07c401f81572b26207456292a706121c0a562d593104222c40ab84490b2a149c27e84fb255107c60db80f70276532c386995b04fa05e4276844b1f4e4084688859503e24092206c937001605e407b813b09da06dca65870d32b609f4225826f0d72005c7cb9043217a42e401f8163089256dc02a881933510676206819d001624dc00b813b067207041a58cf90e12165c0778ac51a7a20744028cfb16b2214c13390e91bce3a3a5acc44509623b34416911e958b03bc730902d1f3e3f3c815847f00a2099c0ae844525d11c2626884cb0412592a206c00b0b2e24dc0058017033a1c2404f80f7036e03bc0bc813b299613b438684cf09a2656c13e844b158a2d6403782611a1210348f64d0982021654b6184fd09f64ac25acc10100a2214cb708439255d2b1622580ef208e431408190bb00aa342a225c05d08960242384c09f02763e7c384859720551c267d5844503e21654818419d802e04ec19c911b204e040c094881d100a06746f38ec8833b0c2449b800b013e43040db80f702f2165c09d90272996) (q (ReplayFast.packedGroup 6 0x1adc3df87bd0e1e34a40de83b3023a09dc070895306de6234b7798b919d22aac82d8f25333e2a640ec893c9a53100406182c1058e0acc2e983fb0ce10ebe3ca87bd075e1c3a68ccce92316416c7dc8d29232933a635c8ce881c303bc070406788a214ec00586b700ce097429e839f017a077612e809f03b908ae05e809080cf138c22884e50a76002c35b80670a5a14f46d18faf209e453c68c959310a65624b82881d087244ac8a28845229a0cf42d893310b66179c11591389b4703e415b8da31b4b0a0c04f4da3857e0ab420080c30f2a3682692c8531f6128ae4698f890f822a4451548d390a6234a033c45109ca14ec35b80db00ce3494ac4853d013e293c14191391f5e413c319912b04220404ac9809d2baa205a692c4e308a213942c88da31f5e413c8a795930966208443a8d250362451a6d1c40101861e5415b82ad057e36862e983fb2b8d102e831840b080a16dc1f983f5209641641af811e98335dcc60c839a802b010c028815b1086521cbb987f307e6005440188510162102c7448e830b6e047c1af8e769b1709bc133826d1b15366e76086b91d7d365e35c8eb29adf1ae49244d059d3248348798cfd241d181e0948051001239a4842908d0c0e4202094cd97025117860b286f50bc2010cbb994871072200c00a8d0501623a72682c165008a39cc6828d6e8bc33a642f090f29b1f39ec8a5904f269a0e4c8a74c199006575a011cd970046214c60c8e6899ff366c6c74c1990a601148404ad99b0e1ae456c909f183233fa674cce908724632034cd8f1fca487c8428e9d00d246a26cfd767007136760748d189b37597c6034d97887e111c9084d8f84d209c48d54443a486425c928844304de214a6c5cc072cbe46ca6c4cfaf0d723efa683cce90d723462135cad90a7e361c076826b0362341c35c92389a0f41ec8d391f900a2341a56ccfdb0d723fea135cd8701da14fc13586b9213e2b64881426b81da41ec8d391f921da0144135844707fd361e8a286b922cd36161f291fc9a07453c9ac905b1f724654899833d2ede207418488451a060e026bed09724a2490c8d78ead249a43fc0288159088609ac07284830bc112be84b8ff724a2490c8d784af1d5909d60b2827494cb0f7c1bc47d5944a19c213ad06d1f923a348e191cd00a20404072844304e21fe2112c26902ca01443ea8275065608941a48e5f2046405c24192e90886409a1a4c33d06911f5608f8a65256e409c764929f2556040424187d494cb35f45328fd5293e406a6bec269067a5dbc40e8845045e54942db91e884b71e541fd84191af619c401b827504b535ee3ca83fb0ce21efc1bc45b5a69a214c82d45738b620fe49a34069867a564c034881d0cea16d42f9884518060c4c2b98fb29aeb014c0278eee9ae710fc07684792ee610fc23c95da9ae346c413592549adf05946e24d6d88f212da6b4c0ed028644126acc15b071235626b3ce63008a415a6b1ce77225e03a40224d5b808a11e473c840b1d1217cca9d4d539d025c7486c4d4b84d209c489a480b80a2202a6a2d34d22c639f48b38d4b225a456c23f88030b6e522a443ca291a124d3403887f7110e200c6a28d5d1ab6354c0228e769abb3a1c02291849aa7354c6adce812e763c826acc49120be398c831904b20ae11fc2db8bd89aa716dc23c840a9a9b016c13a80908f831f048484d0b80a641e2643c04f0fee20e44018d4d1f365cec72a4aad955a3fec1358fc2955b09a41388fce8dfb12c42238ee71f3e1bf47304441955a3eec2208ed91f12395c7d88d0b1f7d2ab607180ed1db101860308447190e0cf4759909f155a3d5a643ce8f1e6e41c4556c1cd190d01866a48061155a354c84f826b20d1354eac9881d1aa63d5c0fe8f309aa7206441b8d4d839a081a556c26904e241c45568f369a9300fc4298127067a426c7798e6b2e76013ca14412790a600fc7328eed20de11fc02781270fe532de6848cb72b2620744028d451a92352e8b18e7d2e763c726a2d19d1e565cec7444cb79a1232dc77547c1867a41aa24ec7c12f3209a413882b51a3e3cda0eec25d03ba12726a0c4a1243134f68a790f5038e4212682ce7b038e39a25e1d6d321f12ef68ab8f4d039a423a56ed157038e423a556c1cd2d3d29be7b39181039a42d2520c4530b62579a303c47b2dba01144018607291528ae42986c31017013c77546c3807e5a6a35dc0a103da0692334c0ed0d8514fe0b0815f02ae414224ecbc3177910f67788f4b1e823cbc7a18443070101ce7f2921f241647d403990848727056c02243558c16181c2ff8cd286a716dcae4434982ca04ac40e8805069202bc04a8f751ed23bec138849c86933b2475f80731cd90cae02b8a6e844b036c68480570121008e7f28fed1cb63f6c0118fe083ef097460381dd80b60242094d21f0886482a039c2711a09008e0b2827108860112005c0730252536c1e4800b02760ce401194cb09da077438684cf0996070429f995b29c234fc1198179041a112c0fb832b044a0d4cc1a8d4b1a8a106440e807b100a563c50c432b82760f2401194cb0e1a656c11981f70a7e13b403994e102f21adc09494db03ba083422582090382570caff873106326294054977c83ef015c0fb8a18804701cc005813b02f6083429c85970b26008c7f7832b04522a9402c80571a7a3a9c0d48a408047) (ReplayFast.packedGroup 6 0x6e46c2406b80fa14e429e8ab904ba019c285806b0362083c8b590530886234a107d16b01de451a035c50b00fa14ec29c853d0a5a019c28784e709be04c40dc806b22d61ac43ca80571572027450582b12b3e1294a5e825d01e21adc82980510a420714bfa96a902b60b543198a4f0c5e176c2168039041e1f04021843f00e21fd4450884d096e091423c91408f83461c0ea90d88c67014412e934d013e0a1c12882f308660fcc8ba804308f2521a290c0570f5e1adc290862f085a23d2290d34d1b0e027c08f838085630b1415882310fa90e0682786b920c5047e028815b023e232c1c0804308f25f9a04fd1510d724672035d16b00d603bc259914b22a2413c8a990d30212075404f450f8a7214f455c80570f2a1adc0de850f05820acc00e82f112a6148410e976d0e5a5952290c0ef0966452c827915311164532285c07d0a7214f455c830d087b163cb544381a30e461486c818d8a8a15c208fc15b2e620e04897409f8a8a063203ec53900ce1484296853d00fa06c404f8f5f035a08bc13b81b10016081c41b883b10321ac425584a708ce1b443a48633023d04ae7f08fdb1fa6098cb98411f845e047c3e5812b155a3ffc7fe87c10a1610f23e5d92d06bd1f0635c850b1dcd04aeac9812a813f019c290807d0a7a14ec04f4633817a0ae4acf409f835a038410e81b10d6e02f40ee809f04fe45ac3e081b122b6414421f86328f8306c40d68a2b088710fc8b4421d8f82048203ec52d017201f410e81bc84d701446ba421d8d6212ac25384670da2017449e407d8a421f2c13b80b9017a14f429680670f5e06e4160821d00fa1ac425584a708ce1b4402e874904d6293c542837e84d70f9413584431fed1f2e05c80bd0a7a14b429080670a761ebc35b880b01c20afc0ee86b10956129c23386d100ba24f40de8d1d058214fc3e087cb149e10fc4a2d13f22be437429b9132927b139c26f88f5950a4cf2478cd852465238e88b86b9222521068698f1b22a255dc8a947cb8ff2214c08190368f834d349ac8d070b69148607c85210a7a35341bc46d18d6212ac25384670865148635b80f90a761efc3de852d0a7a35346d2852109551ace88c81cf208518ce0d68a2b1a491486233811e881b458c8b290d52aee3c7215fd1871e4246148c1957721b1047e08f84a6855b1b447e4427781d618ca10ec40d11e104866c48fb880cf030403340e181c218ca033c4e308a2139429d800b00ce14b429e859101720874ae69331024206f413b85210d66071420080c30d6e0adc15682bf270e174c20c83fb006a4d44bc38f5e8a4301440ac81cd039e4a0c807928b1eca10e408080ed157209743fc42778242164410e853b08a2138c033853d00161adc29082770d671acc4e54521824214b42c8821d0a76139422884e300ce02f429e800b0d6e09dc29086b3873e639c318452182b223d407588e284ef573420080c30f2a0adc15682bf270e3682090c591043a573429d84e509ba114427180670a5a02f43e6853d0f2a002c0d882c1058e0acc0fc82770a42015cbc38d29149e100406187950f9619c4380821f024228921d9d03b0396422a13bc2c705820aec99884510f2a1ebc35b82771a52174c35997870f820c148538ae315e62bbc6878aec84ef293c04f97290c5e09742d98840843b14ec27284dd08a2138c033852d0b2202e405e87cd0a7a1004061879500161adc3df87bd0e1e2aac0de811d076633a410e8277108a0f7c1f080271ebe259c4a2987f1279087601b82192bc20874c9285c7059521161d984db108923d647a85b126622a9434682390c2a4efc14348f591ea3f72674c40101860adc96a8d4d055a0afc6bd8da50ba52aae05e8401018611443ca82bb03620b0416382b31a5219c4527809f2e520fec12e86150b664cc44208a9915560f94612d09d039640f254cc1c7039e43dc1f29100908308bc54c8aab01d6081c41b881910822b7c7c6957b1f152b7eb758d2b207a0cf481c4aaba07641ec7c790670a6e41ca54cca9101d6081c41b88190e4f564c1f28fa51ff21c9c7fa4a9191ea3e8c7f58fe31fca03b439348f5ab26040440b88d9104603b447a921509fe48724e5d07f07ca48c2471c207106e2064ac98fdd07ca3fc23e0c63300f904ae3e0812a8a43148456f440d87ca5fe2117c15f19f101f6534840d02062362033c45109ca14ec00586b700ce0bfc296853d0b2202f447195892e52027c52781dd00fa573431793310b66415411781b12ed6567c252422f92a603bc117407d817a114429e8a4f0172164429682ff0802030c27184dd09ca1e543df87bd0e1e01f40de959f076604749fc884587c2069203ec5910802030c228879503620b1c1598d7b0ce216cc30a807d12a603bc11790511f12412c82c904d15220cf421c89ca845f30941178fb11f6e3eb47de8fa102b610e427f8041021251a2117c8532b2610e440e915d2262211419e822e92a7416c7dc999f23165c1c86e48e38a76139426e845109c6019c296853d0b2202f417f840101861e540058953073e28143a6970d0c62097413e96ef11c65daa4a9c53b09ca114427180670a5a14f42c880bd0d6e07744a995cd2662238c68c80ef22d5238e3ca81b11a5207e435996a901c2238c674905b2d3e3ee24a9c4510a76139426e84e300ce14b42c895e10f9a0bfc20080c30f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1161a48045087e0ac41f290fd2126491c9228cfd1d5501161a4836f07fa011473a8eb11cd6072c03543fda1fa424cb438eaa86df0d2424883e50dea178451a8a2d0ec2269a158cd052101091e1a482b11afa083c03e8207106e50541e6860506de091a1e6cd8b19fd0dbe2218d1285630ab43de87950c0a14cc387812904ea0dbc60341298252110c21f84b10ae208942dc88e2855b05640b2907b0d72427a13ac349048e0ac40228d971d29091e1f283490c0e1782112cd9b1d31005608e8067001a005408fc1af0591005629d850f023a003427285390a5a019c00581fd0f7a1ebc35b8127002a18e4317976d0bf2097421681f7087e047c11297f522c639f48b2818d21a908960ad8e6320be4134825847f0422091a08fc43f008a047c73e41f7a1b23a048c3905719fa461208fca291aba359c028811f0fee1f0444d8d6c802b07f49a68014824f667c86e91911d0a33f482d4015a6b228a46c383811ab2014400a411d80ce003426f84e70a7214b4287853b0d6e227c3028127023907767af8206823b1efc3ca81bf057a1b441f0811c831b5becab6411d85da1eb4bad411589063062034c80b1a8a35644434061a2b6459c89683531cf900566ae87f3282a21446a98479008a102c00a8e7c801b1ef43e685390a1e019c29d86b703e20d5c0dd83b1001a0774030976d0bf209d41d885390f2a13742718555044a047435d4061869208bc0dd83b10a7214f42968061019601a412e806f180e2ab402d809101fa4cb435d80ff024a207444684b7060e1bd2065c07307ca12ba034c22f0376008e01183e515b101860dd818107620d5c3ca800b09ba138c2aa9597023a0c6c30293310d7603f403481f700c101a61a4822f1a6a0f340c68069055a081a030c22f00c220bc35c811480c30d240308ac1060a032a1a4c0eb1a6107760dd85390a461adc0ee81ed0142048431c862f2eda17e412e85db265a55640d285b101fe07f41a48d0122be44cc89f8393867a20fa1a4c3491f6a3e2472b8fb1087e0e4a1a4c53f024a20744028349087e12c405a8e808693214c3fc8053209907f669880ef01ce3a12090c1210e4e1ae4681915e83bb14e429e852d0d6e03f40ee81fd2eda17e4112827585e20dfa112d8150b6107f668481210882346426e84e30c0a4cc2006c06703e206ec1d883570f7a1efc29c853d0a5a143c29d87950d6e183415e82ab1a1219c444f850b0b6a049ca4883fd03fa5fe424e8225001a347c7bf8f6b00023942112cd0909ea0d2413a400d845e111c0068d1b1dc2011472241fd845e34243b68207106e20e441d9415103217bc11281fd1a76564c55686fd190e3b9a112c76d095e09d4bb782251f2d07f6117844717721fdc0fe8aad2e2241a22f7c051009e00242f741278c1a1b42006cd49024e00343614127824e5dbcab794c28b6b0ec43de87bf0f2a1374271855507c230ca2b9c35508861fda285c50b088334242208cb7232a457c13885b48a1734240dd83570f2a1adc26e84e30aaa15cc619976d310e0714078850b0882214c65b8443232911062208fb88edb00fc020803d1cb11c9e89a916722aa3efc19e8d368d6700c4bff4633a6b234c46c791448c0b605c1b7933c8ae315c40e381cb219915c682381cf22491556b0685548a1f143c29d85708a4314846764571ab9a1cb435b868d2fae0de2156c83b04de1ae41568837103220e401f95932b5642e2290c52101d615c435c928b201650648564571a52e4044a0c90b28a4345fc35c917682434d64090914f1b3a39ea287c72d0a1e1394a5e450f8f7a1efc39685ab00ce14ec3ca86b7037652f434684112b2e174cbb38a8500f2124c97a450ba0b6313c77543d987b22d2c2fd8b468a0b10e428244438c0a18242fe8cd2887b35c4134827123a10f66301999485e31be44544245806606920c6c4f5031a09dc67d81cd03a242fa0c6cd111e4904ae26884cd317103c635b862f1a960d548b3407d82b2059484b40678b2214ec00580672d1e05f4b488a052e52605c29686d1300610f2035c0ed00a20564b98876c80cf019c03e809d01e214f429c8ab904ba01ac0c681ad036220f499696d70c1a07b4b6f82f307b2069407f812b048a34bc22142459b0a47d47fb80eb11b104ae117812b048a0bc41f2909085e348946b99080848b073c12292471ae6494a122c0ed24ca10fc42983e51fb904ae076822f040e236441d812b00a601447c6412b81da5cc409583e51fe50636035807d00ce142c122818d041f1acc0e381cb217d06363d7820f0a7214f455c825d0f2a0bc40c68443802e42120c6c159040e20d44248d8521fe493c0c6924c876743aca9d90e685e3015c0dc82c1058e0acc00e822f05e2081c41b881907662a2c82143b38e4e2a42122c7af00fa01ac285820f0a7214f455c825d00ce1e5412283b308862644612444382b2071c0e791151ae644821d9c795157209743d7820f048a0ecc221909102ca081c41d90a11ae6342cb984443887a0bcc4e543b3957209740288159040e20ecb988d68856335bc8f9424580ae06e416082c70566007411782f1048a2a641d983e51f2240f484990951902426a122cfc5045e081c41b883b10321f9c12280512b265cc480a4245845e081c41b881915be3e52107c0eb01da34f487a9085243647d490e85450ae2232440d95931fca) (ReplayFast.packedGroup 6 0x7440e78f0284b706c4a29424781c603bc7a64245a0ca468c0ec8f2c823b15c408e422f81ce03a4910422b87b665e43e4870129f9089633b975926fd08767ad81cd21450846cdc9172841f21d441041fd9eae073484f40e581be039472941f783ee48ba0fcc693059d07de8ec85dd243107c606081ba83db084416e414d829a07b40e489de83db3c4c0e38efa83bb130cc6541a591be448a0c6cd21031a3c5c0e6904880d747240359022831b07240e38f02829b416c79281d321b904a656e90f8822b045454f88db21bd049e30f809081e303c490241218bce0dfa08fc6570cce123a08ed063234207548714115953e411207ec283065503c61ae8f6281c323c48b540cb899a1364a54991e818f196ca6740b58caa631a057c6030bf631d2052c479108500262cb8008813f5bf41a881a4810f1cb4aee407d858a5cd2039c65b309d007618284f88013007400485911a2d00762c8801c80cf02f407e4045ae4a1cb411e401d801205c402280670a5a0074004804502e257dc08b81bb058206f200ec00902e2011400e8067826214b4afb401d80ce01cc22a80450f7e14ec004817100b2002c35b852d0f9a0d5cafb88d700661cb426d862f113e18e4bb685f90bb6021c12e811701fe1ebcc01964d311a0534c0a8c7b003a09dc03e809f11b2029479d8f331ea214dc78940a583a2072488c409f94d23f547718fc9014a3e9a03ec7af003a09dc03e809f015e072c7aa8f3d1e6a14dc77240af9dae3c1c78483931e19027e02781d1039244548808fa9087e2b5203ec2770f5e236403e809f07ca3b7204fd803015e062c04f8b1116862bac4c38afe815f3ea47eb8fcd014b084416b80c6813f1ebc0c5957716222d0c575998f1681007668e801d057e0384622843f15aa1032039c045001205c429685392bee04c408b81bb037a0aec039407daa8a29a446c884080e701641ba8287045501160228131001205c4296858f02a501b69198fff067a46da035c33d24990116033804480d306ec15d81bc80cf163c00484010186138c0b8852d0ecd018633b963f2b4d008ecb397ef19a900764a28fb8801b057c1ff4009801614ec004800d02fa09f41cf400d8b22003200bc02f04890036004853b00161adc00e800d2b9a005c3e58378802f1154a04400d803a0024033853b0f2a002c3df87bd002e139c26f81310a5a14e4011835f238a01840df96af0e1e0864ac688452cae097413d827f0062024c0508433002a09ac006806900d6077441b8839282a1fdc0578043044901a600a863322d6361c04f83810d72056c744839b23110186005879500121ef400b84e709be14ec033801d026214e401191c506be1efc15782c32ad20dfc33882191449008e3de87bf0f2a1adc2d5870f0432008c0df965d0b9209fc31b976709262112011c7950f7a16ac3878219055e0b0cbee84931491005e3df801d0012019c29d87950d6e14b429c81f106ae06ec161976700c2661c00586b703760b0c1ab87952ece01841af9817002e07b43684017801606ec15a8015043a0d7c603802300e634d41ec801707ca073c5d94023845e008a030c72d2fba08d427984931431007600480670a761adc272958903860ad4290806709ca06ec0e184010186138c22884dd00121e543df87bd075e0f8400e8555058630ca00ec00900ce13940e181bb0802030c27187950f7a13741d783e10f7e173c9608c32802b0d240fe400d888614149558437253d00262c88009002a002c29d806702fa5a3cb48839f0c6201e40064015801614ec033800902fa4b54164800b0a760024b94817d2d1e5a445029817073e01e4033980325aa1e54296801d002a06ecb6f86d0802b139c26f970c801b19543328a608013019c00482c9002a002435b850f0a760034ae6862f00ce01841a4806b00d2032c0d781f9041e0f6488d968b1d9101a60068015023e14ec033850f001a573400480150016018435b862f037604a4273806d00d609d2030c6b70c5e002c09081fd01e218cc9a681af03ee049c35c8d87013e3a246ac8114802b002435b850f0a760034ae6862f00ce139429040098a76019c287852d0a7a14e4006801500d2018451486b72b9a18bc08f818d00fa498c08e80a5038a3adc0728207106e20e4a0a80af016a00242418573256d0636c048a290d6e5734317811d01ea0cac0528d4d04ba0714c8d843307e606340ac81651cd641a48498353213d063607686b70c5e081c41b8839282a0634221843f096202d4760418d8fee014c02880091cce0b4c83b411f835e0bc441e837c823b57343684069ab9a047a030c0150d6e143c29d800d2b9a18bc9a680f100ce14e429e800b023a06340d7916b145201a403080f51ab235346b1905300a2091c6ae87f70fe61fd444d8851109a12dc6ad847f1d01091e0748e7e831b573429c853d0a5a047e0fc86d1014b03d4195830d01b200c405284333235047600a800d008b20f4b6b401589ca143c29c806703e2003415e82ab002a56fc31840158802030c12d400d8a72143c033853b0a46003427384df09ca047400a811f008901b66c58355079a47e2035c2ad00f901161a487cd092231ec00586b7037e091c2f886390c5e5db42fc825d0bb60114107807d040e20d43fe83b32d163a34a9d8e92808b0d24022806d02b20594735909d213640f4612818d07f9)) (q (ReplayFast.packedGroup 6 0x15a429b43d98d26107a1d7c6a110790e6e35088ca86af27c41ec43558d364dc2128c687075d093e37f839a83db1abc12841e38abe4e64a0086db08b21b94a208548833300f455a412f8f32203208fc15f0d1d030e1e48558808301040f6400380060d5c0d98694815f58a444c84b68007093c2d685af06aa04bc00180c30802047c127865f0cce195c0cc8d951b1a11e405786cf0b221292057c9530b5a16ac0578c771b5e31fa0ccd697033204bc00180c3049e16444cc865f0cae1b3c06184011c0e047c4a985ab0b5a390471080af12a6030c2d585ad08f226bc63b8c7f113636bc44284ad1c1d04be00180c3049e254c021865f0cce16ac32b85ad03c618bc22a86d5128a1adcb7995610b22097413c812f1b1a35fc21f89af00a6226c3fb8919089a1292097c24f0b5a16bc09783558a5a4dba097c953049e1154ab0827904ba16b42d5862f03c65bcc35b89450006030c021895f025e156c23c89af113622143fb840502ca0fd46e84003849e16b42d78d911c2e06644e58e3313be38bcb4b936f089a13dc6af8159039e081c0ac80c3087e06644a985ab0b5a20ec001888d06aa12f24efc5911c71272e4a985ab0b5a078c22a8dc72de60f946eb49af88f212fa4d3c2852a91266623c8e20932309f4165495f818610dc21f8e0a92a714ec1274945833236340778d80927b1ad455949199232360c0ad8d50923305640b28d54920f07d4be148f789ba64aa47ac6df06f11b16362988e8ed7286427744518ed62f2a0e9c45111ea3c740e9905091eb07240e38ef283fb07f48b34025805e0094016829d15251856cdb91588c0f532422984ec8b73185430385b922c123c639a96270ebd238e2f38bb09073149c9cd84bc8ed305a40b09000858f0acc163867082430484cbd45198a320174521451b8de21bdc28d47098e12111c961400380a220d441c882300061fda341c7690bce1a0a30ac1670c29049e30e812691b74c7c46d48df888a4d8a46dc29b0d2202d4063867091af133427744d987161cd426c48d38e6a0e2c18e98c12b61232e2059932919328ec91e93e3012114de2618536916b130c45a48a987060df4b478a04913f169c34f8064911700dc21942f98be20be22ffc5ff0485221e389871b17cd21a6391878487ff1d44c3396ed085a0ffa42fd30b193d212629d859a883f1c8c29d930b082e107a422c723143258ea421c713181e1c6c67b433b86766604b088b7a9083520cc20483f846a60f241ec28d2acd008e01197f0905f1ab4213861d30b11eb63a1861f0f590946128861f2fd11efe30c87be90171c4c3ad4177b36605dc4899369101502ee9859927046a02ea263c2352e7d02ee34980ba8677231438b86750c060cec4a742dd8bf61cdc2d387910e2e0e2c18e9981105e5f6448084c709924bfc42f83ab06820a4c14882dc905f1c5cb11480b85b260aa3f3c7ed1232541a1dec71b121106861e9832f03420ef43a394228fab49d485584fb24f91f2e22397e68f930c744e8434b863a1c5cc0940d78ea20d2c06b47c18bf62d623dfc42730cd1ef607197e68edb0c44be543358eda45ba152d8ad260260e210fc2a5066a087a3d6c2532dd91dfe9c0992a8edb48dc1f291fe8ed7098c13691d8877b1c8cb1d832f07791da622796cf149d0ef652b83bc8ecf0fe4b7247298b620abc22546c38d8645da32ac65522f10d3e1a7839e8c47189431180908e4f025c04c8e528cb7196c33186d28e17114c52747098892111495b4701864e4d4a171c2e307c51bf63b987690e1d1bd605a97768da3197433286d28d8744240e390ac846308c410f4655a15e442a31cc603133118ce2618a108c631c6c18e8fb28c2b05740b490508c0f05940ac90988c0b1bec383837c8bf316c4c4b93308bdf0404c5044978dfe13aa207c693018e4f9c24b829d0532103a2f0c76b0ec61c3a2eec5f12a61173e39896148b930cc41bf45b982b641722dac1cd1ea515ce0d684ec8ae31cd4afd875c8aab1c543ae453fac3a1b4a29bc69931b21542299c31d11ed14863c8895e8a1f0e8c47c450b8dee1bfc3bf450593f21dfa27cc299007113d6ac1997a89c71a1c9e744dd8cb6198c36a44d990d262b2257d67d18f1127639a831d32324b820bec17d25a9124e86398532241123e00b86b3022e367a228d03d1e1a073486a444388aa1b4a220d17b2162071c886440d88aa1b5a205c5852e990ffe12b803887fb0c5418b809087e719fc54643e18c22331a177c6752c5d0b8e17182ef0ce10c36793830d218e07347be437b8df20dea1edcf67216a074c88843d9944a608a1e6c3cd1e4641640e990da879b0f3478881cd20810f360e481c71df109aec9a8b5e848b091413590ce8767564c40b882306b10ebe38589f4873b1a644f3439b8e1a241a1c9c0e91bb908ae2c1822a870319ec384436f82ce29d21aec57f30290d660ab8d3286a71df4b9442878c520a1a041c3e501050d4638d872886931a5c8d2432b8f2e29c2187c3130be6310a186c1cf03a23bf2178c09114ce26ba169ca5b074d0b3e02a804f1edd0b162d884a483ff07fc9044003800659fa161c0e906b10afe337821f144909d639695f8815f02bc13a42bd8b62185499842b1b04211fc2419242855f08e404342ad861e0c3404842ab873a5c6a143c23907dd09de2bf80092b7909d6a268c7884d7) (q (ReplayFast.packedGroup 6 0x2296076922090ff48240b881c5245a07440e58f4d21f2045ca8295eb10fe5aa426983d116f921fe90c84f71d4e48a443f92208a130d9c904436d9b9a059c0b2815902be488c8fd908f1fde5f0c1b6836309ce142437f485997fa2fb42af8bd8902b514c3ddc36724c1000e3438002850b0a144fe45b58e461d1c89b88c8878b16d484d4219902a0a6c1e188e104320f12294c1690a510f161e1829b11c24cd413d80c1078a08a4209c41309210f161e283c3266a03043cc97f7026e124420984e5128a0ff42cd85a30f761d1c3ee4197866e065c984481585360f0c06088a52abd1f3e9908c8c8f87002c3d34087810e15ac5964007800e02fc3e185b10af21a223e1c7230a6a523205fc9e10f8618ac31687db017d1f0e3cf87db27024fbc40a853b0366570a3cfc7db32e51cde23f96888e5f1154048828532751a7e358855d0f864b020eec56b03b917462bf859e88ef4dfc48b890f12364d9499487ef2a550ffe3d4838f07d50f2e02c94268617099c075830b10b25baa16cd32903120b645664395874615420fdc535041207ea17bd86700ba0ffa09cc08718ca04e41e58bd48273021c632823b0fae318c3ec8c610272319cb308923118a218439a8717071666044be85f118ba4e449db82212012304a11dc087327e319209cc0872c1e3192043c23b18c6174423b839518260bdc6338139163e1e6c043959d121e2104c0184c10ace15dc5668c5a8ba311dc1ca879b0cf619dc62e8c612c16021a11dc477141e08ea23bc47718c219dc1ca8c1317aa0bdc633857f2eae600c5c3447785ee319c3e9940705ee1d34633439585ee319c1ca8c610fa611da1cac2f718ce0e540238c62872b002c5ea95a7122a23141ca838b3082317c31f9797170d0e5617b8c670e261c6c6318bd5072e018a17bc139163e0bdc63085d118260e541ce871b1485174609c8b1f05ee318433b97a118b6174436d86e711a252522e8c2f718c21a641a88a4285ef04e458f82f718265e849968c5a85ef04e458f82f718ba355c6cc8c5f121e18fc96d8b8729e60e562b698b718b50bde3cc832f05ee318c39a871302722c7c5068a0f14125ee41138a7d07862f5462d947507165f442b68b8707d60fa449186a10606080c46288f10ae2112430042f78e8e1f6c2e8880d289108ee005823b18c104e609c8bd5149204e45ea938f0b1e319c3cd808705ee317c6ab960b18b90bde9c7879b010e0f7417b4139a71e304c2c78c6733661e6c043871b063a1bbc39d80d718bd021e6098b8718ca021c62e867b0272318c546804718cd04e633d828d2b3a2a34bab890f18ce2f5499488410b1e2c7c96f84cd18b5021e6328b8718261e7c6318087072a04e45ea439598c63194a6d85f1072a317c3078c610d362d621cad4db297e114c2f8832718c63194507869f16b23184a37872f072a0ff2043cc6518261e7c6318b8705fe0c1463080870be2183c62f87370f9e0e141c5987517a91f3e3898a0f0eba240497f895d32662f5418d872e810f536c5ea838b337a0884043479f970e0a343a38a4f0f3e0c14630868729b61f3c5ea8c6707ce2574350873b10aa3a4462f479f949e1e7c1c283972f262f52527c5f10c423184ba388ed10274bfc9f988128f3f1c84146997b149e319c546867729b631843cf87e917a91e7e350886f0b0a4d9449493c905b61e7c62f4a4f8f9e09dc6304a4980163182521c00b17a928b63a287231457132c37f49e7898615ac56646d593ce1b545ae4a298e7a239c2b484c32675284638b838b11e1282e4878181320528160c492fc89f30a7427c49f595fe2c2c481c56915f91b5648186d493cf240c599856f0ad22cfa481c56d0ade325a26bc6810c461b3a26aca25333600e21c1c67f0cf631a20fdc57d12061c343a9815107ba07ec26a8255070502ae05c80aa88631ab4969963d086262ec26b8a24931716044c546eb851a53bc3758064804b132cc3c400380060092362c0030d89278e0019876858f000c16348458006211237ec0030df90b8e00182e28bc3000c2f044e38006138a2e7c0030b9d123e001848e93bf000cb8a407d800601f23b2c0030ec90aa600182a892d7000c4b5475780061d5a38fc0030e3d271600189c4892b000c24a49cb80065c0a47ec00311f90b9600182e49387000cbc049bb800630ca4dac003152526ae00193c29343000cbb349998006539a4afc0032111254e00197a2928b000cbc44919800626aa486c0032e19232e00195f086e7000c1b94885800653ea420c003134120f6001963a901b000cacb475f800654da051c0030145044e00181128bcb000c2f2470f80064e82338c0030ce11bfe001870e8a33000c672414f829e1462332c6990d3a339a32ec65d0cca1b3a347c6a9326115662ac868e8dab332c2b58cae8d2b1a742fa96428c031d744e1875e871b1cdc1c686010eb904be343829b025d1a3e65a856b19a112b63da94f32a1e12b2333cb370ad22d0a32fc4c31671195e59e863f15d516ae38d871917b10d2638998e3122a231448b88c70cee278c4dd83492fe661040298261096616aa317c56d03c516be42085488b5b1a649ba890c8a931cdc2a44081810226d22d5c16911bd156e6a797b68ab315b4c8445498d2e637229bd5a3062513d600184f4895b1cf45ce444d847e671220fc0032e250bd617a83e2880b) (ReplayFast.packedGroup 6 0x3c0c0da8ee902ae02647c040299ec201747b880591e0600a40da81b703563ba47298f811e2e055c04cc0991f0a164c7bb8f7b087213f4b6240299ec200a47ac805d1ee2016c79f80591e06596c7968159013e03940948ee9069a06e40d78e531e2e056c08d803d014a20a479c825f25f1039607280eb057601f2094c0592d3e3c0a04fc0591e063cb40ac83a11ec201dc03a807900f607140c6824514de081404f81af0aa63ba401f80291eb201747b8805b1e7e0164781807700f234b4b2d836906c224342e7839f0eaa1bf43ba8f871ef6099427e9868814b00f48e285b300b23c0c0ac805d1ee2016c79f965b014a3db42e684e51f0e3dec13284fd3221029602e8f7102b600f4b2d83f5081221443f9840709063e02014c0591e060294014814702523ba20adc43708763db42728f7a828f04ec01480a500b201744d68753099614b428e402983d23ce401482c11ec100a619c802903d23ce4052805b00b23cfc1318f0302b601747b8965b1ca600f40a38ee906b220a47b082b500fa039c4478703086e3e1cbbd8f6c828f394c05280591e06056c7c081f31e5a069c78b8109028e2094a0a83931eed07ce7b081e91e720e1415a965883d3029402c8f03067a3ba47b081b5037206bc79680e5028a3c5a052c0591e0601747b884ff1f0a13f47bd805b1e7e098c0ad965b1eee10e42c98f811e5a19a42f78ee909ca02947b6419d863201f2094d52306b1046e0ac954c8143113c47185e71115026604b882680fb01f404c922302c63fbc0b3825b22ad026603e809922ae05948fd80a1211e057c7f78dcd13950266104920900fa0284847852d2f860d9c7f7816123f501f6050908f0252488c04c807d21f207ac2cf407d8132455c03e92292442371441a941b0e6e3a9c076859f030204a491180a1211e3734aa38f4d03e6127c0f49787058e06f204cc129244614b409492230b2648b491080a1211e48a402c8dcd1a7e43e42a2823d1fde00fc08180992c9600cc08d84db033a482420f837506ce1cc48ec845123f6108402981e1067a48048d681b7133a3a9c917847f045e1f2a0f0cbe30ade2fda0ced221245206741244099838a07847a6824701322044064423d8142423c10497c2825304a47f7823d04b706d49004129825256dc87c823d0356480211ec5230b4504a640c88370252455c452823c825304a4124cea7036e480211ec07d040d04a641088b1103a201429192290142423c91085a30b32111423f816d0a4e20b427b8bc28163200cb5240a1814204a49148249244608f47f79221088a43e40d98ea7045e025c23f94170161092611e8fef245204a487c81092442164c91681d50a8a06740d98ea6847b04a487c922902ae04249108125102e506c11e92230b321114b6184fd243212847a682472dc508f60ab812921f20424092882110ea48840bd8593245a07542a295751a46067427b84ff08e211e47539219242603dc22582bd0e5104a60d38fef0202055c0d48ea7244248a4094812483ef55f4b9d40a1a2ae056403e92292442167c6e28835106e208ca0a81f721f202847a6973b1d4e06b4b558fee8143028403e81592452371441d888d01da12dc23f8ea7035a5c447f741f7a2ae48840768142833b08bc04b811f88fe55ac0584085806e5dea03ec07d1d4e047c0e28201010a2ef484781cf245a488405088a500a248241b6819d02ea48a423f92e904ba07dc9179585115a04ec1cf83530eaa0dbc911419d833a48a20fbc26506ca47620cec085211e3fbc080807d1d4e4884af98129903a20141c9407d810a423c0e7922d04022ef490481c51b9a5e1cb54849f05e64764094825f00fa46b2094c085211e08040948bbd035a3fbc08081cf245a488405088a500a2628208fc201010a04a4a29811f03623a9a08fc085211e073c9168201177a07140949453035e3fbc080922923f6488405088a500a20db423f98a1070e55cc25b40a188723502042c085245a07440e58f4d21f2482408b83670402514c1d8946d0d7502160e285092446021427b85132432028487c811f1fde00fc452843b00aa0db49b181c5010a144411e8dcd033a47ec2288271159e48bc2e5814b06e506760428511038a37340b7875706d60d8c39891d904ca48bc37e9704823f08040d788148143142491180850a26486421d80550a2213dc0e2836d1b9a48241b380a1023e3fbc20f84e92426010c4529362823f488c21d96c481430dd42284085810a488204ed2f9103a047c9cf4085838a5f0c11e815302de1424911836d0402111404e8031010a596c7a681c921f248241ba845101410216076816f2f863fbc01f808506da080424f80d90d6a12840ce837503fd067690c8055259e0b5491184451b9a476422887f525ee213435b824903ee20acb33409da4121424911844501da071411e815302de5f0c7f7803f010a01641b6820106ea476422880530fea1fdc4268803013a3d340e490f90143096c0768fef007e1fdc4018d391d4d02760ce809d01423a9cb5290f8833b036401c82d5033908f62849223038a0db408b90f903923d3490488a50942488490c844500aa0d9c1bb91fb021e3fbc08d80ff0066373446585cf0e5a1fe412e823d159d14260e2850910fe48248fd81eb2d9a43e407f810f06ea07247f791d908a23d3402988a50942488490c843915a9)))) (q (q (ReplayFast.packedGroup 6 0x15e440f81cd15922a044b78a5f3256115c337964f030206245009477073e074c4e641cd8e561f644e0838b2716598c54b405b80f20af42ed89f106320a5403d86b70c6e01342b39373124a36ac491873b0f1a165403b805d00ae15d42c08579103e016c53c8a5912ce2b5c261872b00120e7cb318a9d0cea17cc4a7871d319e07f202dc9f10af216042ba8079057a176c18c829500f61adc31b804d0ace4dcc49288c711ba1a742ca859131de610c2fd805b2fe61b0432086790cea073452f96631499073621c805906e6038c25b889911021594a44919d219207344ab405b80ba016c02b82ff127a0d341b982d72642266a1b9c05700b23c0427e8f78869b0c144c2404d93e20af418c82950f361ebccb789f1057a0c642b39373009a09962b385750af2295452289e12732283a026c9f1057a0c6414a869d0e760134509867f0aea29e4389949a809b27c42ba804d08ae017402b992b069901364f882bd06320a542b3937312424eec491878d0b2a017402b8373072655645138a2f32561c4c3378a15125e013402b80590986593c0c08265030e06240c2814d083a12d444d89dd03461f8418f947713510e4e4b189e112950dce02e8057332d0a562b3937312421f5c3ed829515920d869dd85670aea15e45398a55284a0d36aac8a26852b176c3aa80050ace4dcc49093bb124a231c46e869d0b4e01341a6857515020d8447989050b0215e4aac896f14be28dc261841d0cf2019422c85512fd6084c04d8189030a0a521b0c56726e624842ba8a8127760d8451b8459108e297cb27836f830216044b7836d83124bac50043618be65844551434d8ace4dcc49093f32b4e15d400589b303c655644d44319857a27c42b38319069a1f443eb8ad115c2211c005867714c62754ad3871b122e231c1b68aa706c217c49ce8a3f289615d45444361ab4e245c46386770d2e017402d805700420d821b6c69700ba016c02b898d0be60d864cf86bd05fe24f21a6c9f1069a15fc9908ae0869b27c42bf879b13e20c643ee41fd80ae01640fe43198fb21f4c3ed8ae105cb2b6c2b385750af22784544836114c50af64f885910ace0d343ec87d30fb60af456d8ae10aea278418c82e486c3514451f42bd8fb61f6415e8ab1156e15d42bc89e10e2629b4528997114410d364f8834d0fa21f5c1b68361155e2adc2c0857912c22944bfe892100164fccad389bc86c3017402d836086db017402d8abd06c31ab4a6f434d93e2017402d834d06b31ab4aa0434d8ace017402b8aaf156215fc40f8abd0e6a636c49188c5069a4c4c55b434d869a1caccc089bc869b1f6455786032cc62a3a18cca3f28a22a22172c05d00b22af453184cb0e9d074e1c581d2858f1bc437c873111510af602e805b0d465502132c05d00ae01641e6419d8d6e01d403c82d5060a067212fd5c3298a13b428b872d0b61096e1e5843084930fa49ef92e2848f0e2c389873912ba21e448083ff07d20faccc092e101d61124c35423d847a1552122c5f5271608f61c28988845f0824c8b422bab3a569c0058146843758641f486e107ae21e20d8d59f036201ca0f9c6a512bd07a6ac685e083171d34ae840098012051c606821b0771051e0c58bf30b122c1c0c58bf303d2303c0f98575028d07ce2b784d317cd051e0c58bf3028e2f3c97e81812e1107a60c58bf300121a7a0c5c0090316303cc9e81e917ba157c33f8147179e020458341e983d22c1c0c58c0f001225dc99c82770f4d07a60a38bcf0316303c0f482d9121e3664a318bfa83d300242b5943917cd062e0c58b71028e2f3c00499b32f422c1c104996907ba2f9c94a91810ad21cf49fa855f25fa248c4948bdd0f661fbc06085032d123af20c5c147179e2a3433f86770cf62f743d393d317f5051e1e1818b028e0edc5834147938e29ac5f9821b001207cc60681e9028e303a0c5c9c714d62fcc10d800903e630340f48c0f03262c1c0a3c56d028e4e640c541f3878e1eaa0f4c00903d22fcc2bb83d483d30024bd3800903d2064c11541e980122c1ca8b8009043606c41d8874b17ce0634c008bdc831b66442af87e6831708645ee415b88d25ebc35382e511a900260048bcf078649dc4e38009179e08645ee818d0316056a0c6cc0f001233645e7418b80122f3c0c58bf3160e15b49cc814682ef21bc492954e801300240add321181900260bb818b17e6056c1048009181e55645ee84590cfe0ebcc0f8b708013056c10485830fa61e9c004859a82ef06040bb856725fa15fc60741778302062c5f981772ab22f742af8627309505de0c58bf3181e55640bb855f17b9056e0c58bf3160e5e84607815b0fa61e9a0adc18b17e619dc040855f02b5062e4e39321181a15d426d818b181e1f4c3d3858927f25c240048b07033e2f3c0c687110e32235c5fd81af035a08d4c04418d88ee612a0c5c57503164c645e7418ba6423034a5d8bdd0cfe271c10d8a8d06562dc20add55917b9056629e8b14828f53cc9b98b710c7e3002094c1a709d9046e13682710d79039644f818a814b0e1c1c4972c813f116420240998ace0e72014c6f1092d009e02c8f031ec200a404c8f2d004e3ba40dc81af1e2e063408d872702126132013c09900523d8402e8f7100b23c0c0808129031a29bc1d880271ef613f421d96c2813301747b88f61036e394c0d58f1700b2) (ReplayFast.packedGroup 6 0x144134833d05d626dc403881d002637fa288c6750c711426cc084f9a8fa4b8a26bc6870a7a14e41b686d289670c4414b98c288b7116c22e87de88cb041c081854e88bf38043f9409b8ad666b200dc09b00350ee62bc98f886770f0cbd6433789a20cdc37f431988be27120f0c31903c22bfa18cc56d1205067638d9956828f13bc4bc84ec81971c6c38987c3028d030e29c8056808f0cec27c8b77008e0ee45bf979f17061c4c0618b850fa61a940e9819d16ea032c5bc995712ee2b92065c13b0e6215dcaff8539019506761e4813b0d0e1cc4ca6940501825fdc2328319033a0f2a061c04707722dfcbcf8b830e260cec27c8b7709662b942c48b7932e2030c5ba44b3808e0ee45bf979f17060cec27c8b770ade543c49093f303a636645bd43b980160cee5b283b9170a4cb45bc84b316fe14243e68b830676135a284c4b316fe0ee45c28277265a2de45b2960f17060cec99c8ae48677011c27c8b7709861e3c39c95a7031a245c48a8b751b56231419d44b387722e143e986a50966626c57244ff8abe495a259c4f9265a2de4bcf8b8316ee063428443b987724cb45bc43b989fe2e0c34884ff17060ee4bcf84b289ff13e45bb8569008e2d9438b944b0a1112ce27c8b770ad2011c3d78b6507161c5c39c875512f62dfc3ee869931ae555c49289230be2180c3058609118e21844628b7b25c24e442928221273a2dd433c8347068204143fc84b306121afa27cc4ff008e14445bf8cf1008e14445bf8713170a15ec265852d30f2106c27c85538b5e14beca383128a23132c023935d170a1cd4282930f04122de4572856d2fa24e64284d55916e914162bc93c489f3011c1c5884116c9135e2c78ae4808f13fc26b82091702011c5bb853509ae136e2c0859a808f2e040238b8509ae1604104858916f215a429d95590b3a2dd43ed81e316fd135e5c0804707c62e1457284db16ee15bc27c932117065f4c94c892127e61f6c5bf95a709ad13e62ba84f889ff4c845c144f995ca011c5c284db16ee15bc5bc955916ea170c5c193992fa5136e2bc804707c62e1457284db0f2e37dc2b68b7889b7011c5c28723099614bc344878331f2106c27a85dd06250936265824c89af002c5b2424d8e46107c3c14231849a08c225dc6b50975067614c919a806300c401680b90339135614e846b0ce112e63559817331a550225bc5790a2d127e1c58be4892f0c9c39897c32e46277a247c25507c50a2e04d828d0516006a025c6a30095120e0c4831d2cca593a1ebc1512a15063e1ee82092faa063c1eb4469844258b2228c31d3386402215ec2bd043110de38d867f293510c634b87c088331cd4389880b120223fcaa992ff27e64b6c48985450f69103e29781710ec9102629e8056880f104401c43fd860a01f2013c0270e5d02ee01380ba8433009c10c41fb804e07ea1fac0270b690f6601384f887af009c4c543d5804e13521e6c02709ad04be013812e8797009c3b54127804e049a1e3c02707b10ede0138844875f009c3114393804e14121b9c027081d0dbe013848e86db009c1fe42ad804e0ab2155c02705550bc601382f0857f009c15f4229804e08a21b0c02712810d3601389ec84a3009c128432b804e24e218cc02712e50b9601389f8814f009c05340c3804e030a15ec02715410a560138a9484cb009c4da423b804e2a120fec0270655074e0138a9a839b009cb6c419d804e2972048c02714a501ee01392e680f3009c51d4077804e200203ac0271465017601388e880b7009c5124059804e286201cc0270071015e0138090809b19d4c9b402b8e6a5e3a013c04d004e074caac8057005601dc03a807900f6016c51f80591512002c2af89d52b4e49e448783c3265227c42c08a072c3625d202dc04d03a6009c015955900ae016c02e80591429017634c800b1352569c48792db2f9e239c4a599690475016e026802703a6015c01589f100b2159c0f1999312424fccad3805a80af00ac0ce81cd327e266c02e805713e20164bbe85791502115c52f836f08090736c9f8ae080b315d44f8402b80b22b2402e8057005506860c981a080b32b444f885810af2258c52a97d306c22482015c81f0771009e015804d251a0734809805d250a10e402b802701c61adc02c889b0979016602c972121690736015804d251a0174942843900ae009c0718059216a1adc0fe81cd2502139494784fd02ba20e20fec0e30972225c44c941b282a5b8cb9c9111035a3af20e6c479252900ae02e80570056159c253402b805601344f881cd03fa15fc17241fd809a00ac0e6805700ba64ac234877f13c218840e98a3f15122a9c42387192896298a0e9c57f13e107364f897530afe2b82015c04d00ae017401589f13256115c2349753039a2b5c540950f12424eec2c0857912de297cb27818106d907364f0805700ba64ac23486a703a6015c02e992b08d22784a8781fd142a24849dd84570d4e27c43d786b70b020994b278181039907f649093f325c5074e53c8a2f27324dcc3da8733130500ae4f0805d0c2e0134015805700f61dfc31084192ea6074c29d877115a5074e51b8a211aae28720e6c76d25d60f8a02dc00b136501364f882bd06320a54026805b039a1e9c3ec8ad6839b013402d89f1057a0c6414a856726e624849dd8923118a165403b805d00ae016403c85750b02)) (q (ReplayFast.packedGroup 6 0x156408c8c9d0ace1b54080812119e23262080cb2f2642156464e8567192a1cec08f813902021dea090c82f0f5a08a42cf41198f36327408c86d52ab204e42b387dd023e1cec64a882f0f5a08a4424411f8d3210dc00580d482332cbcaac87d90ab232743ed8c990e6a04e433f8121192a04645ca86a1151a047a090cb2f2ab21f642ac8c9d0fb632643898735027219fc34e949a823f10dc611834d01a90466a788b2f2ab21f642ac8c9d0fb661446498c990e6a04e428480d502760c9c27c823c8203106c64a93312a624ee42f9868b192503fe39e84c32942243c3d1863b0c82522207ec133079503de1cf92d5132103ce104857d0b3903a6a66964e81bb026c45c88bd0b0a1baa06dc68711a9028e35380a281ab1ebc0f040d38af2096a064c79702b502c6182821a815f058c29340a181820dca01ec72d007900660478018802709cc009409d87ba034a04ac715128d00c61e4803080df1f4c2e840558f32236a028c299046101163cc833680871d0c090403d882a0ebcc6240198e5a1054b9285d680271b7c1af8217082a184c02240118de20dea000c00124ea004485580190faa13f493581f5012a004c00cc011215600641d990068027000493a801121560064803810100a2004cb709272802700448558019200e04040ab8125104222c440e888d000249d427e926b0faa13dc6f7806f0a561d540099173007a48ecc59826d04c648048f1849b01421a0c17086c4807b01bc12e8179007a49fc137860b240203ec225926724e626bc93c403d82f200448558019200e04040ab844f24e612840e68f611d7207dc93c4013802242ac00c900702022364100800124ea004485584fd24d6010c3ea4001802600048b9857b00a9004e00091730af600448558019200e014410881c7220e4984306807d015e17bc0009173002242ac93981cf007a49f2000c011215600648038157007e01440bd859324e649f493c809d31320754079910724c2077c0d4860d05e63ae403e91e301d211fc00082612fce499c21c844724d649fcae782b92476004c8dd40af84c209b48f183652475027600c900700225a7c8554055802242ac00c9711200d00f621c8054803349cc00c80af220e00f406d80f31ec2027493a801121560574407403d807a027600c859324f2004485580af220e042400c927d03aa15140d9811f1d7100f693a8445002242ac0ae80af220e00640b9805124f2027475c803d08fe03a4b7f88031012507c3fb88a104ba12fc02b85270a5613f4305926b089e49fa057c1a7003102760d9801880ab49ac021c4a1042100668b9857b24f2006475c85a309ca499c5699273087e02ba00cc01922e615ec0088143215500660d691068023004402180b08023015402191730af600646f780dd040e004480384e709be0272008c837103220d4a0d801901aa010c8b988d92dd6004488380c903ce3d8206ec04322e637bc0b2815f2476401c1b18494803303540219173003249f40e281cb2db6441a06ac043003263fa058c0190b39027620f9260808700640218598812f0c1c22f4043841249e42968d3f220e49cc6f7964b01fe04640219267101a01561bb926080875f0c803801924fa151423c85611186498440d8367024a058491d40198032164c02180551d7203a493940558086025c02a926a812f12847b0809581c649ca02ac05524ce00643dd923b012a06cc883900724ea49e40b48c8124e5015600c87bb2476025402181b3220e401c93a8055240256dc41088b102da49cc07197751ec249fc22980fc80ab03bc9394043a4ea00640218eb903660254883900702061eec91d8169012e49ac02a843b0ff209b41349201056e46ea04bc095220e040c00c80f70f7648ec0b4816d0942160cb2d87f904ba09c44fe927e80871eec91d927502d20254883801902da079404b926b0a26160cba182df01fe401c939819908f6499c16180430ff1025e3dd8097012a02c48834097812a441c04b87bb013902c693a803d2476276405840958f76006469f81eb034e13dc289926b03523ae406a8f61012a037493a843b00aa401c01f923b0ed24d8c04ed2730086312493340198f7604b493584a106e249d42c19173003215ecb2d82a901390dc68b9923b02ca04b4935857b03d6441c1b88207106a506c25095471ec10dc60f5910722e607240fac4a11ec104b68b981f503d6441c3dd923b06e207140e496cd1ec24984016812d07ca01f21b8c1f503d6441c1b89007020645cc2bd88d886e3006415441f5803207d4154c90724c107d693a843b22e601542bd87bb013b401c04e9274808748ec1348042813b45cc01f923b02ce027491d826323c60dd49304043855246ea00cc043200e143493a851324d610ec8b9816709ee149cb6188a700322222021c51522e615ec02187bb03e9010e6f7804324ce25141b8926083eb48ec28692750a2649ac21d805522e6059c27b81f526c605ac0878def04c609c413491e324fe46ec2e5896a83eb07d49304583888a49ca2bdc0ed24e50aa691d8def04c609b413891e324020aa493f42c380aa596c250926a8553648c4d282a883330b0cabc405380a6066212fc4cb04bd15de141807a885f0ba4bb842fd8af64b92069c6af04b24b3c1eb82fd085e034c11d45758e8a17da2aac5350b350bae076985c823f025c074811e8027) (q (ReplayFast.packedGroup 6 0x1b9c10189c8803b1e5438f8bcd28ca30fc687852e802300ec2bf98030fa61f343e8879500221e9c00e8bbb0e3e302406e9884803b1f4c2bf98030076004400e867f0cf6022c3e887a70e261e5438f852d01621cb4a3294c517b6048cc4e40b18cf62fe43f4879d0399022e5c69465175900763e9858f0afe600c00887d10f4e00ec3ca959d121e4ca400e8af10e3e2dbca38818103120bf4c2a401d8fa6163c2bf80110fa21e9c01d87952eae663c38f8210802300ec2bf858f19b21f4c3e687d100220c14045801d0cee204cbab885511da00241aa97eb0e2610c411f85f108ee605c581401d81161f443e687d319b2163c2bf803b0022007433a8679016261fc5fe946517bd02c666f9465191900763e887cd19b2163c2bf803b0fa600440459803265a079406980b1003a037610093c481630c1400497f30a5a02c2069c69b051a1d3447788ed10d6231497f87e900122c241d684cb0a5a1b8444180b181a6300a045c03b0f2a1c7a008c7950e3e600c008800916e61c4c296802526fe106c48b88dd0a92651c5b64011b0060c7404595a70e36245c48a8dab10c202c457984cb0a5a0e2c1a1812304be13b413a84012c0a0042058c52d01b9022ec018af5265a265c5df81e503120b74ca38bb6807715fcc01858f19b21f4c3e687d103321e4407281dd011602c418e803b11822bd49968bbf0e72079438b81890ad6130c1a598c9074d00ee13b95a7122a218401d80dd15d22bcc49d824681bb1c6c33b831d292a06040c480dd2e122e9a06ed5a712361fbc1c581f107d502c60048b7316d22b8c33b959d121e279ca368b6a81170774182869b03ee002406e86770e26204c23b80b1044a2d6443c88ed02ca250c08d838f0115037634d8b0917d24cb45fa82072ab203745ef42078cea19e45fe946317bd07de13b801d03e308042cd41dd8f4e07dc0f88b5b18124cb4656831d0e2e332439c81dc83e31c4c0f88be5093e5d5c1e7867f0cf6088442f813883e31c4c39c82070cfe19ec0f898850422085ca5c983883e3081c33d867f0e721c4c10081f1307221b42c28861118a246c3d487a1042e0c741c5863d0686130c55d820f0ac1085e5ed80bb17f107c6103867f0e721c4c0c08211063a0e2c4c3863d2d0213042a381230aae07c4636421183022c14b84818917e1081eace998f2eae243c0c08b0513ce5c245f841f797762dbc4c9898f17361c6c1c5895d0e7221e448083ff07d20faccc092e101d609bc224885a83eb074c65c40e58fa21f4c00587a703ea0c9c42081990afe1334072985503ee556463641f78cfe4b8ccc7891b03021fbc46789a281cb1f443e9800b0f4e07d43898199108213042bf98030b1e07dc5998af1051a07e4ace89172ab22c9c072944a83f319fcaac8b2683ef1c4c0c4892b03ce556409c41e7831215ac4f3890f2b3a190c0f341f58016210426081990afe600c2c787d30f9a2d6c5dd8cad051a1334664856b2ab22e6464440dd88b203720ccc58f19b21f4c3e687d10332002c58b8c511852032c9968c3532ae07d20ccccd90afe163c3e987cd0fa24cb40cc8b1718a230a461a818d03eb556460d4199a65a600c02383050d3607dc0cc89f318aa27dc0048c2b186e032cad397970042655c112891b07120e1c22387ef2fce03b417d4199b006011c3a6980b03ee4cb40fc81f50e7215ac10881992ab2081a0ccc69b060a1c5c1c5989f0332310ca318c1f0cf258bc2f885fb062656541b2825302d247da108d803008e1d34c05932d03f215ac39c869b060a0d7410387170716627c60f86792c5e17c42fd83132b2a619c1ba836504a6109cbcc822922c9081e5e88bc50196512a0fccc39313e2f220fbcb1911222c6a0facc2d313e2f1a0f4c0cb26fd079e32087b883cb2fd45d48ccd30fe30e20f0c38b17e907560ea81d71df9077e3bc970483b324949cb41cf83024bf2045c2eb05f500465a4838b0e26569c48a88c530822d1c6788b4f039e1d540088aed2f36336458940118e921e541ef92cf04b2568cbe68a650022022c2f29742839f0e2cbcb980315d90736389937f25c6556463b41cb8a6a03ca0ccc60305dd027604e83d7259e0a7c151833314ed05e61b697ca82e7169c34e873b0a1e23320b6c7db017e1e1a042c0852dc905a66b2969905da1a1c4e1416592ca0e2c49f415f9e2a07648224157a52207647b140c7817e1f6c1a986d6816b46e491a409186ea4c1a02ac29b2ca606a4048853b00a9024614d963905920244b7a83bb0b36069c0fc80c7016a0b1427640918b360244bd881a732a5024614d98bd0b32015416481f9016a58e41af816504fe1d8c0af8157034e02420b2d5fd30ae16ec0d383ba82bf09fc3cc891903d1021e0a3808718e5015614d98bd311201540aec7dd0001055e3bb8a4109d9053e2ac866716c5051e09c856f0ad22c8205fc7db017e053c0ab87730c42051a0abc7db02ae053e3ed85a302ea1f6c0a7948f036a06cc17293f13179053e39181750fb603ec0a7415b8d0e0b420abc50b0b75053e3a38392825b1e7c096873e82871f6c2d1413382ce4ec2096c62b0c5a08a2090c36d31d5046601680330ea6053a080cb2f0ace4c842ac81190202167c090811f1929048659793210ab2040435381190ace167c106820b079a324c38c867b0ca6327208fc7bf0b5208a2080cb2f2642) (ReplayFast.packedGroup 6 0x245448788c52652091411e8cc50be21a8c2d487512e8a17ac12d82573072060405b95590b6102de09d80cb0562165c29e80b71549092602081d317ed085e08687db00c1043602081e517ed01fe020834d17ed018614f804187ae0ce40208219078631cc33f806100fe332c29d8723021a51d45d5410d87ae569c48b88c72f2e5fac1c285f12bfa20f203fc06100820f0c3ed800080c30ce4020821918e60f0c1eb8a83150e333c0ae800100c23274296807e80c319fcace8915118a1ce4cc092e10892149448d87ef10c20e2c38d824907d60bfc075826f042e0cea020c3d70e3630ec3168643051a0c2c66595a7122a246c46287ef0082333c0ee838b3082096c2f8876107d6148c2ef40418a760f5c1858ccb2b4e24544308917118e36ac61d862d051a2eac14882930c92190c144831d0e362a0c54394950082331428f95a32ea22d142f88cbd0306018435e83810b7e03bc17f8307087e0884086834307121f8c3ef8403271a31ca086c30700c203bcad3891b0fde0cf41f58061070210fcc50404187ae30ec18e862d0c861c6c18594950302332cad3891b0fde2454430828d175601041c283eb137e0d0c1008221024660f42d1876f037602e41e5404187ae0c2c66595a7122a218461d831d0e36173c0208345024621942dd8c9d0982606a020c3d718760c7431686430e360c2ca4a8ccb2b4e245c46e8915051a2eac1498649044260f40208c9d07ae30ec18e862d0c861c6ca4a8181051a2eac432813101561ad42bc83d48083173cc0d810d098a1c8c02082f932f50c2e31b8c3b0c5a0a345d5864305120f5c38d937d122e36ac18583850c7a188431c8cbc8c7b14ec31b46398e460c44343997b0be25eec11084b3059660f405c81b907951886390862132f50c2e1eb871b0c5a190c9be891510c230ec4ae8879063a525435b828d07d20fac4df830b068518de35b8c3b0c5a0a345d58643063a0f5c38d8ccf0716567448a890f1236218499487ef2c5a0d0c11084b3018231cc1d3824906160faa316cc3b063a0f5c38d89e510da161448d937d1b3219fc65e8c730c4f2184195407f87ae31cc33f84cb29962fdc38d937d122a2184313872d298a048c98d8c3b063a0d0c1a2838b044201fc6674627997a0f5c26594cb17ee1f6c6678d0f077233122c6c58d0f49188e3528178810f021c0a746178cb219b41654613809e1ef2017c02f0066156a138d32104e1078699081e0829f4c840a7415da6420572304d32110b117de99086668bdf4c8442145e7a64219922acd3210ab1008e990802287234c841c8426ba64209aa187d321061d179699093768bc34c84be045dda642642a2ebd321214d174699093788b9f4c84a1945cba64225b22e4d32112d1077699081dc8b874c8453f45b5a64229ea2d9d3211585160e9908ce28af74c8451a4561a6422ea22abd32116e5154e9908b9e8a8f4c8457a4537a64232c2297d32118a914ae9908c2c8a2b4c845e84513a64227fa287d32113f514369908ccc89fb4c845a144f9a64230e2279d3211935139e9908cc289cb4c8460444dfa6422d8a266d321163512fe9908b54893f4c84675449ba6422efa24ad32119ed123e9908b5a88f74c846544477a642316222fd32119dd112e9908cac88774c8466d4439a6422eea219d321192110c69908cf4883f4c8462843d7a64233421d9d32119910e569908ce687274c84563438fa64230421bdd32116110dde9908be886e74c845fa4371a642300a1b1d32119110d7e9908b9086bb4c845954353a64231c21a5d32117bd0cde9908c1e86674c846414321a64228c217ed32119750bbe9908b4c85d74c845fe42e1a642328a16fd3211885039e073942a81c73d9c071928c85a324d402c42c9872e24da028c33100a108b60089438816b02d480141f3845a07ca162d32d16810b0e18088de85731b1c36589a085631cc409d805909e50aae38d97a4855309542e442a383364c2214fcccb00162fda092c6510729040e0818857024909fe0ca827284eb4e0c5a941218d46015c30d812084e723f41998331055509c61899947185909b62b6839c84d3169c34e806484c717c42fa853684c31d4c515425d8312287a12dd82d1755094e1589341248908c6101838907d508960e2856f0ada040210dc5f10bf6084210bc7f3044220641a08347064257ca108c537008d083ebe181ba840f123c1bf41f7a6f61ed20eec0110fb9046e0cc86b702360644989411b83ba046a0f2c3c90001077699081cd16be569c487932925b619dc0c88b6103ba2d0458c831d0e36553c49694950ace2cd40c092e483bb2d7cad3890f25b606445b0871b0cee635c59a8653328e2d4a0e6c3c3000106669908b5e83230044210416583121f2208dc00b0011039639c84c3303a026a06ec1b509dd034e04d93272805030e02c8295026e04c4396803900b2104427596550185032e09d84ec81634f24ca38cbe811745f4219403b863a1c5c47c40258abe020200ec191301900462c78cd90fa61f343e8857f0076004400e808b18aa002c296802517a2106c38b838b0aa5022e66c857f00221f443e687d30b1e00ec00e9803008e032c9bf891b0fde4f1410082fa803b600c02384f70f2a1e9c58b8c5113d627bc389871f0a5a2f341c5801d1836097c97182490246245448d830310c223143f7834307d6))))) (q (q (q (ReplayFast.packedGroup 6 0x556459440cfb21e14140038b61320e00242ca82750e761a740f980cf086e2ca20f9c71b2f4a2c6207cc6a701f219fc4d58b2081f303240088b450e6a1c4c9be890f25b662b4575865728ea544c9b9856703561c4c9be8915118a00445a2873507820c2c57f40c984ee032407c867f321e4cb40f98421168a19fc389937d121e4b6c0008b2f0e7262b457586572a264dcc2b398f483e72cbc39c871316224df4487842125b64ca45a2954f2936159c34e859f023e2cf20c5c52d04be16740da800081f34cb427e40c981f20d7406484fc81f309dc0c58b2119ae1a149fe99510506114cc0080f900f665649fe9951050608a20c5c35503161a140f9846330e666ac200800105761b5c2f8838128c22d3a0c5c35503162cb21aad4bb00021cd438983c30792024cbd28afa81931a140644277968263dc00040bf8efa02fa03ec4290a3901d648f8399091e175c21f874106aa1c84008827700fa0a1cad480750b450d5617780110732123c48f854707e64d942eb88c70d3619d435e85f1131a0d5425f443f8732247c2eb83f3118e123c2a3869b033210fcb1582ee887f247c1cc81dd07e64d942478547087e17c41358355b02e1aac11f835529fe133221fc399123e06641f988c70a8e123cbf5867906ba1ac448f85470732123c4d5930d099a61fc1bd43f390de247c2a38399091e33641f984cc849b09340ee43f380160fc63f4837a876f1c7c1bd43998e9a0e621d5c1d306f50e662bf99ae867b0284087c5790a5a132c3a284b7084a15541cc8228814315e43c184cb0a5a16ec0878723291a1d143c284b7084a155411482830c5206d405085b0866f568c575432b863a0e2ca3883eb2dd60d0a185d83725c10be645d867b1aae0a34a4d8b3d15d61cd4ad18b410c3a187c114855482af055c85842b18c5208a212ac747188d093e574863f1661066ea8983d128ea06bc0cd824f04aa0f2a14fd98125c20e2c2f8844907d60fa4bb2820504de08843fc8346852b246c49493028513060413940198d1a089c0cb9467055e006420882290072066cc064285862e30f213fd475065e07f415181c1846a0eda013c68703a604ec398836d295660d4018826d079664940e080bd1a2a009c11b96be8383070c0e082090d6509b609d84cf09a2156c02c425b872e538212bc00b0431075e391883c829304dc0a441d59ec6075c886415f892607540af42178d42085c449890f0db61e82124cd9928fa0252122c95d1242553c3ce930283fb0a6c3468287270a5eaa099c1330a0d07a635b812f83ba0732024c049196604bc615853703d206041228009110e07f43d386772b4e2a3448b890f173a231c96d9329052e0124659812f185614dc33b8a8d173a1a64aa786530ace329c28f8b352e1208920fec12f1856012465985370012221c3438249194219ec6cc8a8d121e2e7496d9329052e0c44aa78653194e57bc1ee8b3503fa0892124c12f185601246598537049204e433f8a8d173a53c43298ca6849304bc6158049196614dc18e978f0e76650c6534245809232cc0978c2b0a6e0f2400081dd04922e74546867b048909260248cb3079214dcb0594eb194202f46ab8ca7064e04d4ad192cf050a53820f4c049196604bc615853703d20f2400097bd03ba3284986960b02720fcc5ce41e9825e30ac29b8009110e0c740f48631075619ec33f886d1942189c09c41e9825e30ac29b8009063a221c32194948093004447d8b9d009206040978c2b3072161448d81e9000206ac03741e98a6e07a43d342458cfe32849868138809300440f282450ace00240978c2b0a6e1d3447d93f7173a01243d34245848a157464c42458a6e221c00482450b1e2cd2122c12f18560c7429b933703120b642af949510ba04e433d832b194104be9c7895b19b232cc59a8245025e612464c8537044e5ec415e8ca10302153409c412f973a336465986a1166a091429b98b7193208641e181390cfe157c0f187a707e204ba122d8b70449085e14686a10fe1046e08d87a6821b30d418e8bf0820b2cfc2af8b26819f1a142bc83190dd1024e996800d982a003419b81911842043460e8b0d020a058c06780931789058e39a89151246528cace4093961a041443088c5012504160c88c210ad2040ecb48138819f064461083370792074c60b99690412366409c8a0b262d024e586819118420cdc0868c1d0e261cd41c5998125c217c422480930db21a840c780468127148c0c88c21066e043460e87130e6a033c60d863b0c8219ec3d88c1712421cb4bb284c7277608841a38341024604140b196c30796593c0498102801b06446108337182a043460e87130e6a033c60d89d713b615b4be897b91246248443088c527764fcc1ff959d1b32190460b872d03a62f141c5998125c25e341f485f104de1124102973f0c020884b27800d068d0436067812d1835033e086821704fe3054067858d0271033e0c88c210e7a0cdc0058bc50e361a6433b80ce842f2c340058337178a1c6c0c88c21265a09b460a410d8322308419b86990cee307439a8713265a30540868b0d0ada1b62086c3370322308460e87350e264cb460a86990cee65a409c80cf8ad21b6205bc0bd019d01fe07d95c480c364b41578295082a04dc02b404187ae01045fb807f187601840868217199e0c9cc83813b193a1ce41248cbd1b32) (ReplayFast.packedGroup 6 0x1c6c09e890f26521fa4058858b30a902c60588cca81cb14640974063a65a03940c08023192e0504086839700c6332c39e9955186a4bf4152813f0daa2e9449080e8821b008c3d381dd0e26000409e890f021a0f0461a41418046325c5f8871b027a243c96d810d186a336466597d303262cfa09ec0231b324df465c867f027903969968c97004603944878d991972518c636867f25c64df43d3871b0a762fc4392813b06b6173427640e5a5b6043461a8cd92a260394665410da6524b6c011810d19961cf4be998ad167e2e94074d3c901d104361d099cf00220f7c0008ba532660f24086413f80464fcc4ae8d9903ea2fc209ed46318d9049e5ed946317f103ce33d813928c6327a058c4d3016103a606b8cbe81cb1cf4c568ba48047008c07280f3083d03960728127091e008c07481fb03b9049e011801108624cb4bd083b281d3008c008843101d2039421c94f312424bfc093841f0fd2641c2724127804603ce072851903b9008e09e80e5045a0394093813f01e603a43d3848f09ca10c499683b32a1e248497f961b083e0e2c39a8717124623143ae931b328e008a093c0e5045a10c409383950e76179c99683b30396123c0a08873083d050628c80e4824f651c072407d8a6a1d4c105820d024e142c3c38079085201f41b585ec827b641c07240e9a65a0ecc07280e9086215b4247813d01e604fe29680e4827b4cb41d980e9086215b424780e50b1a0772074c22d01cb03a409e83b301ca065424740e5827a0ecc072844b0ade672c218413d81ca112c2b4856b057610c2072c13d083e03a40c0844b265a0ecc09f84310f2a1d342c786b1091e0504272947110da21c43f6964f08b20d8c07287a70e461a4c4dd40e5863a1e4438b80e4828304f4074932d027e10c42c786b10e9a1e54398832713760b243d381dd0f8a0f24346869329c2657421d8363070a0d9411084b92c060e5209fd32d076604f420f80e90302112c4e8831b063a13941e4825b01d20604225932d07661e9c1a2950e827b03a409e819f076504f666c8431027a123c225873d0ad603a40c083452fa104f60c980e981d2064421840e9889603a42b4856f0766162424740e9b076112c39e83b305960b1407483dd07a610e420f951f124a248497f87e909ca0c2caac83633242074c21d40e987660b2c162844b0e7a123c16b834f01d2106c9678359087208fca8f813f116903a624782d705960b14225813d12424eecb278459027e08fc0748358827f11641b184570d5a123c16b87af027e1c3c1f1413f84b235ac4cc413daa1a112a074c2cb0896130c39e85010a0e04fc0a0813d0bb60b5c65585b30726053425a889b112e212c07481db2c9e1fb4493951f0f6210e412586492a2608541d6841e83b716cc1c9865108b6090410a8439075a09d2074c4450e7a184caad81db01d220cc323945c829b4464250814d0b2a44720edc6132ab6076a1a7c3b305ae112c1ca9373068b24849dd964f06171164aac836285af0624975841e8597112c39e88a30f664eec49193732a3e1ec41ca84390c8e544c06b964f083e062424742c588961cf41658581058a082409e983728150b2e225848f123a107c0c48abe858b160443142bb8b1e123a141c7350e7a01220f9c1f30331039e13380e684ef544ca3a81af0e46146429d819b09dd09d6a89841e8473664ca8787a682f73bd483a82d720f9057603a84de825309f41a740cd8ea217a2061c27704ea077413b868102f6057424a812918ae1c6c18e95a5122a243c4309329019a030c11a823928e202e40c081bb0416083401e822881871a04c1e97650c4a12cc05cc0bd0172030a066c72d024604dc0988345044260f4bb285d90d9a0ebc208820d007203345624277892a33846cc812918ae09dc004890f265251c40bd812918ae063c9968b610312333a13bc17b03ba08de09d873131221a1c14b831107920a1401882cb026a09b411b8d1482f707740ae84950252315c5e09757001204ec1e481d319c23664487891b0e024ca43f78385307260fc1f5415d892a19fc33d8c8f27a63382094c34d0252256c5e04129a71e04a4c5b804082532d8416a832f001212542f7879926120af4151829b07860604647815d077a655c142856700920364271931b0a5a4f14cb583fb02510516b4788d500ba05f42d140ed80224b8c6cc8b2d27a62d3a064c12d03e61c4c09680c90abe516448793ed01f6467c2cf92b90ace15e407693c128a2503c0a284c921962364be1902e81f704b410080fb050605ec105820d000206dc0da84dd27de2ca4276840104ee1a943548b2d15ce13641e48afa84ef1b5c1e685f107022c8a0bdc0fb09ba164c206817b0a460a0c09680c9000206dc9f78b290c4606d413b428381f611c4000828302f6164c36b84dd036e2b4c10683af0b626682141c1b5025a03242af92c50506159c2cc42838abe1164a83890f27da40bc2328917112a121ca1296c281f7080409680c905fe03ec141855f058a541a07dc00101f6082c0db93ef093215dc9c0428380020a0c0da82ff0402082c15d82c590fa246a15dcd9906da2c8c20a84ec850704b459480fb000206d4064852302f6164c13b86a5294e0f345928249164509de2a18b2d0e6a062c09c80872066058cb4f999c83e7033c0f98b6084eb074c00441f380920b142b480ff0abe)) (q (ReplayFast.packedGroup 6 0x47c106820b097e0254291801b05de1cb401e83cd01161654210401b88b2130c46e878d0e2a19f4cd298bf303605cc134841d042a042c00d4095844a0b240cc815d1452025420d82ef084216541e6431583ca0604c1d815d0592066439a807503ca060425087b112421f9427e84c300160dec38b92eb099a193c18e84b883cb1f94164819900ea12cc49189212776079499684fd029e152cb2789b10c96116422e835d062a1c54249431582ba1e3416481990e6a133427e84c30b96172447c8227864a0c8c3f088c30ac90796c5b87e509660d8411384c712424eec27e964f08b20d7418c81e508720c54112890b2d5233ca113c32f124623140ae82c903321cd4135998106f6089c1df848e86c301d4267879909ae0d8456544d7896624849dd87e5316e086427e863306b9133ec5b814e896712cc263c075098b4cb40a744b980ea06041d2858512521284259c15d0592543c0cc44a18ace5c240a742c9a65a0b221fcc3f927450c660f2831885930cf41644405b28e12fa164c4fd0fca130c0ae873d0e460b241ae84590a7604b420298d700160604491892106f64bfc97584cd0a421fa41778547093302ac41f840787960164098840709d50b2624c84cd0592086224cc4fd0fca130c0ae873d00ea053c3da892309320b241bd449982ba1f9439e878d063a253c249d46305dd123e28882ee890f0fe4b7b8868890709140a0c5670b3500360a0800c88db640400641298252003203fc6b700fd011635b8044849b1adc12640fb81f600320a2c145001903e607c800c81db03b40064237846e0032067c0cf001911969e9800c853f0a7c00640c98192003205fc0bf0019118ebb2800c83fb1adc0fe4285850a0032013c02700190ae615c800c88b71a3c006412182420032096c12d0019031e063800c8287050c006416d82da00320adc15b0019047e08f800c82f305e400640a381460032225c65d0019036e06d800c807b00f4006404b8096003219dc33b0019110ec61800c887f135c006443b8966003221cc6e90019001e003800c886359e400643f587ea0032037c06f001910a69fd800c879b0f340064421b3420032001c0030019107ec5e800c882b4e0400643af875e0032208c6f50019103632d800c87e71b4400643df8bf200321e9c4e300190f0629f800c877363ac00643b3888600321b6c36d00190eb6be5800c84d71adc135439988da00321cbc94900190946128800c872b496c0064393b1e60032172c2e500190d8e488800c86b759ac0064359a9d600321aac83100190d3eb05800c868b65140064329b12e0032132c26500190c5ea78800c862b6254006431192a60032185d40500190b66bd6800c85af5ddc00642cba7d20032162d3cb00190aee46a800c854b4ff4006428f8c1e003213fc6250019077635b81dc84eb186c006426d8c320032131c7db0019096e366800c84af1b2c006424b8d920032120c6c7001908e6354800c844b1a9c00641f98d4a00320fac6a3001907ce343800c83cb1a1400641db8d0200320e5c62b0019067e18b800c83370c440064195862a00320c9c6d30019062e367800c82eb1b5c006414d8e261c6c00441418416083435383cd028216c447b41418d4e0f342bb85b10efd04fe0d385932b8504f666c819f032606045a2897100162c2c38d813d0236095c596855f125613042618b3906920ee45ab413d832633640058b0b0e36067c5a2818104ae2cb419e865f125504be24d8ba7175e15345c741298fb608249994127824e15b42b48ae8824f2bdc2b58ba080ff01fc2d140558786015208dc1f3023504961e4826c821b0f2409a41058dda049207fc0e50bed03ce0ba812881cb1ebc112403d811a00f2058c1673221018e38684f48047098c023400d81fe03cc0068023179a33646054023832203cc00680e500c6008c62980b1195e063408240b1801a02c448a886101e6314c296810525da11c4011871b00c6242449585670dda097c0918343071614643d34105801a086464540f3801a03940318189020a03cc11680b11816243c994947081e7039408680630312008c5f2871b063a524ca4a855f01e504360728063004615ac0c689e7121e366409384830c825692082d907020a00440f24105801a03940e280630a8602c436a82d9121d03fe09d83c9008b0004a3581dc801b0394031856d004600349cc87b50dca03a2006c0e5008a018c2b6854300465e840069463187e36646ab890f06264b6ca7997d3051d0116022892127e6008c03180e50ada4e646cc83c3069a08640008c7704fe0772022c32f01ca018c2b681c5004653cc9b997d12fa608e439985190e4620f40228b9b194a22bc0cd40e98abe540c3f6940e81cb03a40ee822f01c903a629d80e50412136a072c191020a008c0748b170f3203fc59980e50e261c6c3d38b05065228b2082c1f9004503965ae80ff1666651c5a885790996008c0748b1726fa245c48a88dd118a14643a9931b01c903fe0118b5d00c6150c2b480ff2ab20412074c0e903ba55645ae80630a86008c082833d16661b5407f40e980c62d7401199b30a86556459381052a0e243c9f6940f0ace062c36a40b180c6008c6cc99891916518c66e406380c6134c05840e58f4e1a545a440b180c6039461a84cb027e24840748841016103a603180e5186a04fc490802317e2) (q (ReplayFast.packedGroup 6 0xcc043867f0ec227d2019c01b01da19fc0658761161500b6019873100ee01e402c8595005a0f2499683a1027662e203cc3c9064e08cccae405980660f246a1859b0452083404a805900f2002c00140798072108c253835701b101660198731005b00b407e4033812a01f403b83a100f2159c02c872d0e461bc437b81dd03e6556411280030b36082c10680a10066033c01a813109da181ca6485b10782116c04789c306c5033e0f9964b04ca0b1c14b83e280671be4378803300a2592c1cf8207058d028608c851707aa1094028822880b3556403c856700fa4cb402c8b2d019e051a02cc0790ace025403e932d00361e2c33f80a1168a2c2c2af84590e360c7400f95a515ee245c48a890f052e36ac9f680cf1672130cc0d85d516ae06043a895a3259e02ac2f8842d04761bfc02c94b12f7e08842df8b4e8143006c54680790ace01f499680cf01aa1c6c496865301420402067c09500ee1d4c130948d099612dc19e8119066216c421581dd07b21a3413240a18ad2006c06a8127166200ac967811b084e07b4114848280f3025403e932d2ab201e407680a10197006ccd9824501d22bfa050c01b0cfe2d14585855f0e36007c1de944b15ee060459c80ab04c215e49ad842b047501e600d807d01da19fc996871100f24df40968915121e046c43092db2652553c5a280cb28a2048c59c857904bd0266114859a80f301e403b409580fa01dc00d86610e0a026405080c9299603742af80952ab203b204ac01b00ee026438286610142032499680dd0abe532c03e9559165a2bec043802b012a033a076c01b165a091457d40dd8e0a1bcc2778de91c4e06bc06e81b91aee364cc318d0c8197006c03e811b0e265f94a168b0a819314ec0ee843e814301dc04c807d003617c405080c91672032c291853b0236077438987392c8a03b2065cb390e0a1bcc00d84eb09de1004be18381169e105c596855f2a0e389c6b0890f09f63e4a064c0a100ee026433686f300fa006c29680c9291a096c06780ed275617c400d840107022d3ca3285cd165a52d422140c980ee0cf40ee40a18cda19ac33086f300fa01dc064852d320e5234a62813703be032c05081dc819717c400d84010702641c12d80cf294a00ac0428b01088602f404540c98132006ccd985f10e0a19ac03e932d019204b408d94a50056106429194cb01aa03a457d40c98e0e1c1437d86f300fa01dc1d081dd0a761de42dd84eb2f8604dc302837f0e160f8c173820d017a034204cd32d00fa010403b801b0132046c0158aff0192006ca6d8b3b0cf6355c546833716790326996801b00fa010403b8099023600ac57f871303ba032459d867b151a08dc57540c980360a3c9868b3d164219fc32940998e0e1c1437d801b025a14ec33b8a8d0b762bac04c85f10ef20cf4be1982706fe113459e409980361c94ad18aff167a1c6c329407d802201da03cc72303b901de0c8801b00024cb403c8099079203242d68cf10d32159c08d88930e7a1cec03b8b2f167a01f4c7f407780f2006c04c80010792032434c88930e761cf4678811b0b5a159c10b833d1662049c12c95a303da187425d822900ee1672064c01b042e04b408d802b068a2b8a04cc079265a006c00083c9013204b4064811b0056556457d4099803600041e48cf10236025457f855f15f60f1c29d8b010b321c6404c409580361a6433b88e50ca233c408d8a8d0e360c74122892d0ca652542b3854502022bac17c8b3d2ea22cea03cc01b265a2d1403c855f2ab22cb203cd32d168a000471b83c900f2643c59c40798986006c3c58b0b0e360c74a6a8915121e606c47c932916ae1ccc39c993302362bdc4178259097601e4623402b863a1c6c0154075803636649718b22807707e4ae0401b82ba0b240cc873500764e5400d8075099a1e641db82c903320e2c03a84cd1246231400d82c903324c6c177938b080901d61648199124602542f8807510c2006ca7b84bf04d617d4177846908c501d603a801a812b006c03a815d12462314164846f033101d6c83837a8077006c0ae86a10d3a151c9f284be8037057416481990e6a1e343f281e50302006c31d86450d421a6434e8547097e544c18b95a3099a0bbc2f88715096624944918dab118a52143ad84010a464cb427e84c30076032c1bd401baab20d740f281810fca057416481990e6a01d425087b1124a248c49092ff307613f4261845902120bbc00d846b08ce08ec085811f0a8e02540ae82c903321cd43d8892125fe074c1f8411faa2613344f283aa8217057416481990e6a1e34326810b0a8e544c266803b0755042e326864302ba647404a410982ba0b240cc87350f62248c49281810f1a169438a867d11f2019418d83a3012b4c24266401b80360c543f2955906ba057416481990e6a01d40f2818109421ec4c1d84fd0986116449188c50f6624949b285cb0b921cb40ed8095083614042838523021245f40858751062e0a3c1cb83290a8e5bb420082ff047e0fdc14582da812b076c11284210952025429e8591011603d415d410bae4e4cc4a33409583b60b240cc815d012a04dc09d808b06f603d423785f1032502569d981bd03760acc338408b807a076c1d780572c6a09ec0c9401b862a1f94aac835d02ba0b240cc873500ea07940c084a10f6260ec27e82251246231449285cb0b92) (ReplayFast.packedGroup 6 0x864a87802d01c901b600780130e6a62dc1e1829b27aa51d4001806d315a5f442b0406d843207a400798b700260a6c19793090f320f4c22b802d1246231414d832f05464f540cb80ff00da07841b9846f0be2006417b82fd2a52139a036c9212776248c462832f2612060415181972c9e0ddc1c5846f0be2006417b82e12a5211ea009d38f002662dc286800f000615b4037892127764bac0c098b70a1a000c2b682190f9e1164b278049005b14b42bc859b034e097a009c01b002600b40a6800f043215b4197806f261224840c093bb27e636649be8c790c824c6c028d64f027100b60a6800f05361edc48792db27aa01bc2b6800280270534c5b800f043231bc33f801300374e3c0014013a6fa243c96d86532fa63304ca38048801f003c24a829b078607a40f981970f3201449c7930700f2004c1b2968f01ee056403e8219010a0064af0967080270cbc984802d043210cc1c7838b07860a6c00982d9083e0cd40d6801b09da0384200808508fa006416b858303ea1e4c22f4013865e4c241e1829b28ea0864219838f050a07cc0cb8799002606b415b806d0a7a05fc048807d843e0992036c2b708660e2c1b6803d0a72168c036858309da096c23e84790f2616c4c33845e80270e3c1c5828502b6070c110813706da00f400985390b46160c12d9603072a117a03cc3c30536003c10c8433065e4c2424a838f07161c5c0f4828503e606a4105878900f2056c07b836d10f6088401e8dab04a6160c200867d0b8901469c7800f316e0f5c24a838f0716086421981e903e600b4197930903024f0445e87ef00a201e610095110f1101460f4800f005a086421998b707ae0f0c197930903024f0445c88951b561e6414d828503e651d40518495071e0e2c38b807900a214e429e801b01ee0db419a4079850a107c0ad81c3032a088409b80f300ae3d4c9268eaf007a1204a8485c50b05014610c8433316e0f5c22c80ad0ae61004028848d067619f42d1858304b6006200dc5910035014610c8433316e0f5c22c8401010a123400c867d0b0500b6c5b8567029e1e640cb81f3053609941e1828528ea0144051996b04524f12007c1e90536053400798b700821edc2af890f12364fb43f7832f261206049e093d500060a6c1e1828503e61e64a3a80a307863d740e8916d07da0bfc3c4400f843207a45f08c8f05360f0c14281f3032e1e6419793d528ea4c240018b9301460e2c0c0800f1e9e03141e99233096a2264a0a80b31d5243ec8ac86150122020c15f82b723e1003e1e1821905364c1c3cc93d503d20a140f9947501462e4c001832f05462f84647814d06ce0d9407b853d026e00b46cc8c7d0e5a003c203402d87160f0c48a891b0fde0fa41f582ff06060c0476f821d05b205ec4298221088a00b203bc01905f901d60ee800080331cb41e195df003101be1e19475095a0864197950f261206041e19475316a4c6ca79812e80c7156407280870abe010202cc7130e2e1452025d797060a219c5ff403588b21222019c1f300960482011c3e306ea11b200dc01b0cc610c40f985a301b6062c0ca84550811006e14d879907a5000e01180590006006c66c8b0a803700cc0018251076a008c02c800300360f44571401b804600d402c80090e6a006c0a698ad0d42248ca4d88c50cf619fc58080bb15f5016601981f300060a6c3cc80350046006c02c81970432046c1c5822504ca018cbdc83e905fe0cec0c982350be201d4a3e846e80c700d402c801b00060f0c08d838b006662dc07c832f261206041da802304320534596855f121224ac91a856709860da41b393d71671016666c8002805b0e2c43088c506821b9c9704003800600b40c88b1c805b006c001802d161e00d458c873500462be4ca383130d3a343c5899463086e024a016c003006a2c6401980590ad24cb401640598036008c0018af9006a2c6439a8163118a11bc2f8805912424fcc6cc92e316264e740494059b15a4dcc1084035825a00ce0198035065e006c09e9308806b00d4019802300360164197851911fa62ac00d87190e362c0406a8aff28c6078c57d4059806a0164019801b0cee1b6c39e873b26fe245c46397eb0a32093a02cc0590be200cc011801b073a16b438c871b16024e7457d855f316e2bfa02cc5f1006a00cc2b3806300b2006c33b871b2b4e62ac329891712361cf446387ef12a22534127987d2f2e0bec22380a480c71e6429a8a2d0f061c8c0314059806a00cc0118519265a035201ac1dd00020f0c019c01b0046000c57c95a7122a23140198b19006a6604c4f821a806b000c39a8739163a08b458740338a76006c011800315f2569c48d87ef121e4b6c0198b1d006a53cc17d856703e101163298312806b000c0198b1d00462be401a8003008e00cc58e86990036008c57c95a7121e4b6c1898211259e07b422793ad0ace026201ac01b0e3624c2019c01111f6011c03f83fc8047002cc838003069a2c3c001834d00464cb45884023864e000c1a68033163a04b458c8735003615a4a288163012604ec4628465162619ec11e9701004500ce00d801101f601ba016c01b01f22c42001c09500ee4cb41d0802d0b2e00cc09d83c9026a0c9c02298b932b6070c0f98225000600d405e82b705ae0ecc1784033aab2148c03e8077265a006c29d852d0236077411280c90be2)))) (q (q (ReplayFast.packedGroup 6 0x10c196847700020c1400d85a50b4e1b74371858308be1d44005838f30fe14cc24a88550c221fac1f0823f305d006e146858907ae19e4032886f0fd2006a021c18f006f00843a98191001614b4265838f0af24e0c25b845f083600dc24a8717071616ba01bc191004200042bc938308be132c3a9852d096e109423b800b071e0c740098003265a0f5c0c484590cf21c8c087948d0f0a5a4c2d887670b8e18a4196983d00f608a405c82ad01a10086001932d0322128c000819107ae116423b809b117a16140c483a7063a006e005838e8003000400d8191086500060008093069a0004049803700860774391853b010e015402181dd0322006c5f08b93009665f401040878322006c5f08037008607740008093003217c40108b9300ab0a849ea800104ee024a021c001039a024a01bc001013a024a000c0370006040c00d81910002002c5f095a7121e4ca43f48b93122a0c7438d803700061624639878b0986606c0214001800200dc001853b025100de0c8801b016e015409c81910002006c4f3890f025a569c01b40558322006c02a84d318e501560c480010322006c00399070cee022c5f040018322006c64787130002000c02a8be1063a0e2c0438139265a31cc0c4961b292a21b429684cb0cf6218463e83430e5a161a043c0010006064400d8c8f010e02de9968c7280ab064400080030036323cc83932d0272021c63940018322006c51c8a3d038a323ccb48139048e2f841d083c9026a00040ee80b08087035c642403780162f8200dc043013a010c007804303424cb4001801b006e015463487191aae0e746359947028d015601b801b0ada0e7400585aa8037010c00d8043316e00dc02a8567332624849f98925118e002c33b8043016e0f0c3468019050e17c44aa82ff2f5658e411a80b8816f02ec01b4055801600dc05b9993124224a49f987ef017614ec021859b04020fb417f8054817705349bf40b7838a010c98d81468087010c05b8003012600dcbd080bb265a2e246378a8d31a203141c140bb812602dc00180372f42032c09c856f125a4bf40c080ba8197010c0498037265a001c2788b88816f040c065873d041216240498037125a033c32186730c7619ecbc587f111264e54370890f025a248497f8913030266145eb80090c1215a4030819f016d0186396820901a60184c9695df055e138405c81ba81a708242f883af0ae214f41c28148819f024c01b892d0e7a010c5468b8916ce15a41cc87b5171e312c49040cb8086024c01b867700162a344968b668087063c021932d012600dc00181470ada4f94635869d0e76355c1a88c69018b074c5eb4043812600dc0218003140a024c01b824525fa0a540c085852a9e24849f98d99017603149968bd7069e31a2062c0370cee08aa05dc12d04e6002c5eb404387ba08240498037039e5f5201bc0cb019e0d7c01b834b069e08da01bc037012602ec0018043018a04e2067c04302721cf405d80030ade00dc049951f12424bfc9dd86a10af60c8499683530bca034c97794ef1362117411340cb808604e405d8003006e024c005834b018b059499683528177063c1af804302721cf42c483530ad200dc049951f12424bfc3f4834b079204d400580b187921cc410485890276009c00e8125126502be02d84aa806f4e3c01b809d825a003a01bc0af013a00da057c30512b60d7a04ec00f013a09dc1af409d8006010c09c856f332624a43f783ed040a1a644ac8389070e15ec19092ed013a62dc1a9409d8ade664c49093bb124a231cb2786412fd61f2cc3e4043813a0d7cc83834b016202bc0a8857d054e024cc3f979b07ce1f3c1c2873b0a6a5dfc199952f0a36010a057d90706964cb41a980af00065f3c49092ff2c36024c059c519001d0276c83834b01624cb41a980af013a000cbe7892125fe586c4ad8092813b0b549968353064207ec1538209013a0f74c1987cf01260ccc0c082dc81634cb41a999690006001c3e78735015e21cc0078092815f1a74ca38332806f002c1a5402f806e00ba052c59f03d6168a051c73909ee62b4031818f0ac215a43da4063829e543a006c20d001a003c29d8078801b0034c8387310412000c105820d265a00440f983c9068a0f8c94a8dfb00c6125c051929907b604fc11289ba801b07cc006802d057500360f98209041a00441a283e3252a4a3c9468dfb088a028c7b380e3001a13dc25e889b1132507ca0a80af2e76404c0d98ebc801b08340f98209068a37ec05180790416036c96a800d09da118401497c306f902560a6937c8123011c02f8556811f1ce4405947d2b3902360f982c507e9022e38d9498810f130c0f34083829a1e8201dc27504da015a008c57f002200ea03fc08b0b61018e031800280fb07cc22d80a280f3082c172816c80df167c207859a8097012c5c9406b84c6003a028c43d115601aa007c34d001d00b629c853d06d9003e14d83c32f2a003a009c753099602342988137029613b41fc94c8801f4e3c97583c300da003c001895b00265ee40a681e9316e08640c0802d1246248443088c527764fccace92e31b3219040378079071612bc5eb931b0ada014203cc6410c765ee439a88f10eba5e341f485f1040a0c0400c8383142e286c2b6964f016101be39a83ff130225fc5b38b8b0ada1544264829e805b003c0098003316e) (q (ReplayFast.packedGroup 6 0x4ac168803105720032065c10d0792002c0608413004d018e0c880628147064405140238322008a061c191018501060c88040818b064417a40bb83220b8a05cc191288d02de0c889d2816706444e740af8322160a055c19117d502a60c883e2813f064424a409383220cb2048c1910945022e0c88476810f064422f408183220f5a03dc191071d01e60c88c0480ef06445e9407583222ffa035c30d0356057a02fc231053d0156c3683ea809b071410786c28023005c008800f068a0f8a025c6590cc2062a010c20d00f1006e14d801707860a1400781f300d60fd200cc1cb0a8205b200bc0550006006400d800f316e005c28c80e4802f002c00d8019002e62dc15e839d0b5a1c6438d80210c11006e996800b2ab2006400b8055000619dc34c80010c5e006c9bf949b073a194c487856701ca4ca401c80e50ace1ccc3178677270618d4189804b0a6a51c40c080ab0d6a166c26580a080734e0c5f7401b803201540018017000218bc34c87110db61b8438c871b029a4e545f68bc91242204c97f8b6b074e14ec0c08498802f005c026801909a600e4cc993c90ace006a01cc05f0016005c00c804d09a60dcc29684cb0ea6249449088dd25fe51c43f481810ac2651c2bc84b70156139c08c841b085608ec01c88f32f7e17cc17e405f802e017c036d32d09f1005e021804d00aa000c00c805f002e15e434c97cf124a23742b6806d0312449c8878d79049901b629684cb0ea613dcca384b704e2106c212854911e614bc2f8830f021e121c6634017809a005c29681dd3219005e02f80190d32002c22c8055000615b4be78921277606042a886e500da02442a1804d0a6a005c35a857902322df4057406d80aa000c00c86992f9e19e449288c7009a5fac2f88723021e15d202fc0b3009b002c02a80190d3201b404393ad124a231c02683c3032e0cbca3a98b5054608649848001030219e402f97eb0be201d417b84e7131a01da03ac699275a24849dd874708b2154426087231109017e2a9809f0ac1013602a8019001601b4026805f060e0c2417f80810d32000c04393ad12521fbc492892100ea4cb446385f132520a5c16a92ff11ba36ac3aa8699012600042588097046202a40459751000a01eccc199c50fc61ff41218213063e09a41d284f88153231cc9484b11b561a643c6871d137216fc2de822308e611e42018fd1015214accbf84f881535e84a3882930b86060c98840978a2a5e841b940938be203049c68221092210042e685c10115021e3d784c481030134036800b00aa000c00c8087060a017e02f88eb0101021e2ab80470aa65e8418e856f0ac20a241694081803217c44aa80758cf2010a026c06d00aa0064026830500be24a43f783e9070a1c8c043405f8f5e1314cc9404d80aa0064005806d00ea000c34c805f0ba201340ec405fab461784023873d2f42017c1448560809b015400c800b00da01d400186990ba201ec0268091008e0604bd082730ac101ee2e883132f42017c14484e6809b01540018019001601b403a85d10d32013429597a100be0a24279404d91ba0064cc18055000617449cb89290fde248c3d9806d0e8e1d542b7932d2ab20004391804d0a1e13e4261809f0a761e141c283e907d60c2418381c702662652026c05500060064005806d00ea17442b7932d2ab20004391867911ba660c9cb89290fde08c449092ff118e22543a386992f42017c4f2807b05220a4c2da818301021ffc45f804d040a5a9c2b1853b09161e1438483850fc60c1c1f4404d803201b42e88723272e24a43f7874707d60e143c0997b0b220132040d9830ffa1f7c20e88f30bfe178a037c33f0dc20d1a026c06d0eaa001402a8003003215bc00080810d6a17443918679272e24a43f789230f661d1c34c806f009a1afcc94926f061217f4045868d07de331caef89bb05824cc41ab91191d8e044c4659737012e1304281408b85fa5e8416f406f80321ad4000874700aa000c0459531258e49ec20d847f094a3b4405481b700de0472045c6b907d20e14043c53b32f5020635a866b1c7a37dc71884ab1c36129423c82ed0d724cc46df407580061454bd0932d06e501b60058055000600643d7806d00ea02042f880872cc217ec492892112524d9497f87ef011614541b8952b2b461772045d66112521fbc49092ff12462184305860307160fa4182821b0e2e58b44f2832b0522561c40e4087801214bc024831d2f4215bc16988d10a19020634c932d01ca4eb449188c501025e841b9846f0a190206297846f0a29006e9c184e68033002c0c880190036020402a932d0082010c501800308e2157c0c68c2f0a5a15e4ca383130692315c391810f189a1a24a4693c508a60ac42d8408180aa000c00d8677265a0104040855f0085006e00c95590035006600c867719b208641e1800f053662dc00080410abe11643d1890f27da0cbc1dd81810a9e13040eb401999b20cbc02a8219001e62dc98480010a3201040c084590946053cb2788b9118e33641e19475065a19e419782a3032e5fac2f8801905ee0e4203dc6470ca20c7420583a480ab16041048849041216040ee859e80972e8c5468312808755640004037a71e011a010c00f07860cbca3a82a3038207f200dc19100361a6c196869708be035c9f28020803700dccb48191006e16241eb84a30986) (ReplayFast.packedGroup 6 0x4a4c9448aa9201a0f940fa84470dbe0b040b088b323ca3aec029910c80674c1c01d4023802e0054002817504c607141f980190066003c0114033802e00540ba8263001e005c00a80c505ad001600c80150066001201dc1c50152497a019c017041a07140f9801b033601546fa807d00b2005c6fa81c504821654996929106de0752002c04d000a071402a910d22f607247b14005a65a005c0e280190066012c026859b0076029412b8241000a05ac0aa8117002a0dbcc5c8d271c32364c6a382b5009e037c384803f00a1001600c8117038a00540a9974309ee4cb416780cd06de37646938e271b2638d406f8759000a14a201dc0150076003a026c017038a0064025819b01ea5aa4a3f859b331606ea025c52d003207140b895052f8601a201dc017007500ce00b8339025a61ba00cc017067200cc030804b0032168c046817c8033005c105805d00324b52025c0170096018401981c50672098c96a820b00ad012e00b803300c20a040e2801501ea05a46fa807c8067005c00a804d02ea005c0e2803301ea013400a804b00f9013600b8033038a0184026825704821d7c1bc84410c0a0ba44f14061802e0054014405b802e005422d404d8c1a10bc1bc4033806601340e2805780aa624a019c04d038a00cc2ca815700ab005c00d819b015100ce00b81c5009a00cc00a844b00aa06ac0d24055802e02d40d9815a8067005c00a804b082a083410581f300360d6c01980bb11e9013600b8015009a01542ca817480ab005c00a804d00d6057c0d48410809b005c026811531263d1c0e2801507ca42946c983b1081a0152026c3c522c500ee29d816c8053089416b4027b16230da00ac043002a17c4013871b00da00a401d855f0f6e4bcc48a8475018500ee00a802700da17c4007932d00821cf44968509186d00a600b801509ee009c99682250052168c104820b041a000c1e6803b009a01040728245003630c46ab8312809b00a42d18209000600540ce80268053115400b822500b5009e00b932d0062013400b8015000e00a42b485f100ae000c0b28027013a14ba02dc53d02f1009e013950e80af4cb4018822e8053005c9968031002a17c4014804d817e0952014d32d000e1cf428699812a4e028a00ac0170be2005412d824b002e4cb419c9559025a08bcc878001028a0124014804d00820e2c27f404d802e5564000932d045e643c096804900520a0c2844029800e018c013d52708dd00762af8040802b005caac8001044a0eb4131932d013a009c2f88339002a0564b82801d00ae148c276802908c2013409885950b02054c1bf837d04f202a415482f300b65df403389fc80af012433f8760809b005c0ac84ed0052166c2308131041208340da964b036622a41ac80a8803b005c0f982250af214b43a984cb278a523405086f309a9005600b9559013a089400a85790a5a1d4c00984cb278a145c106807e802b005c2299559010a100411283ad04c64cb401381f30be20f7c0308057094a12a42ca85910b02000c03281bb003a10ec166801509d25f0c2dc80a9053a0a64203838121e219540268a4714960b0c5cb4065802e5aa4188861703724eca02bc017044a0eb4131804908a655640428401000219fc99684572b3e0fec03981b704fe02b405e809500ae245c487853d112a4b6c2cd848d0ace157ca87804080c3005caac8225075a06c400b932d044a129425485910b0207bc35984d10222227202fc0c108260db202cc0a92529015618880a8806b1604018800b031e01ec9e48b6927062db2018c01b004f005c003800b04c600c427c85150a5e016402a80270086005c1c580070e6a07dcbe88923118a11bc13785130a1e309c102820325c2112497c881d00e222c449487ef12424eec4308925112a1164293964f030e0614adb805f00de0b7c2db80e70cfa556c01a40558716001c39a85130a1e000c0c780470d421364c568a1102ce248c49488c50fde01542374031802e001c00582630102002439a8373012e000c04380310ad265a41bb40318dc21bb400180072aca66fc0bb950f020a248497f83a9030200c42ab801703e6001c35085812ab200045118065281e0bac242847d00c202f47634087800e558c0c785568103001c18e80810e6a1c5c469849d07166304377845110ba21dc47f834307d211bc08380eb04ce112446c98a12f42170a040c017000e098c28697a1000602042b385690092029c9c1849b0b42127a040c017000e5e84001831d04c60e6c0c7849a80ab112402a83e880f715a49fa402fa7e63664620401d837e269c0dd4007801601ec036809f0e2e001c0488739265a0204261801b011600742998900803b005c03680870036518c000808b265a020422c800701221e44261800b00f6027c38b802f0136000c104838b0e5a07cc39c998125c217c429195df0ba6101c110829d003a0f3c15a809304720f74c784087801601ec036809f0e2e001c0488739265a0204261801b01160c743c880af0b4a253c3fd886d11fe0e2ccc087e9271617c404995a3010d01b600b812c8063063c0014007b20e001ccb48002800f005c03d84d30102006c04580070af2027c9e2838b04020972017c017063a22dc45e81a30b0a021c3f483170125009e2b6806c8017006c99680cb021a0f2409d802f001607cc39880b1004e14e449993b30796))) (q (ReplayFast.packedGroup 5 0x1040a6867f004a000c104996902820062007c01b0086001400580090e6a053499692e30cfe245448788c525b64ca4c56801d17922dacaa798c10ace194c18d800f2f8e2fba00ec0050016002439a92e3121e4b6cc56801d265a5f4401a8002803b005c0f980130575005600b82a48027005c0168013002e001c02f4013802e001c1b68017000a0004005801300120bfc99680150062096c971891b0fde007410083ec803b0014005801300124b8c48792db0b36159ca878017000a159c005801300124b8c48793ed122a23140a68089007a10d49968041016602dc00c944b0abe0e4c2be940f017201e400186e5233a4b0c1c687a9040a4d8a00cc00500164cb4020944b0155005600b800d0b45004e00b80210285001e29e8006801f001400180d50ada00e2003c0050016001c004800f2ab20004971890f25b6082c2cd85672a1e0014aac932d0002003c00580070012010400994510155003e007932d0061003e10585a2800f082c00b8142800b005c00a8005294a10340ca8663004e030400f841301920262002d32d000a0004007801d000d003e00b8001265a001409680150672003c18e80190abe19fc5468095121e00acad18635055500ae00b812d174e1cd4c604019802e4cb40f980150031003e00b932d03e60054007801980620b2a007c017000a04b40078001265a005419c855f0cfe00ac04a8735121e4b6cc5680472b46006200fc017000a04b400780150ace007c22d802f2ab2000499680310abe19fc0209701048a011a017c017002a007c22d8567025a003c0618033297600c41228017025a011ca79892108ca00ba019c017000a04b40618001265a00c42af82450055009e060802680574cb461b4027802e0054adf830a8033010438d8044800b0014001818f0031008e00b8354803f005c00f4019802e006400fc01503e60b2a00cc0050006162400d80190082005c00280030b1200c413183390106243c96d801f130e00ac5d3401f802e16241318027006d006600b801b000a000c2c480310e360054112955905ae000417f867f28b200649e6890f25e64b6c00f873531624e5401b86493381007e00b80050006162401882630092651c189801f1769006600b80050006162401882630186546448d87ef13d1001600b8023000a0ce400c816f018e0e7c13e801507e6110c00b8023000a0ce400c816f018e0e7c13e836706d600541f98429038a5aa4078920525264a248f291bf088e03bc3e3884f114212f2011c0050032071401197c30a5a00cc2bc859a8067005c00a81b3036a1042011c05b002e0054002802307e600cc00b8023002a001416b9205247e) (q (ReplayFast.packedGroup 2 0x1b40068013000e000cb8281ff045e0042001c017265a00040098031077100060028017001601b40048013001e000c291852d01560064000867f011e17c40144019800a005c005806d001e000c29680ab0a460024009846500ea19ec124808f00f217c40fa80228007010c002806d001e002c00d8077265a) (ReplayFast.packedGroup 0 0x4cb400980010062005400b8225002e4cb400580010062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36625 : (runProg 6 (evenMask 217) (s36625,get4 s36625 0) p36625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h64 h78 h86 h91 h96 h103 h104 h106 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R Z7132 u30 30),(R u1 Z4 1)⟩,⟨Z758,Z4416,(R (R Z7651 u30 30) u64 64),Z758⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨Z2675,Z6610,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z166 68),Z3625,Z7230,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),Z4644,(R (R Z7775 u31 31) u64 64),(R u68 Z1013 68)⟩,⟨Z1940,Z5699,Z1940,Z1940⟩,⟨(R u117 Z2780 117),Z6785,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7350,(R u1 Z389 1)⟩,⟨(R u32 Z1187 32),Z4946,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2210,(R Z5994 u31 31),Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z6915,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4208,(R (R Z7460 u31 31) u64 64),Z599⟩,⟨(R u91 Z1392 91),Z5232,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u103 Z2436 103) 112),Z6302,(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3100,(R (R Z7033 u64 64) u110 110),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7158 u104 104),(R u65 Z22 65)⟩,⟨Z864,Z4496,(R (R Z7677 u64 64) u104 104),Z864⟩,⟨(R Z1790 u39 39),Z5531,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2703,(R (R Z6670 u64 64) u104 104),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z212 65),Z3696,(R Z7249 u30 30),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),Z4686,(R (R Z7807 u64 64) u104 104),(R u117 Z1064 117)⟩,⟨(R u103 Z2021 103),Z5804,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),(R Z6825 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,Z3882,(R Z7392 u110 110),Z436⟩,⟨(R u57 Z1245 57),Z4994,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨(R u121 Z2974 121),Z6938,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z637,Z4258,Z7486,Z637⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨(R u112 (R Z2505 u104 104) 112),(R Z6378 u104 104),(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7053,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,Z7181,(R u4 (R u1 Z38 1) 4)⟩,⟨Z918,Z4589,(R (R Z7704 u31 31) u64 64),Z918⟩,⟨(R u4 Z1833 4),Z5574,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z6710 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3743,(R Z7281 u104 104),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1119 86),Z4712,(R Z7843 u110 110),(R u86 Z1119 86)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R Z2884 u64 64),Z6861,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z506,Z4058,(R Z7419 u110 110),Z506⟩,⟨(R Z1310 u30 30),Z5033,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2285 112),Z6142,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3026 121),Z6971,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4300,(R Z7537 u31 31),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1532 78),Z5311,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2583,Z6466,Z2583,Z2583⟩,⟨Z3247,Z7083,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3566,Z7199,(R u4 Z146 4)⟩,⟨(R u4 Z976 4),Z4618,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5676,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6746,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3799,Z7304,(R u4 Z340 4)⟩,⟨Z1156,Z4732,Z1156,Z1156⟩,⟨(R u106 Z2171 106),Z5861,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2918 57),Z6893,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4104,Z7439,(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),Z5055,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6220 u110 110),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3078 u64 64),(R (R Z7000 u30 30) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z736,Z4388,(R (R Z7593 u30 30) u110 110),Z736⟩,⟨(R u91 Z1598 91),Z5362,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2635,(R Z6538 u30 30),Z2635,Z2635⟩,⟨Z3321,Z7110,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R Z7137 u31 31),(R u1 Z8 1)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4477,(R (R Z7659 u31 31) u64 64),(R u112 (R u78 Z788 78) 112)⟩,⟨(R Z1736 u42 42),Z5413,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,(R Z6626 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z170 68),Z3642,(R Z7234 u110 110),(R u68 Z170 68)⟩,⟨Z1023,Z4648,(R (R (R Z7783 u31 31) u104 104) u110 110),Z1023⟩,⟨Z1947,Z5703,Z1947,Z1947⟩,⟨(R u117 Z2784 117),Z6791,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3864,(R (R Z7364 u31 31) u104 104),(R u1 Z398 1)⟩,⟨(R u32 Z1202 32),Z4950,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,Z6010,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z6919,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,Z4230,Z7466,Z615⟩,⟨(R u32 Z1406 32),Z5250,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u103 Z2442 103),Z6318,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3104,Z7038,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3427,(R (R Z7162 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4501,(R (R Z7684 u64 64) u110 110),(R Z887 u22 22)⟩,⟨Z1799,Z5555,Z1799,Z1799⟩,⟨Z2707,Z6682,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z219 65),Z3726,(R Z7255 u30 30),(R u65 Z219 65)⟩,⟨(R u86 Z1103 86),Z4693,(R Z7820 u104 104),(R u86 Z1103 86)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5809,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u117 Z2836 117),(R Z6829 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3886,(R Z7397 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),Z4999,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u48 48),Z6094,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6943,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4268,(R Z7506 u104 104),(R u78 Z680 78)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5290,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3206,Z7065,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3498,(R Z7187 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z942 u27 27),Z4598,Z7710,(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),Z5578,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u39 39),Z3753,(R Z7288 u110 110),(R Z303 u39 39)⟩,⟨(R u86 Z1123 86),Z4716,(R (R Z7850 u64 64) u110 110),(R u86 Z1123 86)⟩,⟨(R u57 Z2102 57),Z5833,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2898,(R Z6872 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z525 91),Z4073,(R Z7425 u31 31),(R u91 Z525 91)⟩,⟨Z1316,Z5043,Z1316,Z1316⟩,⟨Z2316,Z6162,Z2316,Z2316⟩,⟨(R u121 Z3036 121),Z6979,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z707,Z4305,(R (R Z7553 u104 104) u110 110),Z707⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5332,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2599,Z6486,Z2599,Z2599⟩,⟨Z3261,(R Z7089 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,Z7204,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),Z4629,(R Z7752 u30 30),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5681,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z7318,(R u4 Z347 4)⟩,⟨Z1161,Z4928,Z1161,Z1161⟩,⟨(R u106 Z2182 106),Z5865,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),(R Z6900 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4113,(R Z7445 u30 30),(R u4 Z566 4)⟩,⟨(R u91 Z1374 91),Z5199,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2413,Z6238,Z2413,Z2413⟩,⟨Z3087,(R Z7010 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z743,Z4404,(R Z7606 u104 104),Z743⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5388,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2660,(R (R Z6556 u30 30) u110 110),Z2660,Z2660⟩,⟨Z3333,(R Z7114 u110 110),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,(R Z7143 u31 31),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4481,Z7665,(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),Z5417,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2694,(R Z6650 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z174 68),Z3671,(R Z7238 u30 30),(R u68 Z174 68)⟩,⟨(R u53 Z1041 53),Z4677,(R (R Z7791 u31 31) u110 110),(R u53 Z1041 53)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5707,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6805 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3874,(R (R Z7369 u31 31) u64 64),(R u65 Z418 65)⟩,⟨(R u86 Z1212 86),Z4971,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2228,(R Z6026 u64 64),Z2228,Z2228⟩,⟨Z2946,Z6925,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z627 78),Z4238,(R (R Z7475 u104 104) u110 110),(R u78 Z627 78)⟩,⟨(R Z1418 u27 27),Z5256,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2486 112),(R Z6334 u110 110),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,Z7170,(R u65 Z30 65)⟩,⟨(R u86 Z891 86),Z4505,(R (R Z7688 u30 30) u31 31),(R u86 Z891 86)⟩,⟨(R u103 Z1808 103),Z5560,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2714,(R Z6692 u110 110),Z2714,Z2714⟩⟩,⟨⟨(R Z250 u14 14),Z3732,(R (R Z7261 u31 31) u110 110),(R Z250 u14 14)⟩,⟨(R u86 Z1108 86),Z4700,Z7830,(R u86 Z1108 86)⟩,⟨Z2042,Z5814,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6836,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3942,Z7404,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5024,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2272 106),Z6110,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6948,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4282,(R Z7518 u110 110),(R u78 Z686 78)⟩,⟨Z1476,Z5302,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3232 u64 64),Z7071,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3524,Z7191,(R u4 (R u1 Z90 1) 4)⟩,⟨Z950,Z4604,(R Z7721 u104 104),Z950⟩,⟨(R u68 Z1859 68),Z5582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6729,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3776,(R Z7292 u64 64),(R u103 Z317 103)⟩,⟨(R u86 Z1127 86),Z4720,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5837,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2907,Z6881,Z2907,Z2907⟩⟩,⟨⟨(R u91 Z538 91),Z4087,(R Z7430 u110 110),(R u91 Z538 91)⟩,⟨Z1329,Z5047,Z1329,Z1329⟩,⟨Z2321,Z6174,Z2321,Z2321⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6986 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z714,Z4310,(R Z7562 u110 110),Z714⟩,⟨(R u91 Z1590 91),Z5338,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2607,Z6506,Z2607,Z2607⟩,⟨(R u112 Z3296 112),(R Z7094 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3595,Z7213,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),Z4634,(R (R Z7757 u30 30) u104 104),(R u4 Z990 4)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6762,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3829,(R Z7334 u31 31),(R u68 Z361 68)⟩,⟨Z1165,Z4933,Z1165,Z1165⟩,⟨(R u106 Z2186 106),Z5869,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),Z6905,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4117,(R Z7451 u30 30),(R u68 Z581 68)⟩,⟨(R u91 Z1379 91),Z5205,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2425 u39 39) u48 48),Z6262,(R (R Z2425 u39 39) u48 48),(R (R Z2425 u39 39) u48 48)⟩,⟨Z3092,(R Z7021 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z748,Z4408,(R Z7633 u30 30),Z748⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5393,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z6578 u31 31) u104 104),Z2666,Z2666⟩,⟨Z3341,(R Z7119 u31 31),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R Z7151 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4490,(R Z7672 u64 64),(R u65 Z845 65)⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨Z2698,(R (R Z6660 u104 104) u110 110),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3690,Z7243,(R u1 Z186 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4681,(R (R Z7795 u31 31) u64 64),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5793,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2808 53),Z6821,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3878,(R Z7385 u104 104),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),Z4976,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u57 Z2951 57),Z6933,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4246,Z7481,(R u78 Z632 78)⟩,⟨(R u91 Z1429 91),Z5280,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),(R Z6348 u64 64),(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7048,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,Z7174,(R u65 Z34 65)⟩,⟨(R u86 Z903 86),Z4509,(R Z7695 u30 30),(R u86 Z903 86)⟩,⟨(R u4 Z1825 4),Z5564,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,(R (R Z6698 u64 64) u110 110),Z2718,Z2718⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3738,(R Z7272 u104 104),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1115 86),Z4705,(R (R (R Z7839 u64 64) u104 104) u110 110),(R u86 Z1115 86)⟩,⟨(R Z2053 u39 39),Z5824,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2878,(R (R Z6847 u30 30) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z482 106),Z4054,Z7411,(R u106 Z482 106)⟩,⟨Z1288,Z5028,Z1288,Z1288⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6126,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3002 57),(R Z6958 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4293,(R (R Z7527 u30 30) u110 110),(R u78 Z695 78)⟩,⟨Z1497,Z5307,Z1497,Z1497⟩,⟨Z2579,(R Z6446 u64 64),Z2579,Z2579⟩,⟨(R Z3237 u31 31),(R Z7076 u104 104),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z7195,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z961 91),Z4612,Z7730,(R u91 Z961 91)⟩,⟨(R u53 Z1879 53),Z5586,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z6734,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z328,Z3786,Z7299,Z328⟩,⟨Z1136,Z4726,Z1136,Z1136⟩,⟨(R u121 Z2126 121),Z5857,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2911 u104 104),Z6886,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z551 4),Z4098,(R Z7434 u30 30),(R u4 Z551 4)⟩,⟨Z1337,Z5051,Z1337,Z1337⟩,⟨(R Z2345 u110 110),Z6206,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3072,(R Z6991 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z723,Z4374,(R Z7577 u64 64),Z723⟩,⟨Z1594,Z5357,Z1594,Z1594⟩,⟨Z2611,(R Z6520 u110 110),Z2611,Z2611⟩,⟨(R u112 Z3304 112),Z7105,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R Z7223 u110 110),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),Z4640,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u68 Z1006 68)⟩,⟨Z1935,Z5695,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6780,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R Z7342 u64 64),(R u68 Z372 68)⟩,⟨Z1178,Z4938,Z1178,Z1178⟩,⟨Z2194,Z5970,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4198,(R Z7456 u31 31),(R u68 Z589 68)⟩,⟨(R u91 Z1388 91),Z5227,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6284,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3096,Z7029,Z3096,Z3096⟩⟩,⟨⟨Z754,Z4412,Z7641,Z754⟩,⟨(R u65 Z1689 65),Z5404,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R (R Z6598 u31 31) u64 64),Z2670,Z2670⟩,⟨Z3355,Z7125,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R (R Z7133 u30 30) u110 110),(R u1 Z5 1)⟩,⟨(R u32 Z764 32),Z4417,(R (R Z7654 u31 31) u104 104),(R u32 Z764 32)⟩,⟨Z1718,Z5410,Z1718,Z1718⟩,⟨Z2677,(R Z6614 u110 110),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z167 68),Z3633,Z7231,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),Z4645,(R Z7779 u31 31),(R u68 Z1015 68)⟩,⟨Z1942,Z5700,Z1942,Z1942⟩,⟨(R u117 Z2781 117),Z6786,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7351,(R u1 Z392 1)⟩,⟨(R u32 Z1190 32),Z4947,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨(R u121 Z2939 121),(R Z6916 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z611,Z4218,(R Z7462 u104 104),Z611⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2437 112),Z6306,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3101,Z7034,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3422,(R (R Z7159 u104 104) u110 110),(R u65 Z23 65)⟩,⟨Z873,Z4497,(R Z7681 u64 64),Z873⟩,⟨(R u103 Z1792 103),Z5551,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2704,(R (R Z6672 u64 64) u104 104),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z213 65),Z3718,(R (R Z7251 u30 30) u104 104),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),Z4688,(R (R Z7814 u64 64) u110 110),(R u117 Z1065 117)⟩,⟨(R u103 Z2022 103),Z5805,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2833 117),Z6826,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z3883,(R (R Z7394 u64 64) u110 110),Z440⟩,⟨(R u57 Z1253 57),Z4996,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R Z6078 u104 104),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6939,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z639,Z4265,(R Z7487 u64 64),Z639⟩,⟨Z1464,Z5287,Z1464,Z1464⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6382,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7056,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3491,(R Z7182 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u27 27),Z4590,(R Z7706 u104 104),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),Z5575,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6712 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3745,(R (R Z7282 u64 64) u104 104),Z281⟩,⟨(R u86 Z1120 86),Z4713,(R Z7844 u110 110),(R u86 Z1120 86)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2885 u64 64),(R Z6862 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4059,Z7421,(R Z514 u27 27)⟩,⟨(R Z1311 u30 30),Z5034,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2295,(R Z6146 u104 104),Z2295,Z2295⟩,⟨(R u121 Z3027 121),Z6974,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4301,(R Z7540 u104 104),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5312,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2584,(R Z6470 u104 104),Z2584,Z2584⟩,⟨Z3258,Z7084,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3568,Z7200,(R u4 Z150 4)⟩,⟨(R u4 Z978 4),Z4620,(R (R Z7742 u30 30) u104 104),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5677,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6749,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7305,(R u4 Z341 4)⟩,⟨Z1157,Z4921,Z1157,Z1157⟩,⟨(R u106 Z2176 106),Z5862,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),(R Z6895 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4108,(R Z7440 u110 110),(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),Z5056,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6226,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3083,(R (R Z7005 u31 31) u110 110),Z3083,Z3083⟩⟩,⟨⟨Z737,Z4392,(R (R Z7596 u30 30) u64 64),Z737⟩,⟨(R Z1603 u96 96),Z5382,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2639,(R (R Z6546 u30 30) u104 104),Z2639,Z2639⟩,⟨Z3323,Z7111,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R (R Z7139 u31 31) u104 104),(R u1 Z9 1)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4478,(R Z7661 u104 104),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1738 u42 42),Z5414,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,(R Z6630 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3644,Z7235,(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),Z4673,(R (R Z7784 u31 31) u104 104),(R u53 Z1036 53)⟩,⟨Z1948,Z5704,Z1948,Z1948⟩,⟨(R u117 Z2785 117),Z6798,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3866,(R Z7365 u31 31),(R u1 Z404 1)⟩,⟨(R Z1205 u22 22),Z4951,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2220,(R Z6014 u110 110),Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z6920,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4233,(R Z7468 u104 104),(R Z620 u14 14)⟩,⟨(R u32 Z1407 32),Z5252,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u103 Z2444 103),Z6322,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7039,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,Z7165,(R u65 Z27 65)⟩,⟨Z888,Z4502,Z7685,Z888⟩,⟨(R u103 Z1802 103),Z5556,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2709,(R Z6686 u64 64),Z2709,Z2709⟩⟩,⟨⟨Z225,Z3727,(R (R Z7256 u30 30) u64 64),Z225⟩,⟨(R u86 Z1104 86),Z4694,(R Z7821 u104 104),(R u86 Z1104 86)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5811,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u117 Z2843 117),Z6831,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3910,Z7399,(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z5000,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6098 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2979 121),Z6944,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4278,Z7510,(R u78 Z681 78)⟩,⟨(R Z1472 u30 30),Z5291,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6400 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3208 u110 110),Z7066,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z7188,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z943 u27 27),Z4599,(R Z7711 u64 64),(R Z943 u27 27)⟩,⟨(R u68 Z1848 68),Z5579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3754,(R (R Z7289 u64 64) u110 110),(R Z304 u39 39)⟩,⟨(R u86 Z1124 86),Z4717,(R (R Z7851 u64 64) u110 110),(R u86 Z1124 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5834,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2900,(R (R Z6873 u64 64) u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z529 91),Z4076,Z7426,(R u91 Z529 91)⟩,⟨Z1325,Z5044,Z1325,Z1325⟩,⟨Z2318,(R Z6166 u64 64),Z2318,Z2318⟩,⟨(R u121 Z3037 121),Z6980,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z709,Z4306,(R Z7554 u104 104),Z709⟩,⟨(R u86 Z1544 86),Z5335,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2601,(R Z6490 u64 64),Z2601,Z2601⟩,⟨Z3263,Z7090,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,(R Z7205 u30 30),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z4630,(R (R Z7753 u30 30) u64 64),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5682,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),Z6753,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3826,(R Z7326 u104 104),(R u4 Z351 4)⟩,⟨Z1162,Z4929,Z1162,Z1162⟩,⟨(R (R u106 Z2183 106) u110 110),Z5866,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4114,(R (R Z7447 u30 30) u104 104),(R u68 Z574 68)⟩,⟨(R u91 Z1375 91),Z5200,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2414,Z6244,Z2414,Z2414⟩,⟨Z3089,Z7014,Z3089,Z3089⟩⟩,⟨⟨Z744,Z4405,(R Z7621 u104 104),Z744⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5389,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,(R Z6562 u30 30),Z2661,Z2661⟩,⟨Z3335,Z7115,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,(R (R Z7144 u31 31) u64 64),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4482,(R Z7666 u64 64),(R u1 Z823 1)⟩,⟨(R u106 Z1749 106),Z5523,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2695,(R Z6652 u64 64),Z2695,Z2695⟩⟩,⟨⟨Z175,Z3674,Z7240,Z175⟩,⟨(R u53 Z1043 53),Z4678,(R (R Z7792 u31 31) u110 110),(R u53 Z1043 53)⟩,⟨(R Z1973 u104 104),Z5790,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6812 u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R Z7371 u104 104),(R u65 Z421 65)⟩,⟨Z1215,Z4973,Z1215,Z1215⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨(R u57 Z2947 57),(R Z6926 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4239,(R Z7476 u104 104),(R u78 Z628 78)⟩,⟨(R u91 Z1422 91),Z5257,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2487 112),(R Z6336 u110 110),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7043 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7171 u64 64),(R u65 Z31 65)⟩,⟨(R u86 Z895 86),Z4506,(R (R Z7691 u30 30) u104 104),(R u86 Z895 86)⟩,⟨Z1815,Z5561,Z1815,Z1815⟩,⟨Z2715,(R Z6694 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3733,(R Z7263 u31 31),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1110 86),Z4701,(R Z7832 u64 64),(R u86 Z1110 86)⟩,⟨Z2046,Z5815,Z2046,Z2046⟩,⟨(R u117 Z2847 117),Z6837,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3958,(R Z7405 u104 104),(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5025,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2273 112),Z6114,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z2999,(R Z6953 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z689 78),Z4284,Z7520,(R u78 Z689 78)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨Z2560,(R Z6426 u104 104),Z2560,Z2560⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7072 u30 30),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3536,(R Z7192 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z952 91),Z4606,(R Z7727 u110 110),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R Z6730 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z321,Z3778,Z7295,Z321⟩,⟨(R u86 Z1128 86),Z4721,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2121 121),Z5854,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2908 u104 104),(R Z6882 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z541,Z4088,Z7431,Z541⟩,⟨Z1331,Z5048,Z1331,Z1331⟩,⟨Z2334,Z6186,Z2334,Z2334⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6988 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z716,Z4311,(R Z7566 u64 64),Z716⟩,⟨(R u91 Z1591 91),Z5339,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2608,(R Z6510 u104 104),Z2608,Z2608⟩,⟨(R u112 Z3298 112),Z7095,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3596,Z7215,(R u68 Z159 68)⟩,⟨(R u68 Z999 68),Z4636,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u68 Z999 68)⟩,⟨Z1925,Z5686,Z1925,Z1925⟩,⟨Z2753,Z6767,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z3830,Z7335,(R u68 Z365 68)⟩,⟨Z1172,Z4934,Z1172,Z1172⟩,⟨(R (R u106 Z2187 106) u110 110),Z5870,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2931 121),Z6906,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4118,(R (R Z7452 u30 30) u64 64),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),Z5206,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2428 112),(R Z6270 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3093,(R Z7024 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z749,Z4409,Z7635,Z749⟩,⟨Z1659,Z5394,Z1659,Z1659⟩,⟨Z2667,(R (R Z6586 u31 31) u110 110),Z2667,Z2667⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R Z7152 u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4491,(R (R Z7674 u104 104) u110 110),(R u65 Z851 65)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨Z2699,(R Z6664 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z192 1),Z3691,(R Z7244 u110 110),(R u1 Z192 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4682,(R (R Z7796 u31 31) u64 64),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2014 103),Z5794,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2810 53),Z6822,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R Z7386 u104 104),(R u65 Z428 65)⟩,⟨Z1235,Z4977,Z1235,Z1235⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨(R u57 Z2953 57),Z6934,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4248,(R Z7483 u110 110),(R u78 Z633 78)⟩,⟨(R u91 Z1430 91),Z5281,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6350,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3158,(R Z7049 u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3472,Z7176,Z35⟩,⟨(R u86 Z908 86),Z4510,(R (R Z7696 u30 30) u64 64),(R u86 Z908 86)⟩,⟨(R u4 Z1827 4),Z5565,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6702,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3739,Z7276,(R u78 Z263 78)⟩,⟨(R u86 Z1116 86),Z4706,(R Z7840 u104 104),(R u86 Z1116 86)⟩,⟨(R (R Z2054 u39 39) u48 48),Z5826,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R Z2880 u64 64),(R (R Z6852 u31 31) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4055,Z7412,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1290,Z5030,Z1290,Z1290⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6130 u30 30),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 Z3010 57),(R Z6965 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4294,(R (R Z7530 u30 30) u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,Z5308,Z1498,Z1498⟩,⟨Z2580,Z6450,Z2580,Z2580⟩,⟨Z3243,(R Z7078 u110 110),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,(R Z7196 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,Z4613,(R Z7732 u64 64),Z966⟩,⟨(R u53 Z1888 53),Z5672,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),Z6736,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3787,Z7300,Z334⟩,⟨(R Z1151 u31 31),Z4728,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2128 121),Z5858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z6889,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4101,Z7436,(R u4 Z554 4)⟩,⟨Z1338,Z5052,Z1338,Z1338⟩,⟨(R Z2346 u110 110),(R Z6210 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3073 u64 64),(R (R Z6995 u30 30) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z729 u31 31),Z4375,(R Z7578 u30 30),(R Z729 u31 31)⟩,⟨Z1595,Z5359,Z1595,Z1595⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,⟨(R u112 Z3307 112),Z7107,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3617,Z7227,(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),Z4641,(R Z7766 u30 30),(R u68 Z1008 68)⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6781,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3841,(R Z7343 u30 30),(R u68 Z377 68)⟩,⟨Z1179,Z4940,Z1179,Z1179⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨(R u121 Z2935 121),(R Z6911 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4199,(R (R Z7457 u31 31) u110 110),(R u68 Z590 68)⟩,⟨(R u91 Z1389 91),Z5229,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2433 112),Z6286,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3097,(R Z7030 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z755,Z4413,(R Z7642 u64 64),Z755⟩,⟨(R u65 Z1692 65),Z5405,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R (R Z6600 u31 31) u64 64),Z2671,Z2671⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R Z7135 u30 30),(R u1 Z6 1)⟩,⟨(R u32 Z766 32),Z4418,(R (R Z7656 u31 31) u110 110),(R u32 Z766 32)⟩,⟨(R Z1734 u42 42),Z5411,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6618,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z168 68),Z3635,(R Z7232 u104 104),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),Z4646,(R (R Z7781 u31 31) u64 64),(R u68 Z1016 68)⟩,⟨Z1944,Z5701,Z1944,Z1944⟩,⟨(R u117 Z2782 117),(R Z6787 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3861,(R Z7354 u30 30),(R u1 Z395 1)⟩,⟨(R u32 Z1191 32),Z4948,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2213,Z6002,Z2213,Z2213⟩,⟨(R u121 Z2940 121),Z6917,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z612,Z4220,(R Z7464 u110 110),Z612⟩,⟨Z1394,Z5234,Z1394,Z1394⟩,⟨(R u103 Z2438 103),(R Z6310 u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3102,(R Z7035 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3424,(R Z7160 u104 104),(R u65 Z24 65)⟩,⟨Z879,Z4498,(R Z7682 u110 110),Z879⟩,⟨(R u103 Z1796 103),Z5553,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2705,(R Z6674 u110 110),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z214 65),Z3719,(R (R Z7253 u30 30) u110 110),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z4690,(R Z7817 u64 64),(R u117 Z1067 117)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5807,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u117 Z2834 117),Z6827,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3884,Z7395,(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1254 57),Z4997,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨(R u121 Z2976 121),(R Z6940 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z651,Z4266,(R Z7488 u64 64),Z651⟩,⟨(R (R Z1469 u30 30) u31 31),Z5288,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6386 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3183 u30 30),Z7057,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,(R Z7184 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,Z4592,(R Z7708 u110 110),Z940⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6713,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z295,Z3749,Z7285,Z295⟩,⟨(R u86 Z1121 86),Z4714,(R (R Z7845 u64 64) u110 110),(R u86 Z1121 86)⟩,⟨(R u57 Z2097 57),Z5831,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2892,(R Z6869 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z515,Z4060,Z7423,Z515⟩,⟨(R Z1313 u30 30),Z5035,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2299,(R Z6154 u110 110),Z2299,Z2299⟩,⟨(R u121 Z3028 121),(R Z6976 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z705,Z4302,(R Z7545 u64 64),Z705⟩,⟨(R u86 Z1535 86),Z5328,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3259,Z7087,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3585,(R Z7201 u64 64),(R u4 Z151 4)⟩,⟨(R u4 Z980 4),Z4625,(R Z7745 u30 30),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5678,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6750,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3803,(R Z7306 u64 64),(R u4 Z345 4)⟩,⟨Z1158,Z4923,Z1158,Z1158⟩,⟨(R u106 Z2177 106),Z5863,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2921 57),Z6898,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4109,Z7441,(R u4 Z563 4)⟩,⟨(R u91 Z1372 91),Z5194,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6232 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3084,(R Z7006 u31 31),Z3084,Z3084⟩⟩,⟨⟨Z738,Z4398,(R (R Z7601 u31 31) u110 110),Z738⟩,⟨(R u32 Z1623 32),Z5386,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,(R Z6550 u30 30),Z2646,Z2646⟩,⟨Z3325,(R Z7112 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R (R Z7141 u31 31) u110 110),(R u1 Z10 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4479,(R Z7663 u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u106 Z1740 106),Z5415,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2691,Z6634,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z172 68),Z3645,Z7236,(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),Z4674,(R (R (R Z7786 u31 31) u64 64) u104 104),(R u53 Z1038 53)⟩,⟨Z1949,Z5705,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6800 u104 104),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3868,(R (R Z7366 u31 31) u110 110),(R u1 Z405 1)⟩,⟨(R u86 Z1209 86),Z4967,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2222,(R Z6016 u110 110),Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6921,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4234,Z7472,(R Z621 u14 14)⟩,⟨(R u32 Z1412 32),Z5254,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u103 Z2445 103),(R Z6326 u104 104),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7040,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R Z7168 u110 110),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),Z4503,(R Z7686 u64 64),(R Z889 u22 22)⟩,⟨(R u103 Z1803 103),Z5557,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2710,(R Z6688 u64 64),Z2710,Z2710⟩⟩,⟨⟨Z228,Z3729,(R (R Z7259 u31 31) u104 104),Z228⟩,⟨(R u86 Z1105 86),Z4695,(R (R Z7822 u64 64) u104 104),(R u86 Z1105 86)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5812,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6833 u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3911,Z7400,(R u106 Z470 106)⟩,⟨(R u121 Z1271 121),Z5001,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6100 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6945 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4280,(R Z7511 u64 64),(R u78 Z683 78)⟩,⟨(R Z1473 u31 31),Z5299,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3209 u110 110),Z7068,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7189,Z88⟩,⟨(R u91 Z945 91),Z4600,(R (R Z7719 u104 104) u110 110),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),Z5580,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z6725 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3756,Z7290,Z310⟩,⟨(R u86 Z1125 86),Z4718,(R Z7852 u64 64),(R u86 Z1125 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5835,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2903,Z6876,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z531 91),Z4085,Z7427,(R u91 Z531 91)⟩,⟨Z1326,Z5045,Z1326,Z1326⟩,⟨Z2319,(R Z6168 u64 64),Z2319,Z2319⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6981 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z710,Z4308,(R Z7555 u104 104),Z710⟩,⟨(R u78 Z1545 78),Z5336,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2602,(R Z6492 u64 64),Z2602,Z2602⟩,⟨(R u112 Z3293 112),Z7092,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3593,(R Z7209 u104 104),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z4632,(R (R Z7754 u30 30) u104 104),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5683,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z6758 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,Z7332,(R u4 Z352 4)⟩,⟨Z1163,Z4931,Z1163,Z1163⟩,⟨(R (R u106 Z2184 106) u110 110),Z5867,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2928 57),Z6903,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4115,(R (R Z7449 u30 30) u110 110),(R u68 Z577 68)⟩,⟨(R u91 Z1377 91),Z5203,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2417,Z6246,Z2417,Z2417⟩,⟨Z3090,(R Z7015 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z745,Z4406,Z7625,Z745⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5391,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2663,(R (R Z6566 u30 30) u64 64),Z2663,Z2663⟩,⟨Z3337,Z7116,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,Z7145,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4484,(R Z7667 u104 104),(R u1 Z825 1)⟩,⟨(R u106 Z1752 106),Z5524,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2696,(R Z6654 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z176 1),Z3675,Z7241,(R u1 Z176 1)⟩,⟨(R Z1044 u22 22),Z4679,(R (R (R Z7793 u31 31) u64 64) u110 110),(R Z1044 u22 22)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5791,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2806,Z6818,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),Z3876,Z7374,(R u65 Z422 65)⟩,⟨(R u86 Z1221 86),Z4974,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨(R u57 Z2948 57),(R Z6928 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4242,(R Z7477 u104 104),(R u78 Z629 78)⟩,⟨(R u91 Z1423 91),Z5277,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2490 112),Z6342,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7046,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R Z7172 u64 64),(R u65 Z32 65)⟩,⟨(R u86 Z897 86),Z4507,(R (R Z7693 u30 30) u110 110),(R u86 Z897 86)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨Z2716,(R Z6696 u110 110),Z2716,Z2716⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3735,(R (R Z7264 u31 31) u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1113 86),Z4702,(R Z7835 u104 104),(R u86 Z1113 86)⟩,⟨(R (R Z2051 u39 39) u48 48),Z5816,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6838 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3962,Z7409,(R u78 Z478 78)⟩,⟨(R u121 Z1279 121),Z5026,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2274 112),Z6118,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3000 57),Z6956,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4289,(R Z7521 u64 64),(R u78 Z690 78)⟩,⟨Z1495,Z5304,Z1495,Z1495⟩,⟨Z2575,Z6430,Z2575,Z2575⟩,⟨(R (R Z3234 u31 31) u64 64),Z7074,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3538,(R Z7193 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),Z4608,(R Z7728 u110 110),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z5584,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6731,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3780,Z7296,(R u103 Z323 103)⟩,⟨Z1129,Z4722,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u104 104),(R Z6883 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z546,Z4090,Z7432,Z546⟩,⟨Z1335,Z5049,Z1335,Z1335⟩,⟨(R Z2342 u110 110),Z6190,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3052,Z6989,Z3052,Z3052⟩⟩,⟨⟨Z718,Z4312,Z7567,Z718⟩,⟨(R u91 Z1592 91),Z5354,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2609,Z6514,Z2609,Z2609⟩,⟨Z3301,(R Z7101 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7217 u30 30),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),Z4637,(R (R Z7762 u30 30) u64 64),(R u68 Z1002 68)⟩,⟨Z1929,Z5693,Z1929,Z1929⟩,⟨(R u53 Z2754 53),Z6768,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R Z7337 u104 104),(R u68 Z366 68)⟩,⟨Z1175,Z4935,Z1175,Z1175⟩,⟨(R (R u106 Z2188 106) u110 110),Z5871,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2932 121),(R Z6907 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4120,(R Z7453 u31 31),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),Z5223,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6274,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3094,(R Z7025 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z750,Z4410,(R Z7637 u104 104),Z750⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R (R Z6588 u31 31) u110 110),Z2668,Z2668⟩,⟨Z3352,Z7121,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7153,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4492,(R Z7675 u104 104),(R u65 Z854 65)⟩,⟨Z1779,Z5529,Z1779,Z1779⟩,⟨Z2700,(R Z6666 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),Z3692,Z7245,(R u65 Z202 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4684,Z7801,(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2016 103),Z5795,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2817 53),(R Z6823 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,(R (R Z7387 u64 64) u104 104),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z4978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6935,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4250,(R Z7484 u110 110),(R u78 Z634 78)⟩,⟨Z1436,Z5282,Z1436,Z1436⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6358,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨(R Z3179 u64 64),Z7050,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3475,Z7177,(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,Z4511,(R Z7697 u31 31),Z914⟩,⟨(R u4 Z1828 4),Z5572,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6704,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3741,(R Z7278 u104 104),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1117 86),Z4708,(R (R Z7841 u64 64) u104 104),(R u86 Z1117 86)⟩,⟨(R (R Z2055 u39 39) u48 48),Z5827,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R Z2881 u64 64),(R (R Z6855 u31 31) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4056,Z7416,Z493⟩,⟨Z1302,Z5031,Z1302,Z1302⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6134 u31 31),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 Z3011 57),Z6968,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4296,(R (R Z7533 u31 31) u104 104),(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,Z5309,Z1499,Z1499⟩,⟨Z2581,(R Z6454 u30 30),Z2581,Z2581⟩,⟨Z3244,Z7079,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,Z7197,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,Z4614,(R (R Z7733 u30 30) u31 31),Z970⟩,⟨(R u53 Z1891 53),Z5674,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),(R Z6738 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3789,(R Z7301 u104 104),(R u4 Z335 4)⟩,⟨(R Z1153 u31 31),Z4729,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2164 106),Z5859,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2916 57),Z6890,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4102,Z7437,(R u4 Z555 4)⟩,⟨Z1339,Z5053,Z1339,Z1339⟩,⟨Z2347,Z6214,Z2347,Z2347⟩,⟨(R Z3074 u64 64),(R (R Z6997 u30 30) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z732,Z4376,Z7586,Z732⟩,⟨(R u91 Z1596 91),Z5360,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R Z6530 u64 64),Z2623,Z2623⟩,⟨(R Z3312 u96 96),(R Z7108 u30 30),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,(R Z7228 u30 30),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),Z4642,(R (R Z7767 u30 30) u64 64),(R u68 Z1010 68)⟩,⟨Z1938,Z5697,Z1938,Z1938⟩,⟨(R u53 Z2759 53),Z6782,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3854,Z7345,(R Z384 u104 104)⟩,⟨Z1181,Z4943,Z1181,Z1181⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6913 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4206,(R Z7458 u31 31),(R u68 Z592 68)⟩,⟨(R u91 Z1390 91),Z5230,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2434 112),Z6294,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3098,(R Z7031 u110 110),Z3098,Z3098⟩⟩,⟨⟨Z756,Z4414,(R (R Z7646 u30 30) u104 104),Z756⟩,⟨(R u65 Z1698 65),Z5406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6602,Z2672,Z2672⟩,⟨Z3359,(R Z7129 u30 30),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R (R Z7136 u30 30) u64 64),(R u1 Z7 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z4420,(R Z7657 u31 31),(R (R Z780 u14 14) u48 48)⟩,⟨Z1735,Z5412,Z1735,Z1735⟩,⟨Z2679,Z6622,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z169 68),Z3641,Z7233,(R u68 Z169 68)⟩,⟨Z1018,Z4647,(R (R Z7782 u31 31) u104 104),Z1018⟩,⟨Z1945,Z5702,Z1945,Z1945⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6789 u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3862,(R (R Z7361 u30 30) u64 64),(R u1 Z396 1)⟩,⟨(R u32 Z1200 32),Z4949,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2215,(R Z6006 u104 104),Z2215,Z2215⟩,⟨(R u121 Z2941 121),Z6918,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z614,Z4222,Z7465,Z614⟩,⟨(R u32 Z1405 32),Z5249,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u103 Z2441 103),(R Z6314 u31 31),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3103,(R Z7036 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3425,(R Z7161 u104 104),(R u65 Z25 65)⟩,⟨(R Z885 u22 22),Z4500,(R Z7683 u110 110),(R Z885 u22 22)⟩,⟨(R u103 Z1797 103),Z5554,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2706,(R Z6676 u110 110),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z218 65),Z3725,(R Z7254 u30 30),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z4692,(R Z7818 u104 104),(R u117 Z1069 117)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5808,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6828 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3885,(R Z7396 u64 64),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4998,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6088 u110 110),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),(R Z6942 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4267,Z7501,(R u78 Z679 78)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5289,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6394,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3205 u110 110),(R Z7062 u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,Z7186,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z941 u27 27),Z4597,Z7709,(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),Z5577,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6714,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,Z3750,(R Z7287 u110 110),Z302⟩,⟨(R u86 Z1122 86),Z4715,(R Z7849 u110 110),(R u86 Z1122 86)⟩,⟨(R u57 Z2100 57),Z5832,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2894,(R Z6871 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z517 u27 27),Z4068,(R Z7424 u30 30),(R Z517 u27 27)⟩,⟨(R Z1314 u30 30),Z5042,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2302,(R Z6156 u110 110),Z2302,Z2302⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6978 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4304,(R Z7552 u104 104),Z706⟩,⟨(R u78 Z1536 78),Z5331,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2598,(R Z6478 u110 110),Z2598,Z2598⟩,⟨Z3260,Z7088,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3586,Z7203,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),Z4626,(R (R Z7747 u30 30) u64 64),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5679,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),Z6751,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R Z7314 u104 104),(R u4 Z346 4)⟩,⟨Z1160,Z4925,Z1160,Z1160⟩,⟨(R u106 Z2178 106),Z5864,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2922 57),Z6899,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4112,Z7442,(R u4 Z564 4)⟩,⟨(R u91 Z1373 91),Z5196,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨Z3086,(R (R Z7008 u31 31) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z742,Z4402,(R Z7603 u31 31),Z742⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5387,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2649,(R (R Z6554 u30 30) u110 110),Z2649,Z2649⟩,⟨Z3331,Z7113,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R Z7142 u31 31),(R u1 Z11 1)⟩,⟨Z811,Z4480,Z7664,Z811⟩,⟨(R u106 Z1743 106),Z5416,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2693,Z6646,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7237 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1039 53),Z4676,(R (R Z7790 u31 31) u64 64),(R u53 Z1039 53)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5706,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2787 117),Z6804,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R Z7367 u31 31),(R u65 Z415 65)⟩,⟨(R u86 Z1211 86),Z4970,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z6923 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4237,(R Z7474 u104 104),(R u78 Z626 78)⟩,⟨(R u32 Z1413 32),Z5255,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u103 Z2447 103),Z6330,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7041,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R (R Z7169 u64 64) u110 110),(R u65 Z29 65)⟩,⟨(R Z890 u22 22),Z4504,(R Z7687 u64 64),(R Z890 u22 22)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨Z2713,(R Z6690 u110 110),Z2713,Z2713⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3730,(R Z7260 u31 31),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1107 86),Z4696,Z7825,(R u86 Z1107 86)⟩,⟨(R u103 Z2029 103),Z5813,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2845 117),(R Z6835 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3926,Z7403,(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5021,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2271 106),Z6106,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2981 121),Z6947,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4281,(R Z7516 u104 104),(R u78 Z684 78)⟩,⟨Z1474,Z5300,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3211,Z7070,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3506,Z7190,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z948 91),Z4603,(R Z7720 u104 104),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z5581,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2734 53),Z6728,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u103 Z316 103),Z3775,(R Z7291 u64 64),(R u103 Z316 103)⟩,⟨(R u86 Z1126 86),Z4719,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5836,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2906 u104 104),(R (R Z6880 u64 64) u110 110),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z535 91),Z4086,(R Z7428 u104 104),(R u91 Z535 91)⟩,⟨Z1328,Z5046,Z1328,Z1328⟩,⟨Z2320,Z6170,Z2320,Z2320⟩,⟨(R u121 Z3039 121),(R Z6982 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z712,Z4309,(R (R Z7556 u64 64) u104 104),Z712⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5337,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2605,(R Z6494 u30 30),Z2605,Z2605⟩,⟨Z3295,Z7093,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3594,(R Z7211 u110 110),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),Z4633,(R (R Z7756 u30 30) u104 104),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5684,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6761,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3828,(R Z7333 u30 30),(R u4 Z353 4)⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨(R (R u106 Z2185 106) u110 110),Z5868,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2929 57),Z6904,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4116,(R Z7450 u30 30),(R u68 Z580 68)⟩,⟨(R u91 Z1378 91),Z5204,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,Z6250,Z2420,Z2420⟩,⟨Z3091,(R Z7018 u110 110),Z3091,Z3091⟩⟩,⟨⟨Z746,Z4407,(R Z7628 u110 110),Z746⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5392,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2665,(R (R Z6568 u30 30) u64 64),Z2665,Z2665⟩,⟨Z3339,(R Z7117 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R Z7146 u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4489,Z7670,(R u65 Z840 65)⟩,⟨(R u106 Z1755 106),Z5526,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2697,(R (R Z6658 u104 104) u110 110),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z180 1),Z3689,(R Z7242 u104 104),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4680,(R Z7794 u31 31),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1975 u110 110),Z5792,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6820 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7375,(R u65 Z424 65)⟩,⟨(R u86 Z1224 86),Z4975,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R u57 Z2950 57),(R Z6931 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4245,(R (R Z7478 u64 64) u104 104),(R u78 Z631 78)⟩,⟨(R u91 Z1424 91),Z5279,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2499 112),(R Z6346 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7047 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,Z7173,(R u65 Z33 65)⟩,⟨(R u86 Z901 86),Z4508,(R Z7694 u30 30),(R u86 Z901 86)⟩,⟨(R u4 Z1822 4),Z5563,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R (R Z6697 u64 64) u110 110),Z2717,Z2717⟩⟩,⟨⟨(R u78 Z256 78),Z3737,(R Z7266 u104 104),(R u78 Z256 78)⟩,⟨(R u86 Z1114 86),Z4704,(R (R Z7838 u104 104) u110 110),(R u86 Z1114 86)⟩,⟨(R (R Z2052 u39 39) u48 48),Z5823,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2859,(R (R Z6842 u30 30) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3966,(R Z7410 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1280 121),Z5027,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,Z6122,Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4290,(R (R Z7525 u30 30) u104 104),(R u78 Z692 78)⟩,⟨Z1496,Z5305,Z1496,Z1496⟩,⟨Z2576,Z6442,Z2576,Z2576⟩,⟨(R (R Z3235 u31 31) u64 64),Z7075,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,Z7194,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z958 91),Z4610,(R (R Z7729 u64 64) u110 110),(R u91 Z958 91)⟩,⟨Z1871,Z5585,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6733,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 Z327 103),Z3784,(R Z7298 u31 31),(R u103 Z327 103)⟩,⟨Z1135,Z4724,Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u104 104),Z6885,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z548 4),Z4092,(R Z7433 u64 64),(R u4 Z548 4)⟩,⟨Z1336,Z5050,Z1336,Z1336⟩,⟨(R Z2344 u110 110),Z6202,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3061,Z6990,Z3061,Z3061⟩⟩,⟨⟨Z720,Z4373,Z7576,Z720⟩,⟨Z1593,Z5355,Z1593,Z1593⟩,⟨Z2610,(R Z6518 u110 110),Z2610,Z2610⟩,⟨(R u112 Z3302 112),Z7104,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,Z7219,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),Z4638,(R (R Z7763 u30 30) u110 110),(R u68 Z1004 68)⟩,⟨Z1931,Z5694,Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z6779,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3835,Z7340,(R u68 Z371 68)⟩,⟨Z1177,Z4936,Z1177,Z1177⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6908 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4190,(R (R Z7455 u31 31) u104 104),(R u68 Z587 68)⟩,⟨(R u91 Z1386 91),Z5226,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2430 112),(R Z6280 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3095,(R (R Z7026 u64 64) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z751,Z4411,Z7640,Z751⟩,⟨Z1680,Z5396,Z1680,Z1680⟩,⟨Z2669,(R Z6592 u31 31),Z2669,Z2669⟩,⟨Z3353,(R Z7122 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z7156,(R u65 Z21 65)⟩,⟨Z859,Z4493,(R Z7676 u104 104),Z859⟩,⟨(R Z1787 u39 39),Z5530,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2701,(R Z6668 u104 104),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3694,Z7246,(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z4685,(R Z7806 u104 104),(R u117 Z1062 117)⟩,⟨(R u103 Z2018 103),Z5803,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2819 53),Z6824,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7390,(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z4993,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,(R Z6062 u30 30),Z2240,Z2240⟩,⟨(R u121 Z2973 121),(R Z6937 u31 31),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4252,(R (R Z7485 u64 64) u110 110),(R u78 Z635 78)⟩,⟨(R Z1446 u96 96),Z5283,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z6362 u30 30),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7051,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3488,(R Z7179 u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4512,(R (R Z7701 u31 31) u110 110),Z917⟩,⟨(R u4 Z1831 4),Z5573,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),(R Z6706 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3742,(R Z7280 u104 104),(R u78 Z269 78)⟩,⟨(R u86 Z1118 86),Z4710,(R (R Z7842 u64 64) u104 104),(R u86 Z1118 86)⟩,⟨(R Z2056 u48 48),Z5828,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2883 u64 64),(R Z6857 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z500,Z4057,(R Z7417 u104 104),Z500⟩,⟨(R Z1309 u30 30),Z5032,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u106 Z2284 106),Z6138,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3013 57),(R Z6970 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4298,(R (R Z7535 u31 31) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u86 Z1531 86),Z5310,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2582,Z6464,Z2582,Z2582⟩,⟨Z3246,Z7080,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3564,(R Z7198 u110 110),(R u4 Z145 4)⟩,⟨(R u4 Z973 4),Z4616,(R (R (R Z7737 u30 30) u31 31) u110 110),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5675,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2742 117),(R Z6742 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3795,(R Z7303 u110 110),(R u4 Z339 4)⟩,⟨(R Z1154 u31 31),Z4730,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 Z2166 106),Z5860,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2917 57),(R Z6891 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4103,(R Z7438 u104 104),(R u4 Z557 4)⟩,⟨Z1340,Z5054,Z1340,Z1340⟩,⟨Z2356,(R Z6218 u110 110),Z2356,Z2356⟩,⟨(R Z3075 u64 64),(R Z6998 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z733,Z4386,(R Z7587 u64 64),Z733⟩,⟨(R u91 Z1597 91),Z5361,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,(R Z6532 u64 64),Z2634,Z2634⟩,⟨Z3317,(R Z7109 u31 31),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7229 u31 31),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),Z4643,(R (R Z7768 u30 30) u64 64),(R u68 Z1012 68)⟩,⟨Z1939,Z5698,Z1939,Z1939⟩,⟨(R u53 Z2761 53),(R Z6783 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3858,(R Z7347 u104 104),Z387⟩,⟨Z1182,Z4944,Z1182,Z1182⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6914,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,Z4207,(R Z7459 u31 31),Z595⟩,⟨(R u91 Z1391 91),Z5231,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6298,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3099,(R Z7032 u110 110),Z3099,Z3099⟩⟩,⟨⟨Z757,Z4415,(R Z7649 u30 30),Z757⟩,⟨(R u65 Z1700 65),Z5407,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R Z6606 u104 104),Z2673,Z2673⟩,⟨Z3372,(R (R Z7131 u30 30) u104 104),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36625 ok36625)
