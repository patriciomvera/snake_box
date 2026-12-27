import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7969930297422576746566) (lf 90117)) (node (lf 2751782949) (lf 1135039056553410672) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990211) (lf 846773493613166640) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108016365787996358) (lf 8117360108436166410262) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1384581) (lf 3293529) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 119861129461846) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301325) (lf 7305586270103599759372) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 6494001599448057430048) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1105972) (lf 10805715085) (lf 10805715085)) (node (lf 12819308723) (lf 1035923578652573742) (lf 12819308723) (lf 12819308723)) (node (lf 120960373522580) (lf 1153011674090078222) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389599349) (lf 8117396144929766834212) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983751221386) (lf 136348368306228) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 9372026979807314968678) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 1153012774004375572) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953199) (lf 1153049059767681072) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1138823) (lf 3244337) (lf 1153040265822011472) (lf 1138823)) (node (lf 15637749925) (lf 136350985551916) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 882808887701962812) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 7674728322658879438870) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033385995) (lf 3260777) (lf 5033385995) (lf 5033385995)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 7674584201973245181964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 7969822190140798730272) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 16107217008) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 1080990361923141684) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631447) (lf 1153029266276384782) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089207) (lf 8117360117232259432486) (lf 2089207) (lf 2089207))) (node (node (lf 14832607393) (lf 1080976069815566412) (lf 14832607393) (lf 14832607393)) (node (lf 17248542909) (lf 1130525561790906382) (lf 17248542909) (lf 17248542909)) (node (lf 52232909938767) (lf 1153024868632461332) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249050865) (lf 1153035866164822072) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 639028) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 140754334285892) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 1153049058022850582) (lf 811083) (lf 811083))) (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 1116987273641361452) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131955422757064) (lf 7969876222341210996748) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347153) (lf 7969876233336327274528) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 94566925893676) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8855419042361449857082) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 6789077440436839301140) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 1153042462026727462) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2617548835) (lf 136348368306254) (lf 2617548835) (lf 2617548835)) (node (lf 17248428193) (lf 1130525562327777302) (lf 17248428193) (lf 17248428193)) (node (lf 6376005665) (lf 8191345242015231868948) (lf 6376005665) (lf 6376005665)) (node (lf 3178765) (lf 7969930291925018607676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598023) (lf 3342663) (lf 598023) (lf 598023)) (node (lf 103915728511141) (lf 139650460008506) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1130531064717836382) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 1153025968546758682) (lf 8389533805) (lf 8389533805))) (node (node (lf 95667109314694) (lf 3383707) (lf 95667109314694) (lf 95667109314694)) (node (lf 3557187619) (lf 9298122878036193493036) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 5903624714399380570126) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1153040262600785952) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 95666571952174) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1135024762163740750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 6493974571253223391252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347548) (lf 8560172052492199690288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628003282983) (lf 1144031962022789206) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 1130511269347491872) (lf 1613893) (lf 1613893)) (node (lf 15839592644) (lf 8117288050842128351254) (lf 15839592644) (lf 15839592644)) (node (lf 3326229) (lf 1153035866567475262) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 1153035867104346182) (lf 286727)) (node (lf 3288670245) (lf 1135043454599921784) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 140749300326448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 7305739397988488773654) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1646737) (lf 3490139) (lf 1646737) (lf 1646737)) (node (lf 34637770743823) (lf 138552827412566) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 5903651734897633214476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 8560036935707285307424) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 13691297868) (lf 14027071633) (lf 14027071633)) (node (lf 12819308695) (lf 1080966172666970164) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 8191102044336818536462) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 8117414159328276348964) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832378011) (lf 918836587625283642) (lf 14832378011) (lf 14832378011)) (node (lf 12819325103) (lf 1130484879725854732) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8117360107336654782484) (lf 14832853197) (lf 14832853197)) (node (lf 141304358756543) (lf 1153024871048380472) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3473717) (lf 8560289163674697580624) (lf 1204363)) (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 972880880249536572) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 1153030366324899862) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624254603) (lf 3457387) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 139654889193596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 1153012773467504652) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 7674692299359418548256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243006692703223812) (lf 16644087928) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989973884518550) (lf 8855355991966666555450) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653068439) (lf 8191291195521168441358) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 14832607373) (lf 1135019265344110668) (lf 14832607373) (lf 14832607373)) (node (lf 12819243169) (lf 1130506870495608852) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 7305793440084505690132) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 8191345261806441168952) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3277119) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 16107044916) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1130522267685158992) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 8191075029336124031002) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 132503030849709) (lf 8043618180232095678508) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422724240) (lf 1153030365653811212) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419314353) (lf 1153029267484344352) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893719) (lf 94566926106668) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 9372026955618059157562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 7674521155976508391444) (lf 16711885015) (lf 16711885015)) (node (lf 1024123) (lf 7674674293757002055728) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 139646433083397) (lf 12013838499) (lf 12013838499)) (node (lf 1153025970829394080) (lf 1130506870898262042) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 5973352481) (lf 1153043560330412052) (lf 5973352481) (lf 5973352481)) (node (lf 3293453) (lf 1153035866433257532) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3457357) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 126457528238156) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 6493893502061884063756) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 8191345245313766752282) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3506559) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 9371927868729675431980) (lf 1466515) (lf 1466515)) (node (lf 14564352197) (lf 6124994650483552600078) (lf 14564352197) (lf 14564352197)) (node (lf 974899) (lf 8560289137286418513952) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1080959577006932014) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 1144034160575987790) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 7305631310497920057364) (lf 122610379350171) (lf 122610379350171)) (node (lf 114852565098911132447113276) (lf 1153030368069730352) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144904496058220550) (lf 1080983766396960858) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1459208065542299652) (lf 1130524463487221792) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15839297700) (lf 6493992586751244533782) (lf 15839297700) (lf 15839297700)) (node (lf 3277079) (lf 8191345265104976052286) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8560280150977884684358) (lf 548875)) (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 963880284776317062) (lf 1130507972423172152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642313) (lf 8191183113528157863958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767374980) (lf 3473761) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 136354072559706) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 7231844329804901122060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 7674638256163890004000) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 638983) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 1135019264605519924) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038939215151126) (lf 8191147080333092323342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 1153030367264423972) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 112159112151116) (lf 12684845197) (lf 12684845197)) (node (lf 17114325167) (lf 1130522263121756172) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7674674278363839266836) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 8191237175415384080440) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597587) (lf 3227961) (lf 1153042465382170712) (lf 1597587)) (node (lf 3154468899) (lf 119858445107246) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 1130525564877914172) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 1153035863883120662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 8855220876281263800364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 1153018271025725452) (lf 7583965263) (lf 7583965263)) (node (lf 13577312604388730732592) (lf 1153024869437767712) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253525) (lf 16912523388) (lf 1253525) (lf 1253525)) (node (lf 1405154423310975000) (lf 1080966172667134010) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571222) (lf 8191345238716696985614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 8117423167627042734118) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 990895282853200012) (lf 117656804573262) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12685090977) (lf 1130517865612050452) (lf 12685090977) (lf 12685090977)) (node (lf 17047478490) (lf 8191246162823429537812) (lf 17047478490) (lf 17047478490)) (node (lf 3514795) (lf 1153049060304551992) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3195205) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 112162668904506) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 1130525566220091472) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 7674638252865355120666) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 8855355984270085161004) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 1153035863212032012) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014896) (lf 1153030366995988512) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825475609) (lf 1035922479140667399) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1035940071326990412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 1153003977911222292) (lf 16711885001) (lf 16711885001)) (node (lf 2072827) (lf 1153022671488221232) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 981902375571374166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 140754333941786) (lf 4765294659) (lf 4765294659)) (node (lf 1585318751787155488) (lf 7674539171474529533974) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3244303) (lf 8191345264005464424508) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 139651667968076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 5903624713299868942348) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 6493992592248802672672) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 9060335621) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 837765192095268910) (lf 33538930286629) (lf 33538930286629)) (node (lf 14161584277) (lf 8559964868217642598414) (lf 14161584277) (lf 14161584277)) (node (lf 111830139851395718072385586) (lf 6789194542823244169252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982567772170) (lf 112159112134708) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1423205656064114732) (lf 1144046255204073550) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9224371956933029675210) (lf 8191075026037589147668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 8560226095687728234544) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 1144034161046044762) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 846766896543399972) (lf 1614019) (lf 1614019)) (node (lf 65427854647335) (lf 8191093041535610290198) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195163) (lf 8560181070686570725444) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 1153049061244076102) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 11543363628) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 1130522266074546232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 8191201127926667378710) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3408231) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221927) (lf 136354877866086) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784527) (lf 8191075021639542636556) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 1153018272367902752) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 16577454247) (lf 1080981565829988404) (lf 16577454247) (lf 16577454247)) (node (lf 135804653084887) (lf 7674692289463813898254) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 8191345250811324891172) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684894357) (lf 981896878013235276) (lf 12684894357) (lf 12684894357)) (node (lf 17114325167) (lf 1130491476929937422) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 7674692292762348781588) (lf 8523604059) (lf 8523604059)) (node (lf 17249067257) (lf 7969930289725995352120) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 172037) (lf 3359035) (lf 1153043565162250332) (lf 172037)) (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 936853182742134846) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8560280124589605617686) (lf 893003) (lf 893003))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 94563234906156) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583965201) (lf 8191201122429109239820) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363505) (lf 8191210140623480274976) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1252047977019793414) (lf 17046741118) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1515689) (lf 8043744288718243676218) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 1153049057485979662) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 8117504232420335550502) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 158331889188880) (lf 126452763508814) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248526497) (lf 1130491477466808342) (lf 17248526497) (lf 17248526497)) (node (lf 6376104017) (lf 8560226080294565445652) (lf 6376104017) (lf 6376104017)) (node (lf 3227913) (lf 8191237177614407335996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 140754334384208) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 8191201130125690634266) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 1080958476085739564) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 8191345237617185357836) (lf 1761491) (lf 1761491)) (node (lf 9445818463007429755056) (lf 8560226086891635212320) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 9298239989218691383372) (lf 102816351084699) (lf 102816351084699)) (node (lf 52233044189211) (lf 8191048004439824875540) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 8117423173124600873008) (lf 2072701) (lf 2072701))) (node (node (lf 11611185315) (lf 1117010364258517078) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1130504672277626912) (lf 13624713411) (lf 13624713411)) (node (lf 15906709701) (lf 6789122477532624715798) (lf 15906709701) (lf 15906709701)) (node (lf 3195157) (lf 1153049060572987452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3473751) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 16107044942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 8117234002149041668108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 7674584212968361459744) (lf 1941677) (lf 1941677))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1116988373152989230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 7231844330904412749838) (lf 14832672917) (lf 14832672917)) (node (lf 2056403) (lf 8560081973902582349860) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 119855693643828) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 6789140490831622602772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 1153040263674527792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15503515811) (lf 1117019160485757030) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 936839988602601510) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1153012774138593302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211553) (lf 1153040265016705092) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8117504250012521594950) (lf 155653)) (node (lf 3288670247) (lf 1144046255673950320) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 936845486160740400) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365787996326) (lf 8191147084731138834454) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1646725) (lf 3359067) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 126458199326806) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 7674521151578461880332) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 6789149504627947126816) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 12482723845) (lf 11879456909) (lf 11879456909)) (node (lf 12416606375) (lf 1135002771931119662) (lf 12416606375) (lf 12416606375)) (node (lf 120960776175764) (lf 7305658328797149446158) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121131061) (lf 8560118002699601379364) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 138547525812276) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 9372081032898448162936) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 6789194534027151147028) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953183) (lf 7674692312553558081592) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1204359) (lf 3260721) (lf 8191345275000580702288) (lf 1204359)) (node (lf 12416589993) (lf 138550008840236) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 891816086956720188) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 8191237156723686408214) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 139654083887216) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 8191093036038052151308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788341934) (lf 8191183119025716002848) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013756563) (lf 16107044871) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 1144050653250650164) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 8117459183229922230286) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 8560081975002093977638) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 1117004866700378188) (lf 12684796045) (lf 12684796045)) (node (lf 12819308721) (lf 140754333843470) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 7674701299961603538964) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249018097) (lf 8117540271112959230008) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1351813) (lf 3309885) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 14362001460) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 1130517868967493702) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 6789122479731647971354) (lf 811051) (lf 811051))) (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 1135001672419278892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912656949392) (lf 8117450174931155845132) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303419347121) (lf 8117450185926272122912) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 9150566947541339553850) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 6936651393026784149524) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315055288) (lf 1153043561538371622) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87650737709102135901454371) (lf 136348502523982) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295642878112) (lf 140754333909014) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6241853521) (lf 8560280123490093989908) (lf 6241853521) (lf 6241853521)) (node (lf 3195149) (lf 8117504244514963456060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204805) (lf 3342667) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 13690847308) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140421) (lf 140752387334238) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 8191291202118238208026) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 7674512145478718750734) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 8191345248612301635616) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 963865986695086126) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1144031961552699470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 6789122476433113088020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628003266595) (lf 1144031962157006934) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953832472922519257092) (lf 1130512368859136032) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15839592612) (lf 8191075027137100775446) (lf 15839592612) (lf 15839592612)) (node (lf 3162391) (lf 8117540274411494113342) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 8191327255104513048646) (lf 548871)) (node (lf 3825541157) (lf 1144050653720461432) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 140749300523056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7674674279463350894614) (lf 1908841) (lf 1908841))) (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 139652339056726) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 8191048000041778364428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 1153012774809681952) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 13691314252) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 1144016568389681204) (lf 16577454265) (lf 16577454265)) (node (lf 48934106488855) (lf 1153012773601722382) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8191201135623248773156) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 102263641718842) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 1130491476795719692) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 8191147083631627206676) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106334) (lf 8191210153817619808312) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3522869) (lf 1153043564356943952) (lf 1335435)) (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 990895278759051324) (lf 5973352521) (lf 5973352521)) (node (lf 16712016073) (lf 8117504223624242528278) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 783720896652492844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 7674638245168773726220) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992432) (lf 7969840204539308245024) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 16643981319) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9298077849736501100602) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1153035863346249742) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 1153022670817132582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846764701211852940) (lf 1144026464464650316) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17248542897) (lf 1130507970007253012) (lf 17248542897) (lf 17248542897)) (node (lf 139652943790294) (lf 7674728321559367811092) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260675) (lf 1153042463234687032) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 16643981364) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1130524466708447312) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 8560009910810986151962) (lf 2056429) (lf 2056429))) (node (node (lf 13758505101) (lf 3473785) (lf 13758505101) (lf 13758505101)) (node (lf 11879702697) (lf 8855274919476792344620) (lf 11879702697) (lf 11879702697)) (node (lf 1080978823225868432) (lf 8117504218126684389388) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132506789224625) (lf 7674737335355692335136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 94567060324396) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 7969669061156398088212) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 8117396151526836600880) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 139646903238734) (lf 12013854883) (lf 12013854883)) (node (lf 1153025970560958624) (lf 1130517866014703642) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1585318752055656528) (lf 1153049057888632852) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3326221) (lf 8117540273311982485564) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3359055) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 131955086458956) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 7231763265011608305676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1153042461221421082) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 7305586271203111387150) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 1153043561135718432) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161576596) (lf 1080959577141149742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 1080990361923141710) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733373595) (lf 7674566191972782178324) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 7969930285327948841008) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10847144907794660253702) (lf 1117012563281772634) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490495683) (lf 1130525562998865952) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 6789140491931134230550) (lf 1892455) (lf 1892455)) (node (lf 3293463) (lf 1153042463637340222) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 1153042464174211142) (lf 286739)) (node (lf 7046897705) (lf 11543150636) (lf 7046897705) (lf 7046897705)) (node (lf 1035937878814244998) (lf 1130512370469748792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 8560117995003019984918) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 138553095848026) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898083468) (lf 7674566187574735667212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 8117360113933724549152) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 1105998) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 131948912164916) (lf 12819259543) (lf 12819259543)) (node (lf 122610110882003) (lf 1153018271159943182) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 8560226089090658467876) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 112159246368844) (lf 14832328845) (lf 14832328845)) (node (lf 12819325103) (lf 1130524462145044492) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 8117396136133673811988) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 7969885253729721565240) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3277113) (lf 8560289168072744091736) (lf 1597603)) (node (lf 3959808043) (lf 126455514972206) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1044938474623098940) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 8191327228716233981974) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9150368781461153497132) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 8191183108030599725068) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 7674701306558673305632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 1116994970222968890) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 1153042460416114702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956300009) (lf 1153025969352065062) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990895282450497676) (lf 119852807864325) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17248526521) (lf 1130522263658627092) (lf 17248526521) (lf 17248526521)) (node (lf 17047478486) (lf 1153030366190682132) (lf 17047478486) (lf 17047478486)) (node (lf 3383707) (lf 7674701321951836094524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 12482887738) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1130531063778312272) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 1153018271965249562) (lf 1958091) (lf 1958091))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 8117540246923703418892) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 7969930276531855818784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 1080958477495304236) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 1117004865827618892) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711884953) (lf 6493947549655459119124) (lf 16711884953) (lf 16711884953)) (node (lf 2089211) (lf 7674692308155511570480) (lf 2089211) (lf 2089211))) (node (node (lf 10773096719422698307588) (lf 1035945570965700694) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5033746499) (lf 1130493677161185312) (lf 5033746499) (lf 5033746499)) (node (lf 843875) (lf 8191048005539336503318) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 1153042463503122492) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 14362001486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 6051198665889813790732) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 6789140497428692369440) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 117656804573189) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 918829986595897390) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836805) (lf 1153003977508569102) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 6936768495413189017636) (lf 2056439) (lf 2056439))) (node (node (lf 1270064574753816586) (lf 112159246352436) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107373) (lf 1135043453861691470) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 8560009907512451268628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548160517701820) (lf 1153035865627951152) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503532199) (lf 1144034161180262490) (lf 15503532199) (lf 15503532199)) (node (lf 13758963909) (lf 936838889090973732) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 1153011674626949142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 8191291225207982391364) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8117540284307098763344) (lf 1138821)) (node (lf 15637749927) (lf 119858310889516) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1130525564609478712) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1153024868766679062) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033271307) (lf 3424615) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155279) (lf 138553901154406) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 8560009903114404757516) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 6936804522011184791584) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 15435874309) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 1144031961552699444) (lf 16577454231) (lf 16577454231)) (node (lf 122610110881943) (lf 1153024868229808142) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040055) (lf 1153042461892509732) (lf 2040055) (lf 2040055))) (node (node (lf 14832378005) (lf 1035940073541779532) (lf 14832378005) (lf 14832378005)) (node (lf 12819341497) (lf 846754801915494414) (lf 12819341497) (lf 12819341497)) (node (lf 6376054863) (lf 7969840197942238478356) (lf 6376054863) (lf 6376054863)) (node (lf 17249067249) (lf 8117504242315940200504) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 303109) (lf 3391803) (lf 1153049062720471132) (lf 303109)) (node (lf 11611234467) (lf 139649654702126) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 1130525565012131902) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153042460952985622) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672361) (lf 981879282806980652) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 1153024868095590412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1153025968949411872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 17046683655) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 8855401027962940342330) (lf 1515673) (lf 1515673)) (node (lf 8120901719) (lf 5682272796012252938260) (lf 8120901719) (lf 8120901719)) (node (lf 141303956054201) (lf 8191291208715307974694) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319065) (lf 126452897726542) (lf 1319065) (lf 1319065)) (node (lf 12416589985) (lf 846759199962005526) (lf 12416589985) (lf 12416589985)) (node (lf 6376103969) (lf 1153035863748902932) (lf 6376103969) (lf 6376103969)) (node (lf 3260681) (lf 1153029269363392572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3162439) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 131953878499386) (lf 97318390292645) (lf 97318390292645)) (node (lf 981896882577490058) (lf 1130525566756962392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1663147) (lf 1153024869035114522) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 3506557) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 1135001672419491884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794259) (lf 1153042460281896972) (lf 1794259) (lf 1794259)) (node (lf 974965) (lf 1153035864554209312) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 9372026965513663807564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278171) (lf 8559982885914686996500) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 1153025970023153712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11611218085) (lf 1117010364392734806) (lf 11611218085) (lf 11611218085)) (node (lf 13624729795) (lf 846764697520144416) (lf 13624729795) (lf 13624729795)) (node (lf 15906709669) (lf 7231844335302459260950) (lf 15906709669) (lf 15906709669)) (node (lf 3227925) (lf 1153030369009254462) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3490135) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 16643981390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 8191020978444014092300) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8191093047033168429088) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 425989) (lf 10805715087) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 1135002771930906670) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 120960776290500) (lf 7674566188674247294990) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056371) (lf 1153018272636338212) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 119855827861556) (lf 12550627467) (lf 12550627467)) (node (lf 1548461) (lf 9298276023513268551766) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 7674584206371291693076) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 8191345257408394657840) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503581351) (lf 1135033558861054054) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 1130517866820010022) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 6789194535126662774806) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 8191345268403510935620) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8191291226307494019142) (lf 90119)) (node (lf 3825541159) (lf 1144046255808168048) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1130517867491098672) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166769830) (lf 1153018271696814102) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1253521) (lf 3391835) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 131955757547606) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8191029985643268849676) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 7674593220167616217120) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 12482723847) (lf 14026940557) (lf 14026940557)) (node (lf 12416606359) (lf 918836583665713204) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 7674593210272011567118) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1153022670682914852) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797005) (lf 139646903238708) (lf 10805797005) (lf 10805797005)) (node (lf 174830805049390) (lf 138001326563388) (lf 174830805049390) (lf 174830805049390)) (node (lf 14832853197) (lf 6936768486617095995412) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953151) (lf 8117414170323392626744) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335431) (lf 3309873) (lf 8560280156475442823248) (lf 1335431)) (node (lf 15637815465) (lf 139649520484396) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 936852083230507068) (lf 5436416069) (lf 5436416069)) (node (lf 16712081641) (lf 7674737329858134196246) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403029131) (lf 3359083) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 138555109113976) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1153011673955860492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 8560118000500578123808) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 1144052852273938484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068487) (lf 1153030365788028942) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023655) (lf 1153018272770555942) (lf 2023655) (lf 2023655))) (node (node (lf 14832279693) (lf 1117004866834595916) (lf 14832279693) (lf 14832279693)) (node (lf 12819308705) (lf 1130491477332590612) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451407) (lf 8191210134026410508308) (lf 69825364451407) (lf 69825364451407)) (node (lf 1157564759124410608) (lf 8191327247407931654200) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1613957) (lf 3162431) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 14630469684) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 1130525565549002822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 7231844337501482516506) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 97318524526761) (lf 1144008871808237612) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823225868432) (lf 8191237151226128269324) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 8191237162221244547104) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 918828890909671468) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 7010438369321756573716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531562716496056) (lf 1153049059096592422) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 138547391594574) (lf 11208532131) (lf 11208532131)) (node (lf 1153025970829459632) (lf 1130491477735243802) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 6241853473) (lf 1153042460818767892) (lf 6241853473) (lf 6241853473)) (node (lf 3244301) (lf 8191291220809935880252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335877) (lf 3375437) (lf 335877) (lf 335877)) (node (lf 130304007577765) (lf 117661435084876) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 140754334498910) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 1153035864151556122) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 8855419034664868462636) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 8191020979543525720078) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 8560280130087163756576) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 981880385338818606) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1080983764853276750) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 6936696429023057936404) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675216444) (lf 7674737344151785357360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846892702916925472774) (lf 1035947770123173978) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1459205866317692932) (lf 1130517866417356832) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 129757942939812) (lf 8560009908611962896406) (lf 129757942939812) (lf 129757942939812)) (node (lf 3211543) (lf 8191327250706466537534) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8560262136579375169606) (lf 155659)) (node (lf 7046766629) (lf 1144052852743716988) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 140754334122032) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 7969822184643240591382) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 126458467762266) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 1153006176397639692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 6789194540624220913696) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 638981) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 112155421147188) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 7674638246268285353998) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1153024869706203172) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845205) (lf 963872583764852794) (lf 12684845205) (lf 12684845205)) (node (lf 1564847) (lf 846753702403866636) (lf 1564847) (lf 1564847)) (node (lf 1810637) (lf 8560081965106489327636) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106302) (lf 1153025970560024632) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3178809) (lf 1153049061915164752) (lf 1597579)) (node (lf 3154485291) (lf 11677581358) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1130524465366270012) (lf 7047094345) (lf 7047094345)) (node (lf 16712016041) (lf 8191291199919214952470) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 7527055302971760164908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 8191147079233580695564) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 8117414157129253093408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 16644104312) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 66524279119913) (lf 963872580610670650) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571270) (lf 8191327224318187470862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 7674692302657953431590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 990879889287708812) (lf 1144026464598868044) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17248542881) (lf 1130512368053829652) (lf 17248542881) (lf 17248542881)) (node (lf 14967062742) (lf 1153029266679037972) (lf 14967062742) (lf 14967062742)) (node (lf 3326211) (lf 8560289150480558047288) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 16912449588) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107553867) (lf 999913473130086480) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1153009475872096282) (lf 1941707) (lf 1941707))) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 11879702673) (lf 9371783753541599313964) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 8191291194421656813580) (lf 1728595) (lf 1728595)) (node (lf 141303419117745) (lf 8191246169420499304480) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 963882476215320652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 8117243013746342936596) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007707) (lf 8191183127821809025072) (lf 1007707) (lf 1007707))) (node (node (lf 801734203301724323) (lf 139647037456462) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1153024871049330848) (lf 1130522264061280282) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1585318752055656480) (lf 6493947550754970746902) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3162383) (lf 8191327249606954909756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3408207) (lf 335897) (lf 335897)) (node (lf 130303739076749) (lf 136353133035596) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 7674485122781442850828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974509) (lf 1153043560733065242) (lf 1974509) (lf 1974509))) (node (node (lf 2214731789) (lf 1105925) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 9298239971626505338924) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 7674521152677973508110) (lf 14832787653) (lf 14832787653)) (node (lf 811059) (lf 1153049058693939232) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1135002772535476270) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1135033558256894030) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245066907) (lf 7969714097152671875092) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606910140) (lf 8117504237917893689392) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10847144907794593103878) (lf 1117012563415990362) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931139) (lf 1130531060557086752) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 6936714444521079078934) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326231) (lf 1153043563148984382) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 8560289158177139441734) (lf 548883)) (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 936849884207251512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 1153022669743390742) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 139652607492186) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 7969714092754625363980) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 8191147090228696973344) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 14362402902) (lf 3422740499) (lf 3422740499)) (node (lf 12013854871) (lf 138546787237940) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748119) (lf 8191183109130111352846) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 1153035864822644772) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832607387) (lf 963882479369502796) (lf 14832607387) (lf 14832607387)) (node (lf 17114325179) (lf 1130525561656688652) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 8191183112428646236180) (lf 6376087639) (lf 6376087639)) (node (lf 17249067261) (lf 8191246182614638837816) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 1153043564893814872) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 131953073193006) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 140750105632828) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 1153040261929697302) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 9297942734051098345516) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1153022669072302092) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 7969849211738563002400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1252013892092182534) (lf 16912539772) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1405189058262794264) (lf 1135009369000886330) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061472918) (lf 8560289127390813863950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956299993) (lf 1153029267886997542) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 990895282853150860) (lf 119855693643854) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685025441) (lf 1130525562193559572) (lf 12685025441) (lf 12685025441)) (node (lf 139652943790294) (lf 8117504222524730900500) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 1153025970828460092) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3260741) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 117660227125306) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 140751447810128) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8191183115727181119514) (lf 1958059) (lf 1958059))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686381) (lf 9298077842039919706156) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 8191327223218675843084) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107209818288) (lf 8117504229121800667168) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5973155865) (lf 1080958476085460999) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 1135019264605536332) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117012018962432152) (lf 7305604288900155785236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056411) (lf 8191201142220318539824) (lf 2056411) (lf 2056411))) (node (node (lf 10773132748219717271556) (lf 1035945571099918422) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5570617411) (lf 1130494776672829472) (lf 5570617411) (lf 5570617411)) (node (lf 811075) (lf 1153006177068728342) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 8560289152679581302844) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3342675) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 14630469710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 2072813) (lf 6936714450018637217824) (lf 2072813) (lf 2072813))) (node (node (lf 5436088337) (lf 11543085061) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 981880382318608430) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836757) (lf 1153006176531857422) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426299748362) (lf 9060335668) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1548475) (lf 8855419057754612645974) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 1153009475469443092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 8117540266714912718896) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 1080990363332509798) (lf 11745419427) (lf 11745419427)) (node (lf 1646789) (lf 140754334023716) (lf 1646789) (lf 1646789)) (node (lf 108203214782563847118798886) (lf 7305658333195195957270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1153035866970128452) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 8191327260602071187536) (lf 1204357)) (node (lf 11879653541) (lf 126455380754476) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 140754334187576) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 7674701301061115166742) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 131404458762415) (lf 139653412798566) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 1153009474932572172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 7231952427191074488352) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (node (lf 16577257623) (lf 1080983764853276724) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 8117423154432903200782) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1153043561404153892) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894349) (lf 1080976069681348684) (lf 12684894349) (lf 12684894349)) (node (lf 12819341489) (lf 936826794463068174) (lf 12819341489) (lf 12819341489)) (node (lf 8523604055) (lf 8117414150532183326740) (lf 8523604055) (lf 8523604055)) (node (lf 141304224751857) (lf 8191291218610912624696) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 565253) (lf 3473723) (lf 1153049062854688862) (lf 565253)) (node (lf 12550774955) (lf 12482723892) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 1130517868833275972) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 8560289131788860375062) (lf 909387) (lf 909387))) (node (node (lf 9887797121270128132100) (lf 3473779) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695672337) (lf 1035922479140732972) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 8191210129628363997196) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 7305793446681575456800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 17046757502) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 9150548933142830039098) (lf 2039993) (lf 2039993)) (node (lf 5973401625) (lf 5903633724897170210836) (lf 5973401625) (lf 5973401625)) (node (lf 136904835801273) (lf 1153035864956862502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319057) (lf 131950321729614) (lf 1319057) (lf 1319057)) (node (lf 17248493745) (lf 1130506870629826582) (lf 17248493745) (lf 17248493745)) (node (lf 6376071249) (lf 8191327227616722354196) (lf 6376071249) (lf 6376071249)) (node (lf 3293449) (lf 7674737350748855124028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3211591) (lf 204807) (lf 204807)) (node (lf 97318390292621) (lf 136351925076026) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1130525567025397852) (lf 1679437) (lf 1679437)) (node (lf 1126030764565676202) (lf 7305766421785276301338) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 79174434898054) (lf 3539325) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 8043744281021662281772) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1153043559793541132) (lf 1728707) (lf 1728707)) (node (lf 1007733) (lf 8117540257918819696672) (lf 1007733) (lf 1007733))) (node (node (lf 14563877015) (lf 1144008871808172039) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 981902372551442510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 1153006176934510612) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 7674728336952530599984) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 774711505958748292) (lf 1135024762768031830) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 1130506871300915232) (lf 14161600707) (lf 14161600707)) (node (lf 15637979301) (lf 7674566193072293806102) (lf 15637979301) (lf 15637979301)) (node (lf 3277077) (lf 7969930293024530235454) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3211609) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 16912449614) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1153002877862707212) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 8560027928508030550048) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 1089588) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 9297996778346138517550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120960776290452) (lf 8191075022739054264334) (lf 120960776290452) (lf 120960776290452)) (node (lf 1728691) (lf 6936804524210208047140) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 126452763508788) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 9372026973210245202010) (lf 2072765) (lf 2072765)) (node (lf 6241869901) (lf 8117306064141126238228) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544365527102) (lf 1153042462697816112) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 1135033558995271782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 1130525563401519142) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 1153042464039993412) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 8560226107782356140102) (lf 155655)) (node (lf 7046766631) (lf 1135043454465704056) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1130525564072607792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185733798) (lf 6936804516513626652694) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1384593) (lf 3473755) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 136353804124246) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629901) (lf 1153003977374351372) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 8191102054232423186464) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 12819308711) (lf 102259816349748) (lf 12819308711) (lf 12819308711)) (node (lf 52232775721031) (lf 8117315068041846112270) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543))) (node (node (lf 12684894363) (lf 918836587491065914) (lf 12684894363) (lf 12684894363)) (node (lf 1564859) (lf 138004279394403) (lf 1564859) (lf 1564859)) (node (lf 1810651) (lf 7674638249566820237332) (lf 1810651) (lf 1810651)) (node (lf 141304358887647) (lf 8191201146618365050936) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3424565) (lf 1153042464845299792) (lf 1597575)) (node (lf 15637881001) (lf 11677368366) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 1130517868296405052) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 8191246163922941165590) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3391851) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 139654620758136) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 7674593209172499939340) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1153022670414479392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 918836583800078394) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976533143) (lf 8117504219226196017166) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 7674674288259443916838) (lf 2023639) (lf 2023639))) (node (node (lf 14832607381) (lf 1135019265209892940) (lf 14832607381) (lf 14832607381)) (node (lf 17248542905) (lf 846758100450377748) (lf 17248542905) (lf 17248542905)) (node (lf 69825364418639) (lf 1153025968144105492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 1153040264211398712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 15435874356) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 140754334302278) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7674566195271317061658) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 7527109346167288709164) (lf 11879702701) (lf 11879702701)) (node (lf 131955422757008) (lf 1153029266142167052) (lf 131955422757008) (lf 131955422757008)) (node (lf 141303419314385) (lf 8560172043696106668064) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410071) (lf 918828887084204039) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9298239979323086733370) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 7305586274501646270484) (lf 14564384969) (lf 14564384969)) (node (lf 1153058409375531192) (lf 6936804530807277813808) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11476967587) (lf 138547525812302) (lf 11476967587) (lf 11476967587)) (node (lf 1153025970829459616) (lf 846761398985261082) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 6241787937) (lf 8560289130689348747284) (lf 6241787937) (lf 6241787937)) (node (lf 3260685) (lf 8560226102284798001212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3391821) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 119860458373196) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 5903597691702104670220) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 1153040262198132762) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3473791) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 9298140892434703007788) (lf 1466531) (lf 1466531)) (node (lf 14832836819) (lf 1153002877996924942) (lf 14832836819) (lf 14832836819)) (node (lf 974931) (lf 1153042461624074272) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 1035923580867362862) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1135026961187029070) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 7231844334202947633172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050138345532) (lf 8191246178216592326704) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811084653856798556166) (lf 1080983766262743130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459208065340948484) (lf 1130522264463933472) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15570862244) (lf 1153009475603660822) (lf 15570862244) (lf 15570862244)) (node (lf 3227927) (lf 1153040264614051902) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 8191345269503022563398) (lf 286731)) (node (lf 3825606697) (lf 1144052852877934716) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 846777891659677752) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 8117396137233185439766) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646761) (lf 3408225) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 131956025983066) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 6493974566855176880140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 7231916398394055458848) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 1089614) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 1080976068271767604) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151174) (lf 8117360104038119899150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 7674728330355460833316) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832328853) (lf 1135009369739460666) (lf 14832328853) (lf 14832328853)) (node (lf 2089151) (lf 1130517865075179532) (lf 2089151) (lf 2089151)) (node (lf 2072797) (lf 1153018271562596372) (lf 2072797) (lf 2072797)) (node (lf 9445881521099733975230) (lf 7305793459875714990136) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3211577) (lf 8191345279398627213400) (lf 1335443)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 999902478013808700) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 8560226081394077073430) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 8486285994806401679404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 8560081960708442816524) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 8191201133424225517600) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 16912449541) (lf 1220755) (lf 1220755)) (node (lf 66524279119897) (lf 981886979388588090) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191327264458147414166) (lf 1153040261392826382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 1153024869840420902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990895282853200020) (lf 117656670355534) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685090993) (lf 936830092997951508) (lf 12685090993) (lf 12685090993)) (node (lf 139652943790294) (lf 7674737328758622568468) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 1153043562746331192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 17046683700) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 999913474740699216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941675) (lf 1153011674895384602) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 8043699245025388494892) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 8560226075896518934540) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014928) (lf 8560181050895361425440) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893717) (lf 1035922481221517356) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 981896874993238092) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 8191029990041315360788) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 8560118009296671146032) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 981902375437156438) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1130525562596212762) (lf 1597507) (lf 1597507)) (node (lf 1585318752055590944) (lf 7305604289999667413014) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3211535) (lf 1153040264479834172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598041) (lf 3440975) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 138552156323916) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1152999579327774732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 1153049058291286042) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 9060122629) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286643) (lf 9372080991117006307372) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832787605) (lf 8191029986742780477454) (lf 14832787605) (lf 14832787605)) (node (lf 679987) (lf 1153012775078117412) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 1144009971790233646) (lf 50031738707979) (lf 50031738707979)) (node (lf 1423171021246464044) (lf 1135039055815114830) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610245001371) (lf 8117288049742616723476) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606779068) (lf 8191291214212866113584) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11342766243) (lf 1135026961925505114) (lf 11342766243) (lf 11342766243)) (node (lf 13758931139) (lf 140754333990944) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 7674584207470803320854) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162395) (lf 1153049060707205182) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 1153043563685855302) (lf 548899)) (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 1130517868027969592) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282196222757367775272) (lf 7674692293861860409366) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812045835) (lf 3359079) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 131956831289446) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 8117288045344570212364) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 8560081971703559094304) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 14630821978) (lf 5570256915) (lf 5570256915)) (node (lf 12819161239) (lf 981902372551442484) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881991) (lf 1153022669206519822) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1153040262869221412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 981896877879017548) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866543) (lf 140754333827084) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087631) (lf 1153022669609173012) (lf 6376087631) (lf 6376087631)) (node (lf 141304358969585) (lf 1153030368606601272) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 106501) (lf 3326265) (lf 8560289170271767347292) (lf 106501)) (node (lf 3959775243) (lf 136351119769646) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 140754334220348) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 8191345243114743496726) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 918828887084269612) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965257) (lf 7674692288364302270476) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363537) (lf 8117423164328507850784) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777027746147745798) (lf 17046683653) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 1144016568389845050) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798001593970114710) (lf 1153043559927758862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1153030367398641702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 119855827861582) (lf 1318945) (lf 1318945)) (node (lf 17248526513) (lf 140754333892628) (lf 17248526513) (lf 17248526513)) (node (lf 6376104025) (lf 8191291198819703324692) (lf 6376104025) (lf 6376104025)) (node (lf 3211529) (lf 7305793462074738245692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3293509) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 119859250413626) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 140751448006736) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 1153022670011826202) (lf 2056395) (lf 2056395))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 9371864818334892130348) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078690807826) (lf 1153040261258608652) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445818464106941382832) (lf 8191291205416773091360) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893333) (lf 1116987274514333740) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 8855419052257054507084) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 1153024870511509552) (lf 2056379) (lf 2056379))) (node (node (lf 11342749859) (lf 1080981567373705302) (lf 11342749859) (lf 11342749859)) (node (lf 13356277955) (lf 1130500274231050272) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 6493974572352735019030) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 1153043563014766652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3424599) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 15435874382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 7674512144379207122956) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941709) (lf 7231862355198526914592) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 11677319173) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1035923578652360750) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564237461) (lf 6493974567954688507918) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 8191147092427720228900) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 117656670355508) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 6493992585651732906004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 8191327243009885143088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427555) (lf 1080990363466727526) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679557) (lf 846767996055027750) (lf 1679557) (lf 1679557)) (node (lf 108203214782563297027211302) (lf 8191102048734865047574) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 8191327254005001420868) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 8560262142076933308496) (lf 1335429)) (node (lf 12416524453) (lf 131952938975276) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 855787289937690684) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 1153025968278323222) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 131403519221903) (lf 136355548954736) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 7231862344203410636812) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 7674674284960909033504) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 855785096216887446) (lf 1144034160575987764) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 1153025967741452302) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 6789194543922755797030) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832377997) (lf 1080976068271767559) (lf 14832377997) (lf 14832377997)) (node (lf 12819341473) (lf 1130517865209397262) (lf 12819341473) (lf 12819341473)) (node (lf 8523604047) (lf 8191201126827155750932) (lf 8523604047) (lf 8523604047)) (node (lf 17249050873) (lf 8560226100085774745656) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 13690830900) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1130525565414785092) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 1153043560464629782) (lf 909355) (lf 909355))) (node (node (lf 9887797121270329483268) (lf 3506547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 1080958476085526572) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 1153025967607234572) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 7674728328156437577760) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 783720902088310828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 6493929535256949604372) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186392) (lf 8191345251910836518950) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1335331) (lf 131950455947342) (lf 1335331) (lf 1335331)) (node (lf 17248493729) (lf 1130517865746268182) (lf 17248493729) (lf 17248493729)) (node (lf 6376071201) (lf 1153040261795479572) (lf 6376071201) (lf 6376071201)) (node (lf 3326217) (lf 1153030368875036732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3293511) (lf 335879) (lf 335879)) (node (lf 95119232770189) (lf 138550948364346) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 140754334482524) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 8560145018799807512602) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464518) (lf 3359103) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959857203) (lf 8855401020266358947884) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1153049057351761932) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 8191327234213792120864) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 95666437734446) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 1080981565829988430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 6051252713483388846100) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 8191237171017337569328) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 945866985711370435) (lf 1130507970812559392) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15906414757) (lf 7969714098252183502870) (lf 15906414757) (lf 15906414757)) (node (lf 3293461) (lf 8117504245614475083838) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3277145) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 17046683726) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960662733) (lf 5903633720499123699724) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 1153011675298037792) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 425991) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 918829986730311726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761350267028) (lf 1153009475066789902) (lf 118761350267028) (lf 118761350267028)) (node (lf 137455463973042) (lf 7674674287159932289060) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 14698373275) (lf 131950321729588) (lf 14698373275) (lf 14698373275)) (node (lf 16980091053) (lf 9372081016405773746266) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 1153011674492731412) (lf 8389369947) (lf 8389369947)) (node (lf 115457101795695841518534718) (lf 1153043562209460272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 140754334040102) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7674638250666331865110) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391779) (lf 1153043563551637572) (lf 3391779) (lf 3391779)))))))
set_option maxRecDepth 524288 in
private def p31808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf41c38320a31f1a643c6518d8d2e180a8c5c041008a13fc28085390af6172a8c4c4db0b0e1402441c88311c222342e55187867a1c6c3a0489b91362324437518585ca0c828c1c6250bc145ee2bf8599222145d634585f28f7323043dc807290e721cc039509782b602423f1c8cd0fc51f0e3aa87530f8505960b291749173235445c86f08f771eec0394acda2f61f9a3ecc8cf0fb11f0e2d58acc85871f0c84b82c2959b2da46224ac5958a0da45665181a2f21eda8bfc10f026d2dde6328b698ea62da45b1c5950b2e16645b14b698eaa1d4c5aecb5d16ee166c5b44b5d8b3a167c5ae517d837242ee85d87c29177232445d86f08f9b23343e6517b91821fea8bcc8cf0f8545de0b39175820e02428b9c36b06d225028b8c109012145be0db83cca2db1f0c46787e49053227441447bb8f7604a445587dc90e71ee44608872900b2304402516b81fe02428b4c1690121459e16c82d70121459616491638d360ab28b0c329064204740ad813ea2bf15dc32e84e509c608fc8aec23b0069456e1ee83d709f50bb617682eb21f945663a9871d0d3a1e3282cc75120b121de4648876a2af05a41119155821602428a9c84d1081454616382aa913b22d444e48df91be20e43bcc74b0ef21ba41a4514fa0fa23428a6c6ab05660aaa8a5c4cf0b2a157a8a4c8d5111d451e1ba817f22494516468886b91c221aa86dc5d321b5450e1ba9124a2831c3c3458776a27f10142f950f7912643da89ec0fd01b94436337910ca20310f4048504988a6136c2c28576a08f1d5c823836120920bac1769100a27705c489cc7f70fdf23343f751378ffa43168628072a08f1d5c32d82470492411a89ac7fb106323044185133844218ca86cc2e521b122064408835911620d2288c4cf0a2144c6342911ca25f1a143bb48a98d361b52323c8a90c8d44b634c878aa2571a6c15551298e3e1e2a87fc7570dfa0bac17690ff0af11ebe3d788d2a24f12b435650eb8e9a112c33390ea8f671ecc4688762a24b1d5c121838906bd448e1fb8488a23b1d34449911d21ed447e33f911ea24308f41bb911f819a09da88ec8830eee1ecc36d88d10ec1446e4708882a1ef1d342b185610c7a43da3bec74b0ef9446644785cea22f1a443be48938e92237c47187b30f5e234444291168f631ec444951178ac6158431c86e10ec1444633491110eed14d626e84df006914be29a86f50a5d44563a5876121c6444e3a5870f0d161de22fbc5d30bed44468718766a1a3413c3bb486588de434443286eb114b1ecc4528646a21f1da432388d111c22292886c7a10ed922263d88888a21715fc88351098cce1604883c5a50e9644143b088d10f66220c46f906aa20b169422686910e961b6c370877720f2157a881c8d51109440622c90ff88ae00d287ec45508a200d283cd079110943ee25886aca1f3437447250f78dce1dda87ac7110b4e1dda434c8b510d143ce35590f191a6235445750efa09622b2876c44b0e9643ae47187af110a237c3d988d10b021d84370855ea1d31a14873c74b0ef1428633c90a0a1cb0ad435650e3a19a237a870c21b042a178a86fc2e506ea436286ec8c91135229e4538646a1b710142fb50d98caa19441c3835aa1af033413c46458c761914356828109411dde3a58776a1ab136437f50d387e20f7a868c55f08de220c4708864a19f220c866c8e111a1206e45a881aa1971c6c864c33d0e89431e19a80731066431645587baa1870ba437f8121064543061eb8412a17f01140548475019d42f63ec90bb919e1fe285cc4e10ae542de07681b880cb01a40328097017142d6393813ea0871c9482150b388661312858c5130a321bfa857d0af1d1a084c74b50af841e084475250ad8082058404850ab8bfa1972852c057214942a602a8239047607f2851d0a31d8e109476c4ebd9d7a107c20e8ebe9d7b3b2c2128ebca14f429c767841d1d8d429e21184291d7942961ed8410a14710b42148ebea1431d5c11e865c8003004400083e2a13f080c1088e889ce308441068e70a13b015410c8090a137083c1985099847219fc229865ca12f233c40f509588661322849c057086e0242848ceed0d4e3b6a847c3a707463a62846cd750f1235c2845c7530e3a1bfa844c3a507760efc7ad4803919e200a799c3a5077e3cca42dc8cd10b5421e3a98715210b1a841c8878ca1071d4433a876ca1030d041a18090a0ff1104048507d91c220e20f7c2e7067207bc190507ba0c6172a83cc7af11c5131e81184c1898202242635077895611242375045a08a15e283ac4ab0b9d41ce3ab823d06e60d7a82bc37f0cfa1d4482b50718fce23043e8506f8e4e1bfa836c75508a615da835c74b0d2211343bb86e70abd41a61be858f20cf1d4433a8772a0cb10ec39f5063a096223282ec3f70bd120ee382866906da1d8a1a6c74b06990d2e3a5905d0f6623441a5883b0f5e238c1a6c77b0efa1b6c31a876286970d2c371834ca0c3238c82fc8d5107541763a5883911be0d2c374877aa0b70b7c1a450598b1e1daa82bc58f0ee5415625585ca869b0d3431d8762a0a710f431950518e96220c44287b30f5e234447187610c6a1dda827c64711c6229e46a88a6a09b1c043338762a097238446f50498aee1bf41b050478aee411627184e50069410e34f81fb0c1141063908792a07f166c22484050939) (ReplayFast.packedGroup 6 0x491638487012469490e2c88772a4830d7c91fc0ad01c148f612382490a6948ee30d91d28f171c7434e878aa4730e248fe52378cfe03342475235a0a2157c31c863d0ec2438c3bb5233911e22343d7904b0ec218d43bb52318c160fe4300522f8a721cb2916c4db09f548ae8718762a45307240ee504782fe0dd4823522787ae1042912c58509b647c48e983f7088615540b18500a447160c8eb84ab233a236a910c69d0e3a10d42218600a43f136427d521d9db63b46768849719fd486e46d8760a433047485a5217a206157a90ac3e310b201ca909c6750ed54846466872d10ea230a907cee11da2142c6f350658c5641921f9c67707e61782378c8890de1483633a85e0a41702ac06d52098aa21d0a903c7af11894816253849ca407089c31952018aae16b28ffc8250f6d47f6121835aa3f702ac07051f98c9217828fbceed1dc21cac75350eda1da40f28fac80d07c547ce1098205117d47c626d858507ee13ea8f7c7a90f9d47b609b87e30f59448e33b9122a3d702ac89e51e9815603728f3c2cd059602428f2c67520b1478e2be844b112d47862c291df89b615c28eec6a1225146462be9190a3b70e443508790a3b30b7c1a851d78b0647563338760a3a719dc1fb85e0a3a31c7c84248c1895623028c9c7010cce16048c991cfa19e1d828e4c0ff01bd46f64388886a34b145c2aa519d8f62172a8c9c4cf0b024646225855ea2ff11342af517b85a60b4404851758896158a8b0c53b0e59457e1198350a2970894319486f90de21dc287513f81fa037a888c22d0c8d43b67d7872b2069435e1eb8414a11f229c44c48658e9a2192835c0372325416e3aa915e8c8b1a5432250458e92444281fc051239123863a4917a91ab46848b048cf8eaa4112466c713227d232633090ec918f169483548c18d1a40fa45fc5d3237922f637a919c916b1d548d248b38e9e416a455c04b22fd228e2e9917482cb088c0b248a185ca464244bc74d2295225633f90d6911710fc261487b874a423a2f9c5d30be5074e01d81d283ab00ec0ea41d1807607421f3c03d07cd0f8e01e83e287cb00f41f240bd806e02f205cc037017102ee01b80ba817f00dc05f4137809604da09cc04b027104d60258134825700e409540d58092035206cc04901b1035e02480d683cf01340f341e9809a07a20f2c04d03c907b602681ec825b00e409643e9807a0fa20f5c04d03d504a601c81288813013c204440b809e102a203c04f080d1dee3a5877a8beb174c2fa41c391aa070a433c8d510cd21d647088968f5722ac3d5485591562152409c8ab1025201e45588068f8f22ac3e3485391562282411c8ab10451f4e45587d2909b23044294811918220423f3c8c10fcd1f6e46087da905721344154819909a2062431c89510f5191e45a864690c322d4459484b9192231a413c8c9104d135e42584d6889f212c227485990962162428c84b1145211642588609087222c42148259116209240ac88b1029202644588088f53233c3d4480d919e21423f8c8cf0fe11e9e46687a68fff233442247bf919a2032378c8bf0de11ef645e86f089af21d426b444f90c6113a0e1c7ff038501ce3df80728f6f1ef403947b58f6e01ca3d6c7b500e500663d680188f571eac00c47a98f520062420c841109a23ac3bf488591c623544428566a22f1d2c88b43498e9e0d221a8c74f06a10d3e3a7834e8ec31d243b047698e921da23b3c7490ecd41363a4904c8eff1d2c3bf45638e9a158a2b3c74d0acd157e3a6855e8ac31d342b045658e9a15928dcc057237146de02891b6a31f1d4c8c7513d80a244f2890c67f2241459611c9164a21b1d44886512d8ea644b2894c753225142d602990b4a183015c86050f58d2243d285cc755217142163a9908483fb01540fe441580ae105220cc0570831104e02b84128823015c208441780ae105a3c7c7530f1d1e363a9878c8f231d4c3c8478b8ea61e2a3c9c7530f2541063a990408aeb1d542ba45738eaa15ca1b1c75706c515e63aa85788ae31d542b845778eaa15da3b7c7510edd038602880e0827f014c09f40df80a2037a06dc05101b5037602880dc819f00fc06741dd808607721adc75706b50d763ab835c86bf1d5c1af43618eae0d8241dc74910751dce3a887728ee31d443b8476d8ea21db23b5c7510ed546ee02891ba96ff1d245bf50498eaa41228c1c66d230546663399198a10f1e6484351cd906a0cd28e5c25504a232923d3c7a70031472606d80ad238f02bc32e51c59f023de43958f50a38710541ee86fea3833ac47e485c91f9d46fe0da81af014a033a8dec68b0be946ee07f91b6a3730f6c20951b7815e0372866c1fb219946d6312873e96ff1d343a58b7ea367015c29751b1889212ac25051af8aa61d0a5b0c59f0b3a2d82832d0650bc146b638c85490e8546ae26c84fea353167c2cc8b66a34f10d421d83dea34b136c37f51a39cf635c417a8ea29b6336dc67284971b6146860298055065145262a8873e8f671d243d948d3a292234a46fc74911bd467e0a690c6a33b14543a147638e921d8a8cdcf0d1b420bd47c447658e921d9282dc23320b54336310871723190a360ef82b30519237e3b190cd11bd21c645a88709073168c3bb47b38f6620e28ccc03f00860b2411c8274a32f195436a5195885646068c08072a32701cc8c080bea323)) (q (ReplayFast.packedGroup 6 0xd3a9e9c0e521894f463e680d4a6734ce43fb53cf828a04da9e6c8550fd14f2e2ca84cf0ac14f268bc80b8a78f10e4082847d09954f160a991ffa3fe0afa9e1c10509854f0622086cb277f042c264488182fa05e401a48378d0a1c2487341f3809607cc67945ff866a22042a245238c92193c15641f397460134685804f1a4a148c2ff85fb106e34bc18a81f326064efa41bc04d1a160c3468b804f1a4a148c2fd8d390bd60174030805f0e56185c42888370669148e0268d0b009e34940298ba3063a0c54291804f1a4a435c0268d0b1746470c0478437277f179c9da93bd8cf217829ddc2f519cd4ee608484c290ff215443f452b87ba1042291c5230a561bfa97bc31d25ed4ede85a92f6a76b07140ee52c3899e4b0a1adc2e50e4a0c8a175c2eb048e0d6a9d9c5e90442178257fc4b309622bfa9d8ccb91e16094c7aa53af878e1b341e153ad81f6482a9d5c6c50d76197287fc6fd21fd4ea632d82470492233a9b1c4cf0acd230e9b188c2a74f114c2b853a58e22133c36c53a38ace222447490f4a74319a49ced22b0eed48d6267939c8db315fc91a46d78db2192436b48cd8ba623329cfc159027d4e762bf90cf8ec2433c8bf539b8f321e329ccc70d0afe14ec903c761240e1cb29cbc5f30e5a0fe49cac5390a594e4e2d48792a4231a1c2e9860d242121d643a88d0a723236443086a8a1ff15e422c90fe90731c4441c538f8f5e1d8a9c6c71b25054e2e33c8276a713112424e52838eae4a0a9c3c8e510961cb240fc0ef057e02e48bc881ea70b0b941ad53838c321a5c36747bd8c8e1ef29c0c40521ea169c473887109394dfe2bf917f1112236c3b3537d8d0a198c25986a8a6f708bc1a453798c160acc35553778c16474a9bac7250dfd4dce1f683dea6e31c5c35152c5a58a23929b7c58d07ee474c281850108864db626c855491931a142cc88c90eed4dae33b848909221784082862d0c5602429b4c8610d554d9e27d93658dea1d129b1d04b0eed4d8638283690ec54d7e8778776a6bb17b481d535b8966160c2e5535982da0d429abc3f70a014d562709246a6a7132431084168e6f047c09087370dfd4d4617a81d0a69f048408f86fea69b1a7c155449382ba147409f448b821e04aa243c4930c9a122a23bc48708ee19729a5c2eb048e0d829a4c12b268f0cc49a2c8350fbd4d0e20e83d102524c541f153418bda079a99fc02b019e076499ec6790bc54cee00280baa6731f8c09a5337806e03c43d6533581da00dc025810f0f751af6327865b091d1ace35e86b30cb91fb642287eca667013c0258e26a6631a743c9532f8b9240d2996c3e3265721643e553298c664c9e0458554a64b042c2655323810a1552990c10509914c7e98284caa63b04d400981e4a63716f42dc9030a49716249255319886e105a8f0c45323c14c5e3248653091d4c5642c87e0a627059c2aa53118d4e40f2987c08f010e1322986c73d0c6543ce33090f2a617108c3dc53098e4a1a7c0fd8602a60f193432d8272a60b11cc241865c864f082c01d804b028e431218fc3270dee0c7a981c4e90dfd4c0607c92c6a5ff092c0ee412382461bfa97ec10f02514bee037806b00e2074440487df0f9204ac00680b8a5e301bc035800f00264bc297cc30f060a1bfa97bc3150dfd4bd640487c8a5e720143e280b8a5e302e4977d29902514bb60888128a5d7149c20852e98fca4b9e3ec8128a5cb003405d52e3821e4b8609487d70fc622aa400c7bf10014b7e40487dea5ab025496a52dda2f21f3a96dc71f0f194b5606b92d50f9d4b66516859f14754b5e0898173026e1f9c3f952d5a2f202ea969c7ef0f814b4605180f901b91de63a792d10c8e20f44738778a5a31b9437692cfa1ce4b368308348a1e743cc3b052cb8e360c8292fc57f0b32497a964c0f501d62e62880c04522012e2601c803717114b1e05180cea58b212c39752458b464912961c70d0a76165428752c19f9a3f042e08eaa8dd31ba41a452bf822604d295ec20304023bd295dc0e901ce3a4295cc09d01ad4ade07a80eb19ed4ad6387911321f2228a959c6fd0a610a3e119828ea1af10c486b52b183820742957c75705ca41ba956c23d06bd4aae8718766a5530fe425152a781f6037a952c12b0fb21f92951c6930efd0be641382f8a5430b94191529f841a431294ec7010ec94a6e172838706b94a663e387dca52b431494a52978e121dea94ac87f0a894a4e0fd8328a523047409f528f8dce18f42af528d91d2236c945c77d0ef618d4944c6db0ec12ca659884ab16514a1e39083950f194a1632a8362a5070b9437f528185ca0e1c1ad527f870e0cf41ba83c6a4930da4459437386e6492293ec721210949ee38588baa4f30b9c0fe5277867a46b293ac23904ed49ce07680bea4cb199c9325271867a1d0a1cbc6a1072e1e4a587cb0f09562c4a937d0790ac549b638291d6a4d71c8c37f52618e0a19a493052698e2a1e3a927c6a1249d499e3348760a0a31c1482890f6a4cb19a456852638e46180a930c36d0ed1497e449877aa2231a548885241a3f6490292ec7050ec9496e066867f04720b1c13b5137a26e06e292cc70123ad495e32d8276a4ab136427e525387da13ea928c71f0f25493e1c88792a49b19e42f4524b88a648da924c23d06b5491e22985890aed21ce117834e897710b410988730975) (ReplayFast.packedGroup 6 0x43840fe54fd83ba178aa7dc5e92766077290bc839099e168c90b88e2a9f3229445646d58ce61b52146c6970da60a348c653798d3e0aac9bc8602a9ef47ec07080ad06c1073612081f5039915d6a7a88810ae615d42728459006953d627184570ae153ce22980cd0cfe1242a73d2c5106d4f563a793d4a50f4a1c32a94e6a29b1a7c98481fb0c164532a71c8d10c7e538a9c2c23d270953c611c86730cb953be821946f2611206640c88dca45748ac87354eda6c2453c924537b85be0d9c9bd532b844a4caa2ffc1550bfd045626a8114a63f041498f486588962192827c74b209d53a632b94e890fb053c43e5429883a50a297ac20125e94dfe2cb937ea69305349a452118e2648428e1c05723851516210854487d310941f454d582aa5352a4bc709292d4cd60a29334a7031a449c0532988864ca2a6dc71f29b51afe11286bea98b0534a62517180a645c2a02c14d2809507e075941ea80f0524a0353e184024f829f7c0fd27dd53ae0a58128a5ab039496a5341840e4d029a8c20b26a14c36113930ca4e31c6c93841c38bae070a9e8c16728754b1e07c92c68617055c18552b184024ac2466c68d11994e0e3369382a5d710cc97552bb81d64aea95bc0f7256d47ce38791f2a4cb1984932525b86f6496a45fc70f117d4cc60a188aa91471c3c45148a18e36228240ec0e905824f4440e41f3809207ca921c71d266119ee33d9242a37310cc8dc50c188624302827c5d3209e444aa74c12301660602a73c39527090bb687e82ed02ee0d828aec70d1175416e066845320b6124432e817902fa0fbc8ae437f86fe1dc2a72d15311ba1d92896c7152259538e83e8348a9c3114c2c48574a9bf18d431d92cea9bb18943d19186a9b71a7499885270c1145a6111916890ff08740ee454582920f4428583e510fe1512a6cc42b01ee1eb2a6bc433082d4cae8b3863287d303c423283e9265602fa278c4f10dfd53563958334a9a7012c0a487b8a9a3081c0e9c1c103a51afe35f826505b5533e0388069265a02fa06cc01101b1471e12282a5238d533607f91e8a99704440a78128a99305543dc400b807a21343dc800b07c5531e07e920aa5f742ec85b52f1a5e24beaa62c2f502594d4e28b93530aa9530e14293eaa983192432a8272a97f208c3fe54bd82ce042488054bb81fe036a092c105024941fe112907ea97302cc058865ca96f042c11286cb05b552d608484caa96719c432e517182b245c28c7c71f231d44b63cb912ca963502481fc0fd207d11ae224846aa95f43c435654ad8dea1d0a45ec52f0e3222f429654ab8866104a991c7cd0fc6035c0068134855f022499142a9855e195415454a98ba61a0c45254a78c364c22291c239058e148c13b54a591d61df2a51c2e5070e0dcaa4dc2e5070e526a8fec2e523f9418e89790630ba1528607d91e8a93f13842d48570a93b0f04369549b867a0c8aa4cc66126c1525e380939c9a5b34b480e84972015525634b8600a9271fbc3eb53e3821e4f8aa48c14325f9523e85a85210dfd5236293813ea9171e6c8c754898cda178a092c47d019d048e0928122a90f119ca42c0952909417633b905ca90b039405d54838cee178aa31c3d128c552060e081e4a8ff00f421290c4a8fb10d4048541f813a507aa17c145285d51ee35284c0a8f303fc06e54778e6a4d3aa3ac7df04f720d419b427184e2193c13d537582ce505a973c02f03fa0ba49ba487d8a8a4b9c43e54738bf610dc2095471a77a0772a37c43708214ce699c81b8803b008c00e843922e151b6a22812aa8d703ec06e546988fa130aa33c0f108ca02eaa32c0970175518e20f8406a8c3089c048545f8b0e517626d8576a8b748040b95459828e084ca2bc135066a515641a87eaa7c7050c97493e2a8a7025407280d6a8a3189433686d0a89f161c2d6544da69e04faa25c10f288d51260dc9135a26a0cd2a23c129288b1f643fc81b8a8870c4c18d86fea88310d4208430b823204fa180c30b06021bfaa1fc7210f1d50f626d8572927324f449c8090a87710fc2aa530b809e4c2aa1ac0ef286950e600e8023012150de00d8021012150d60a6820f04aa4f261798335269220bc00693c8a8674d140964015802a0034234932d017550c623480baa85f012c89b542da69e4ff29dcc43f277150ae21f8517082150a602783d12429509e0a592ec8153029c054865ca84b146ca0d5423851603529dac215276950863fd81b8a83f125c06b541d8116023c09f85550e364d3a3ddc0390f75506e0ae9290a833136429b5417807e040404852c789064b1aa0ac43f0995504e96b817300ce1fd43e380baa82310741e88407281f0f8ca06c80d10b9502e3808762a8130a5414f865ca80f142c09b4473820a11cc05480cea5eb02f497a92b0a80b044417a812aa807022c04685fb0c6550061028330a7ff10dc2fd91b8a7fb057428d813ea7f71edc9fcc83506614fde01d8149009610bc94f45218a42048409f53f5871e16ca9f9c20103820752378c4d90a9213fa2b2c14325c5045608981150de215929f8c4c9098619c424852278862489a83fc10b20fd4fbe14b81fd27db00ac06d53eb813a03529f4c5ed152d4f9e179814d02554f960a193e3821e04d29f0c2f725614f7e3ee8128a7b303e49ec53dd81da4f6e04b80b8a7b3028c06d53d7a7921fe29eac647107a))) (q (q (ReplayFast.packedGroup 6 0x1ba2b25c2332a95522e1c5948aa54b043c0a192a4ac93201c41956478d0a1df2b22c33110625082b21c70b0cc2183490356418cc254f443a8760ac7f10fc9df5217889a485ab1eca39056a288a962c709258a41e2832c2d50c4a1b5a34cc6990e2a4192a8fc23b2a3d58ee38c8744ac730fb4ac1563786f60b5488f563589f6066c27f51cf8cce15f437386db239e4642a89c79f23c94a362be90eb251a1dec44486e72b8d455e1c7959ca0cb19b43129451236a419436791570e81497ea5c9512a4374a64a484893912643dc92f877d11121b6c31a921aac670474b18c0ab030158be24b8e30ac5b155c28285b4ac5711f42815629871e50faa30c44128c1485e3489216ac4f1a1490b56258cc657eab11c59d2c431c44897561f8426054489b48d3896219842e588d30ec158763848776ac370df433d479d8cde1e743b550598cde4162b0cc6e10ec14c763f388112639585e04a80d4ac2b478491290b123e1584e29d922286ef1eac3fa817085db19fc11e8377112a03341fb81d905da1242b08c4cf0b4245fab07c8910b955836430883cac1742f40965609821e1eeab03c44b0c8d53beabb94ee87df19dc1f754d584265352a61c0e929854e962cc93a4a5270e3494945f78e1e17da986c443261909ce1638272ac0b112c2be846eac0718648e9467d8c9e0ac21bfc67d06fd556e38e955a95df0d9c57744b581e612d2b00c4b7226d57fe8818896aaa719d4aa9558baa361d542c4958a88d712ac23555fd911e172aafdc68709621aa2afcc6830d5157de04e92d6abeb2a6c3068aa0abe708cc1a451278cc6449aaf8c6eb2321439625890e4abdf12cc33186acabdb164cae555eb8d0a1aa2af4c0ed226d579e3318ad4aa1f1a44a8750758b3e41d29c4c4ab27112d9e2248b66959f15fc2c18acea9e70fdca7954bfa97e06e2af2d1d307ee182c91784faabc7161ca1e554d8cce5532af0c4d70031577e0b69048abbb194c24855db8e9e1a4c1198646aa5f0524a9755d98dd61574aebc74f045e19943234b0d89662c32aeac59f222d574e0799136aba310ec28055cf887213eaae6c22f156909ce11c8272ab9714ec2e555c984721a6c16482aaab8f16648c855c58c1a233282ac59f20a9570e2cf84b10b95570634885a50efd2c0e3498b02ab7f096c132865c96071a4458146058d2e1812311c6230e461a5c2068600ab7b0cac15983cca457537c91555bb8d2e1c8c30c8600ab3f1a5cacf558bab16416aadcd50b0c1156de3308760ab6b088c85655b3810a0b6a17cc2f911ad56c63ca876ea46311243549231093907de12081f6ab5f16a4921559f8cda567aad6c2330ce156ae3a7822f2a1f1124a8755a98c1a17caad3c6910eed41e6384912e907341e441c48a9859e22a2ad2c2df0e124b3e1c1869304664b3a2b0d0790ac1568e33787a10ee1568606882b0a93f4e4c329949eab3f186436846718d2a112445244e38d361d5433884e2aa971134aa5559d8e42566e2d6878eab330b3c154523985ca0dd491c4acd959a04e2acbc65504ed56562c493a6ab2719b42f041f583ea0c82ac8c6fd2a4e115c2bc558f8cd2525aac6c17d08b215e2ab9c1f52a09459616a867322ca08e4ab955298ba654a2ac5c655223d17de34585f6ab1347f417581fcab0f05fcac2c37525354e2e11c86a1058e0ab4968938aab071624a7954e586d25392949c239058e4a4aac0c1112691540e0d781b5014a0602a7ec1dd29fa540a9f7c21727dd55fe96881aaaafb041cabdc21705b555e6390838f291555de2d49516aaeb072437f552785ce549aab9d2d104ed44a6a4f8653225155c67e78fd90e563e22ab7c71f0dfd55b62b881950af155ae27085a90af14e4e38f9392aad3199ca7655678d26439aab2d04b106d42663aa869b2131558e21d852ca9cb5394459448f832a064424754f18d3653c2ab0c1a1186d54ce3a986a1213144a62d4912889c7114c92384e309ca54cc32e553b821e050ca9d555f83ba0b9c194555daa3a1242aadc69d0c0154bea978136aab3164c921555790c22242aaac6750bd1554e02280430bd14de6229848ea4f7186498448dd8ba649ea415c82b11b9073617381cd03ea071c329950483ef07dc9bc5551885a1ee238bc7170c01553e37b8744a907182ca41554d8892191aaa5c6950c8d55263059308aa8f015402b860884eb196c13a554583ca204c3f450ff8d0643faaa1c08f03f95506225846eaa7f07140fe553d8d06183438585f48bcb19e42f244b5896a03b4356863d08dd54ee9528134aa73044409555378c1a1c2c39755358cee1792a99c245048200d2a98c4ad08d50a36392828c8d7b033435e911eaa5f1eac3f4552d8ba61a34323552b89c21bfaa94c68d11490fbe01983ef29f5549e1748034aa4b1c9430355238d3a1c743015521a3d20ac2a8fc1d904e55476326865b04f1546e021803f04e154660c0811b0369545e3508399208154560188180aa27048c0c055118206033aa87c66b0c8d4ea61ec845aa24f1a1c89350ff8c1a1aaa242c24306bd0d869d490ff06c111d623a84850cb954360da8103237d47f61c991fcaa17015c2078034aa1308640fe5507a3d20aa29a6c15d027d4a4e0fd934c9f271c949494e0d9f4a38342868f92aa0b0aac89e82b0aa0718cc2f15501a76618cc2f054fda9f6023c21e94fca9ff) (ReplayFast.packedGroup 6 0x17da410c9e10b4a26ba2fbc5a1139507e60fc80910b26545c2fb89388bfb48bc27f45f78b3e243a15fc2c72a3509be330911483f3164ca8b81f91271099e02a80510cb6194c15841f983f224542d3891283f3015c02985930e4e14dc27080619226169448c405983f219dc02c405f81fa55ea02cc1f90cda0124677933300b238b407f90b280b3016471e826704dd0166030805f190a01640fc804919de01346fb821b0bb2176c7118df108ca251c1298e0301fa0b6a137c06100be32140fc8955133e11942338e231c6e177c2798df11c66095c2e48e190342378a030c67903f1017e02c804927b233ba02cc05f00b2321202fc05f04960124677804d1bee0a5c8e38e0280b3017c1258059009233bc2fe81f880bf01640fc804919de017c64280f9014609bc2fb80ce80bf0124677804d1bee0a5c701827d000a017c40f4059809a37dc0248cef052e380c13e800500be38644918059103e321202cc2bf1bc601346fb804919de0a5c701892304fa07e402c805b00ba01842fb930104da065c6f88d4f05ee20822fbc04d1bee07eca8b81f9009e19fc4ae85f712a10afe0268df7009233bc14b8e03057e248e0fc804919de092c12a8c850cee4c0215fc04919de01346fb82971c0609f402d805d00be0afa2fed2c7035206747168e370b8e378a0fcc04919de01346fb9333178217f407e80ff1c5a07e415082a50cba4ffc71e86d304ce248a0fcc04919de17f40438089009a37dc9998bc103f2012491f8cee83f307e40fe90ab015e03828e3d3b504a637c22fec04919de01346fb9333178217f48e3426784ce1a9c70151c781b600b401580ad015e42acaa184128bfb0124677804d1bee2f048e380dc84cf01346fb804919de2f0499985fd0d4a01346fb804919de0a5c10b80fd05b6099c70883bd1c7d099e1348c85009233bc125800500b6017c979804d1bee4ccc0048bc10bfa092c13382651c3237c417881d08bfb0a5c9f785fd207d4d4601b804927a54b7e9a892df28095bbe075947eaddb085c1d4831eadd713ac37f56e98536036a203c3d1080d5516aa28134ad5f45e43ec96af01755b9e07694272dcb4a64a3256e3883e4312b70c42321895af607e96bcadbf04443dd56dd844e4402b6dc0a3015606cab6cc57f15755b5e36384c8adab089c856560985e604b2a64c1432c111f5640a87d4962b1084a64476986d61da2583c2f715732c1c58a836b15715b4e345939cada3056494856cfa5ba02e2b66cacf15a94ce60a2811326712bbe3f18aee903b0a1c40e56cb82c650eab64ca99150e101453d4813902620cab63c11927f95b1612996c3812e03bc05c56c1918a1cb2a62c7f90fb25312b5fc09501715af614d920a8257044409556bb81ca585a095c14b025552fe07982bfa97e0afab5cc6ab21e259ba5a5c0e7164b0354585c7cd15df1fdc0dc4ac5958a2d2c5778b24958b2b141b6836b16155ade10d81fcad6b199c2c18766ad670bd49a456b18b0e16c2b57c00d29d53c2617982f51e115ab621f84c8ad5703b4b54c14b037145ae21f916aa20f198488345f7a28243e42fb56a79dce409c2e09038ad4b3b9c81885c9204d5a8e7b98f1504a633420fcc03303f2104ab50c4d9255d5a7e2e385c520411cfe2a4873ea0df549c837569d9182226c4665245899e4912b4dc6670e0218349c891d48c6318bc3188090a01f408c6988497201d5a66695849b2011590e3809642ad2f40ac80b84971a6d4e9e27093a6ad2b1c7c270968ca25b01dc03d912d0aaa1c7c26c968cabfb165c255879f8afe57f43b5d1030f5e464437096748ceb19d43cf876aad2711249c0561d8d225872b48c69d0e3a551ab47cee90bda3b32310c6210e2d5a260a68337105e1f644018b498256004c0ea436196925a241b0568d80a6015c29b4a05937e26f401a436186c2167c53c43618b2628145018360a3df47bc06b4b49ad122d242cf8b30ad171c9c17386fead13296c1c58a5b2d1205fc9c9568994f2166c54248b58e3622d2b43c4eb25f155ae0a492d6a8fb015ca3e436182fe0dd41b05393aad6194c9c955a183be5682b42c15b25215a0e3a6937f0dd6552ab40c58d036959fe334911c81b301cc3dc88450fa20364204567d86d608bc1c1967b8d26237a827c68b045e19ac8275679a2361bac8bf567784460b6ab3ac58123a95036a06840aaa83087416d5113a22643e445f50db8e26436a3bfc70f0efd4b363aa85730aee115c22c85b32a4e1c8437f47b38f660d3a873c6670b02550246fc8df21ce1b8c96650e7a1ce1b6c46f5673a2b207f2b38c79523c959be3308762acdb182430183db28dd59ae39087530c9e08e412285350dfe53ec1f89526acd31984a76515184724542b33c3f10a01436e34690daaccb164c9ce552b84360c7a8a8c6a122a1538e3aa952aa9bf0e3415591e702760cec18f48418dde1b9c1c1884122bd48aea6f922b29c61d8a410c209057e208440287b9001207429acc23326b1598eabc8aa0acc343c4afd555d8cfe5572b2fc105212945863869160ab5b1d3cad64489acbe12229cbc70b272d597e0d4848cacbb1b3c368965b8216130ab2cc65b0911595e1c79242acab182c1fc955aaca7167c529565194be0e0c51c53f98b322cba3f5d3f90fd5593e1d186d69047208c15f564d8b3e29ea374c3830ef918fe3be877b0c7e)) (q (ReplayFast.packedGroup 6 0x182c484401b91fa26bcaa9807f0086011400d89c512be26f438286670d1212cc8eb830711b22524430827f0d510c1e03f801b12be26bc4de86892aa6271433388fd0e0a1d2403e808308ba131401f80450102092c116836d056a0b6c6558f5d180611a4230910e8037006c03f89af12d21a1c47e955312da12b40fc893f0cce1d24224807d010611742628043107623642c1886910c211bc356824d04a62fcc323427f8c16179200dc9212aa6006c49840418cc60a1c14491270ce222b200dc4ad0cc601f404189af08ba131447e8041008601143a4870500361d8c3b0827f08d23c3c17b8daa84ff010401f804318ee0bdc650401b895a198c34a844900fa020c4d7845d098a09d400d807f01b623f400f808111b2234443888610d5a1aa43058307093e2e741fc86712ab609fc0fe8d04860f12b4331804100860a1c14082850ce22fe461c8baf17e60c1c17a8c1484eb23f44d795530bee01fc03e808312de283450189cb0d121c1433084c9096209d44d591d711b2218435682b503f2256a13ad5530bee2834330807f12de1a2401f8043008a121c2bd95b711b2218435682b3056a256c33f827492ef1c14adb49718e2a4e6a4b1c721072a46124a8c721071e1e324a7cf571962095c77d45f7aaa617dc498494d85be4b3a484c043008a54d2246c3690de109d613a848c8f3f0dec16d46f1870625fa2fbc6f1121216342fb46f18de21e7c46c897d23ad1e7e49084b3008a010c34286610f3d1bc649086850bee15ec4a896230966198403f8041008a1bc44b189770e0a56dc46c88d110c241f4356894f056a2634a51894c92a312cc3308043008a239c3cfc86113b21aa22fbc9210d4a1d643ba807d0106254422e84cb0bee1e942c184b3204d17de4a88041008a140c29c89210de2140426d85f712e258843cf89ce92e323a43d8935a92a301040228951136a1bc4280899509b6265c9d2870512e1254649086a500fa00fc022808312a124864d78920930f1c442ce939c8c431a5c3104981a0ba26724bfc2332cf5237e1b588de92fb1c04382898092f31c442ce877692a70dd49404945930e528c4a2494f870649224a1d12f1283438cadb45fd8c1657aa2facd711b6e17246de42bf91ce2184af5424f8d0a1aaa0fcc043008a493203fc991057e17f4022824f00821bc44ee871100fe239c430889d0086282c2f385e90c361a1430586490c9e197c4fd86ab1c4622fa03fc08100fe01f404181f9049e17f48a0877713f61a1486689fe857f093c02280410de217d44f88661129e250c26d85010af61d843b3870506ca0afc4a049438bea27c43308045049e010437885f5129e250c3b187670e0a15fc4bc494386ca47f415f91731285253e040807f00fa020c0fc85fd11b22344430904b2282253c4a986852c42591c4a68381047245324a9c24f219a4a4c4a9494f8bfa253c4e991992c4227d22fac24f008a0104378808100fe01f404181f90bfa37c42fa914113a643d44dc45f5808a093c02086f11be219a42fe804311ce238c44e88610f5e20ec4bb897d0e221a2c2f391830bd2182c4bf86490c9e17d43558e2383be0acc1c682aa9be3529c1274a0b808a460c4ff49f1849e010c02291830bd219e44a949e1809653224c8d513049d20863428661273917de3ba85f71041256602591ec92af1b9c897424f93c226442fe87750e9601f401f8043008a020c4ac89a32aa617a44d787a50cbe19e454f84cb049e255a4acc5fd0e1227844c8877500fa00fc02180450106554c2f489af0f4a26d432f8679099615ec4ac89a7128a267438092670d0a43cc46b88d10566212c82596a30e5a16f483c49598e9600fc021804512b227c44ff824f8d0a12cc6688f151fea31543548461049e53e24f8c70900820114380925911ae2344425911b0e5a458429c84ff099a136c26c95c7139d25664ac895324b21a144f5c4b32721279e2cc90789383011402185e6930b167cb0e49178b3e1a449ce45fd8086245c2fe905d135517f6aa98917130a282c506870113c227044f8844b0b0259d446b88d11096446c2fe49e1808601144ecc60b0bcd17f648b898514161c0403f807d00820114040808303f2157c26686e70bf9270648b89af140626145058a0d0e0201fc03e80810106136c4e095b711b61ec40fc8df09383136c02080450af614024dac07f00820114041850326da14024d7c043008a19b42f44985808201148c48917008a010437889e113e226144c889ab23c6222446d955324da28324c8c04320b924a612a8ef6922f421c03f8041008601140418e9b125213642aa85030af6245c4ec89c113d6584444388610bce17a4305865f0cda57ec54f49179c4624c449484d91d36010c48b89af136a16548c9905d1321245e74d89171c4624c474d8929099a1364020804500fe421c04185550a0615ec38080430bce17a4305865f0cda1d84867966113cd24a674d8e231262421c020804509fe140429c8929121e1c0448b92230b1a242274dd0870082011474d807f010655dc2aa4e9b89b613fa71ec6610ecd388e843807f008201140418795210a1bd438f855509fd37de1dc81b28f3f12cc3cf4df18966462a4cfce7305ee3a6a4aec6fd0a01255637a8500922f165c48b49518992121a4a3c7012731248e04a80e52d9e585a410c9cf0b4e26d22fbc8210b46) (q (ReplayFast.packedGroup 6 0x198c25995f8a51f109c1f24b1b8b2a2c6a4a0c9412c454a2e0a281b8a513574427e513b822605141a3913b037148de12993dca19b03b499c4b7382225aca4bfc97f28412dbe08793e696db00dc07790c4960703c4a3249af8e1216643bb434986d20d2225dc0f50e621cb44d784ba907f1a1c25892368f3b519c232932c8eff044c0b9477d8b320de43bd877d11124a3a06ac203263a1f4406a800d001e55123b8c38325450de62cc88e90efa1a442cc88e92c8e1dc41bc8a788ee323a446d85990afe4a2a1bcc59911d2445c3b883790b3223a43bf8b6d219a4a7a3b8c3790b3223a494b87710efa1a445b947718b3223a494b88db0afe2dba1bcc7a10b3223a441f9297160619bc3b883650c7e445c3ce837916652c0e2c7859911d24a5c581857b11b62dbe88b877b0efa1b6c31a876116e52c0e2bd859911d2591c46d9289222e1dec3be86db0c6a1d845818b6ea5131664474877d0af623a446d85990c6a4aac944877aa5571664474877f0d222db2581d0cd16054a7e581877c8eff1a2c3bf528d82aa4fea91ec593247a595c2cb8a76a4f353fc18f526d842a54fa933c0a9019d492622084caa47b165c2cc8a7ea46f172caab86a8a46b1d34b035231819a547491b522fa71a43cc94051ed837a06ec31851e78cc24aacb1147438e2a1d0a262c1050989478e6438cd70a1633228e3c4390989470e01b803d0892198c256846ca1f3233487c90f4a37f040c16d51bd8e7a0f328ccc1471b7a515484d518b822605c28c0c0ef04064604b615189a7c20bdc40387dd09154616101916b85e64d22437c713080a1a342d0844d099e21bc24e401b803645aa8c1c01b2cd518c600d8630a2f7006ca3e506f803641ba8bbc01b259945ce00d94de8d33006c34c42ed80360bb28b8c01b2b7145a600d9526a2cf006cac844e38036138a8aac01b2a15454600d950c8aeb006c2ba5115803645c2887c01b22d143f600d932aa0b7006c82d50478036411a440c01b110141fe00d907ea1e7006c91e50ab80364daa84ec01b23cd425e00d91bea127006c8bd5081803645da0b2c01b02c93fc600d91669f47006c87e4535803614d2467c01b119d3cc600d909c9e1f006c8494035803600d2048c01b0121328612a825119413bde65d82531e19116e059845a9d371d4cab74e2d855e5052713c6a10d3a07f2711d27d2ce537c600d843f22a936f60a381349b57165491a44b58cc612d24e0c04f1381347607696ae962b013c58a4d0f8b324a32683c74d2c9534163cd927c8107013c04142798afa09e261cc0492ddd1da63348768982b194cb3648418d262102601c7012c81122e0a1848a97f304449f34407883a101a5f9c0fd2dd1017e14b805e975f0804a404a0f872245424dcc4d9137101660258058941b16a4b4a4a0b871a0b2c0f882a8940f0e449c54a038cee562a08ac74d022927fe3a4954c93f71d2ca8749f58e0a53924f8c74d2a95277638494e693b311049a949d3807a50a236cc5990db1273e331953093971624a7940438036110c1129176800b119400587c5017600140088042938b17ec8e149c181ea5b8a4dec4650d290d263d7905f05be4d8431d8348818f006c1fb84df0a6a43f40638490936b1c8caa3493d89b2152427e46758cea24f24cbc5b323c126560878143268519d648989bd0b3e19d44cb8583132a16cc48087052446475c29c88d1136a412c4c2892c937b265c4858453224519d64de89350cea24b24dac05700a613844da49bd92261c2402a8053130a239442589351202484c8338703137a14e4398832b07420c7a4dec59f132e015c0288053138234b44de85b29383015c029853b122a26f627087270a6526e602b80530a9226d638c8532935f054c0a887309347142c69649978b62268c4cb49ab9c4e125c71649a3934601844898995134f24642bf8934934701844898995123215f4b0d890a933b170c76b49978b6227cc4e68597132a15f42bf89ad2c36283a4cac05700a2403a4c8d1e3237a23024c6c3130dfd26060e092de92ff0a0c101931c92fb29442c18a5e92df056c29092f892db0954b61496980364202056d1bb01be037426484c3015a1a6ca59495f8b3e165c54a495b80365182041c423010525260a694c5216d251665a8cdf0e56335a49fc14d05ea0cc2498c3d1083a0f92490c0ed01ea334219fc33f2595243eace85ae92131c6c3a248fd880a4b0a44dc089010e18ca2f9c70d0d0e101430685f31136127239fc31f24f20c8a34ac0ed28c917de212842d1fe11796343886110e212b4918449f850e0a1479843079a1e341c1418d1c84ff1c6439f42798966478c2ca911b111a572a13ac42707c507e60a481471f45020e01d929e8103052409b407f8036042c83f91690e8101f600d8053212d011601b80ed285d010e01e8465084a485201fc6490caa09e200fc0431a71006e4e0801b04ea00fc8ac89af003e011404080830c6607e44b8864929f5010e7f7828b1e8900fe1c782748037006c4d780431302243c03e8083135e09d42648799003623f4aa9803f008a0c1c50389a30e0a1984243807f04fd0c1e0218045093e2764183449f8036554c021866120ba269a183c90f003623f4aa98307134e57ec45787af107652644a2430791fa1c0c487807d010626bc2649553007e0114243893104ff15ecb30876080ff) (ReplayFast.packedGroup 6 0x1bccb468c950ea61d444c0890907822ef41d683bf17921e943948c2d0b7a2eac2a48bcc97571ca43ab8c111d822eac5d983470a3a3b0c5d64c118eae304460c83470a3a304c761c49514a53b061798bf9029a1f7c41a833703fe06f40484c2d980e306c5e78bb505e6083c5fc814d28e92f2637d890913021bcc66183c1177a0efc1d686510c961b4c5e4810119420c825e4c3650eaa1d4c32c864b0eae1d4413b8ac525e60dbe5ca8c0718362f3c5da8c3b04aa0bcc0a6836e921326045d48c95036e14a41e08cc3177a0efc37d86f306421d4c328864b0ea22f2436987a50a9224225e4c1bd19412ef63a986f30ca2192c3a88bbd0da61e941df854d0e89260664a8c5f03362f2466186f90de65a347608c9518be067c5e48cc30df21bccb4687550ea61d5c3a88c2d020e424c0488ac5043a085c9798f1d172a306c5e78bb517fa095c4c04ec1837a35be19c809097931be437994810862558a5dec6f90de6110c21b852c975332545de8c5f1752067c5e48c2d86ca196432582770eaa1d4c3ab8751158a4bcc6324bc98de61be429b8531086a5a3437d81652102085c1924bbd8de61bec1d683bf06452ea664a8d6f17520ee461885b918592ea6282819b034206245d48bbd1792050c08781370fca1f649764d6f992a3306ab08c5f9982317a661c6f90de605640b38530998316e46324c9598a21d543a98c79a5e6257c53f4c5998b22fbc2e08c64971310945c44c4799b63ff4735809717130f443ce4529971214a45f3c31b17cd2e262948b8917d616e427a8be897cf0c4cb754b9397d616f45f3452997122e4c0d28b89188e16f477083ab0a51311e2948b8918830eac77545298a522e245c9818f06120c5c6208edf19323a1c74a8e491d4610ac0268155034e460412a8eae98830c4c08c8157216a0c2c5c485bd17ce43525c9d4c51dba16f47714b91850a09544914b8997120eb40cd931b206a170c81c4b89862604640ab90b5032e4e7c249819b075a0e34b758c79254e141427b84a71882549c62391cb282114a601c803d006e14a45c98b911712065cb63819b075a31e666d85b919b92e260ac803d006e00e464a8b8918ea10ec66084f318f133062dc8c7b198631f264ac3ad033e32546e285b91b91325628d93f497232e441d68dbe9723056408c90b5062632540cb8b9109e132560cb8cc0972714a401b803d172635bc76084f7192a069476e4ec19d8606946484d6f97260464294803d0b723ca46b78ec527fa3b02794cbeb27fa2f9a6b7cb930232055c85a831309e12e4e294803d00722e946b38d6d02ba10ec5c98d6f0b7235c46ba8cc38a364ff4a3b8554972700f401c84f31acd14a601c85bd0b8614a45c98cc31ade4234b588d70998700f401b815719862e2c64c8313291d330e0ab90b5062606945f484f11d852e4e794819702b20c4c85a803d006e066c5c984f119853ca601b80391e5114a601b8039023214a4794cf29075a31f2794c3ad033e3712294c119007242345d28d71269e14a42d94f2384c6544278fcf231e3e08441018f289e3f3c8c78f82071e9d3c8e1028213041e3c8aaa8cf2b04063d42741c20704263a0a744ce89040a3a92aa6c425012a1e72aa5d305019d4c5698a8930aa8b05748bd554384265542a9cc26310fd0dbea9c83470fbe210c1b7553f82861fac9f255359e9a3e743538facaa630bcca9d4b53953e12cc2588b52a4df1c8c29949af8b3249bc4d740d5850a03524c6c51513194f4e9e98e6ca437486c05c551d829a1eea663d51d2a4e336c2318cc6aa4f11942338ffcaa3b3fd46688469204d3fe666b84651ff1546e68984971ed1472eb4b8499092a34926d9cce7092e36ca77bc4250009253e4a791cb1ded220e2cb853b11065842a87c3e108d554361f68034a28b12c4343844d0afe12748a295b6aa1710dc860950093f7167c348866706d608bc82287670dca27ec46c54ff820659daa7cc6830c1a4e5a34cc7970d31539e11c94e58cf2197246fc22f11bd537e0bd824906be0eb40d854c98afa5212a62c5b90b863b7aa59c6692cf9520626c854709fd51f63a684b308961ab445791032be2229a00dc051003551a612f9461838e0772a2ac02901b52d260a682f5169150a6082843928d1508622096d68f9721143e5524982161b2c9245405852e40fa9ffc10f279d4fbe9a7939ea7c3022cad953d39cca170472653bb99f63a141428e9095c7072c3044add95c616642ce8adc95c72ba42ca8ae295e3094c4c04aab8b923992439caf110e62aaa9d8c5c91b754e6e07e80908e6f154c39b813ea7333a9c7d385c91f414e2e105936d85ea5a229b5c0fb01fa0f2a65bc05300aa0c7a650c0550436024258fcca1196d2c0634486870d062c0258bc5990b3a2c5a58dcb1b163d328e9d889299252094412b8cac925324a4651532fa65e40aa9adc089011e0b6a594cb29164f12cc2588b269cdf394c73286a71cdd32de7838253196d4d4e69596bb19a14cce2e085bf2041327e01e803b006e327a996c25514294cae5b18a7f0b362a2a5b1c59f0b3a29ca5aecb6316b94bce2cf859914e94b7e15191bb0cb94b36225857d0ac51d6e31c86e10eb6157a1bcc3791112571a963c38313e94b0e22b845900694aae9dd8d00a54705b4a2e43938d3e090c1c981fb22865414055c0ab0561005e00b81e8a53f))))) (q (q (q (ReplayFast.packedGroup 6 0x358c69e8c711ae6359c0a38c169887397c5588e5c987f355c4e08d54987b06f42644c2d985a40b42119008985b10b420f9018984f06f4b564c1784260012609cc1301da03d46554c13991e03c47484b07960e33dc0728c8e9823304460b8c12983312cc2588a62982f03c40758c669827324c0728cfa982303b407a80e718d930167488e971bae10b44f04bfda7ca33b25fdcc77012a2c925f6cdb90b8e370a5f4cd490b8e35325f2c151028a35025f1cbe11ef617047b64be18b8e16ec7b740f980a203e40484bdf8ea604fc5d9872121852f760738d2a97b34aec95b8d0c97af36246c385c71ac12c5e21c8b16810704b404187dc960f03b40738c688d633a5c6c68b07195d1abe22185548c6b1ac431a86ae97975a4434e8bcb00692f562e38f7297a7198438096b8962f041458b4bcd8afe40e25e5c0a9297206b25e4c1471aa12ace34f9546955f12cc56a4aad956a2acc5578aff2d362ab259bc14b166d0cde0a69433066d0b166c882c51a912f160748cfa977f18ccb488090977b107c806443180ae10c40484bb98a2e0f725d9c753027e1e149a74ba5974a36e25d8d0250b7640a25d6c0831b5d2eae6418def246e37425d4c255017d2e965838cce9743052ca224b9f81e603dc76c497f828a25fa5ccc04919d52e3e64d80ef171d2e4e07480ef18cd2e3e73e8de51936082412992f113c12e2e21189e087bb489c20883dd0a012dde12a96be96d3025490d4b37829e050c6ef4b0b9616035a58dc14502a6352a58bd43702492c1e0a5960b2d552ac602796e0939314242b249bd98fe324421489e08ea306f426591c70ea10b161628d5693671a94264427b825a27843ef861104f526062c684c0904b36d42dd8db68f87052ca22812c8ea310fc27f42c582264662160c14d268e04b2156cd7313c23792003c751000e0ab42df85c1058a209462442ad800e1d446288bb50b92171c62d84f518b9001e3a882c1055a316400387c318a2172462d84350e7605a429487ad17811f0e2df85c1189210d439d81690a521eb45df40078ea2001c60d85c1182d001e3a88981000e170416287c3035206544d947c38eaa1d4c61382f30f8526ce2e08b8f01da052c5e58111288d001e3a8814b05820ab462c8c510b92171c62d8c5d000e06a40ca8b95179e044497789bd09e630fa003c0f5029600e461882f3037251b43fd8007021e550c5e08c610e7214a24c0c751058214144c08c510b92316c28e8bc1021e052c97049818a0a052c2df85c1189214745df93ff021e4ba23a8c2c1055a31643aa875317ca2fac5c985b917d21d4407880f717162f5c0c981a503520ef45e28ba517ba2f645fc82f30fae1f8c3e185050a3a4cc45dc47c3962e2c6a3a8cbeb0ea22ee428e8b688ea31d445f287c3084a27223e1c9e109ea2e923a8c4350ea61d4458384f5174a14a45dc87ad02d22f64107821317ae2ac45f647ad8aaa14142b24529886a14741b7c15d0aa90b06156898105820b145f285b917d10b162e085bb18950b064c0836f0de61be43aa875316ba14dc0ae968d0f860ab462c82c117ca310c162852913662cdc3d68b77182e0ef46028203061a2fea5bbc7530ea2083c1098c051562314a59bc0e301e603b40738091180a2e3c5cf82cb27b126ce0a5882589ea2ec23d6c04f226d14a601c8037176206945c742c5883a13cc61e42c186de1bcc37c87550ea626045ae853702ba5a3428287c3055a31643ab85c117c612544d982c516ee1eb41608bd9029a2e9429481a7031e2f7c5ee8bc5068e4fe459b42c18ea6194432587510e760ef43d28bd70da60e9c35284f3044e2f7c5f0809128c65044232885f1716209407c82c1050e2e625bbc15d0ea61d4458387a51fe22f5c101820f17aa0c345ec4b078e721cec5f6821317b11eb624a85c10f590b163ab875101c64b2407880f701222e2c5eb821d034a06a49ec8bd3174a2f741628b068f5b107c02787ad10b6518c4e4c4f317c126ce3aa8753136616644e449818f860dbc1568c590ea61d445f58c51188a171c07a804f083e31744c083bd183605445588c61042644dc01c8037176a06945ca4ab18d921ce43d2498198a2311420f804f0df21bcc6038ab118361cec0b484f50aaa2ed429b814b1302080c1868bfc9563311420f804f041e05444c0c0f509ea13cc5da8c3f2dbe00145e7819317291f0e1b78651055a31643a9864b0ea2106c21d844313021b4c3d2854d0e761f0c5b4804f17d6314461f8c61183603d4558498186de151c4c04ab1807a587a4c0c2ad18b20dbc1de844308761f0c5b48beb18a230fc63085c7007a317460d8151042627043ee83bd18360edc27a8c312c122ed21b7c2ad0df21bcc2968b6917d631442e48c5a855b0ab44c08c9507820eb41df83b916ee316c61885c306de3172484c03d24290dbe0c4819f03360dba156c981121232545bb83c117524c4c39c8c6102ce1964328864b180e1b4c35383ad07722ac41568ba1146a07c41554ba19876192c14190e117f92ac637d86f323410ab66188c3b180e1964328864b282e02445ca827701f609545d082ad050e2ac25d4c7530ca2192c3a88551088652743d24b7792122da24c0cb771213325448489811981242664a89090312317c4c0c64b19861be4379968d0df60eb41df83c1037a0c845de90e1012124265d48cc30df2) (ReplayFast.packedGroup 6 0x104ca0c4d3ba652179a5f4d35b27c21552244c0a90f321a940d181a90742255492187930c92194c244843f2641122696881a903460edc2448d3b17d213642804be983520e8496881a317ca0dec35282af2652033c016841917d134ee35280c91aa634ec9d986329aab509ca488dd09aa7110c21f80c91a75351674e8d63084a2782193c14728fe0c9c73b4d3fa77a4ed2096d491025934ee69d8bc499d3012c6744d3ba14642bc6ef8d6699e318cc110955499db012c6aa4c438a0a16b25fec5c70d4e27048084bad975a35ea5ecc0f317b12fa60c883b717c603cc0dc87f90fb223d4a488bed0d4e20925e2cded1ad50f6603c916881530fdc05440c9978a2f62054c43b09d213cc27b87990ea602a4061837b035e0e3c06485550e3e527c29b812327521e1c8508180819302a43528799071e0dec064816907863b0c74140c1a9221f5c3ec87e30ff206e407a80e717f902a627484f30f321d4c62180c1055e1c7c0548123071e34fa096cceb025902a6274879918860abc74d871f0a0a030403a80a907b203cc98086a5278e13cc27b81af07660e845f285370f0e145c676889b07e218240e58035021a33c4a238be899db2f946a288f599da03cc0dc87f90fb234ec47a82b7164934ee006809d025234ea29bc71f248614da6a2ccf1021e044c6ad86a71aad33c65f280f318932bbc9e74c4381520f6407993010d4a4f1c21d84e909e613dc3cc80cf212e42fc507802b01260294a2e83b3074231242d685050a96145c62581ff159a33b447a8be582962f9247ac0f303722c943fc87fd056a0a1c3ec88f51886509c6a24acd828a2b340dc4ced99da1a9c6784c49a486312438f8537a18214da624d24308761a942aa808b29fa19248204a0f8ea617643c0926687b31a9405484e909e613dc3cc875307b201d406082af0e3e283c0d78123189234fea4f92830301312638f8e9b0f1214dc1eb9168941f1e6435280a907b2040c0718085278e10ec27984f70322283c6b48dfe87b34c049e3843b09e613dc0679097217e0294a2e83b307420edc5ec83d90a96312c0ff831f042a283c6fd8d3f1bd22dcc6e64a0f8f5a4ce46a943d98b5a2f8a13dcddd27c635aa054c3d9056613a427984f70d4a59c413d85dd01520dec0649307035e530450783c302d2089c6384a0f8ea61e241c587851ac215c492f40a98d4a1e6413d84e90ea617643c09267015201d41578e9b07e245a23c0c7810d3a1e1c994950b0a6d09ee1ec82b3087609ec1088209213e42bc73e8169276a0324798427b8d4a4f1c1ec82b3087613dc13d837b0192030c1c783c302d23cc4507952301b643045e282ad855a3b2c6ee8d6b17163b6213dc6a5278e0f6427984f72602312484b83b304f5312621d84e909e613dc3cc8087055e312438f8e9b0a2e358491485e29ac31d4c324864d0f2615c41c583a1035e048ca81427b87b21a949e39301178a13cc27b80cf212e02941d0827b19234ed418f427b992237746b58ed91d3e39e40a382f504f5324615986a71bda370c73e8b731c9531260428bc5055a37743d68d6a855b1a9c1564bc581ee2f121ecc7990d4a35840ff843b09d213dc3a993c707b2312482983f10bb25a4434e908b015245a2624c06903fe32448578e7100aa05a4064809087b307fc21d84e909e613dc3a98103076e0ef47618c49267e06bc8a88c5f00ee0294163825d04d2389c973865d07b200d2738c0691d2e32449da8e709baf08945df4d619d1e13dc35293c71d1235846eb8e91096e2782744c6a509e613dc3cc8103076e3b0c7444e8f8f323a3c35280e3282a3b04761c43b09d213cc27b875322960edc112871d2d221a7484581af212e4404091825d04d20fc42a594e5179642945714e8f8d4a038ca0a8e8f1d8312e47484e8f81c613cc27b83b71d13425c741c26304d2178a73ad17d2909002e0058e7500212e865d094909d0342bc3528e81028e370c2608e9e9d03278402586a5000a00442608d6b09ea3b52008c03d0f721f14234943100224852703c0e301e603dc07784c9192531167038c4498a7323c7478dd72146314c7484e758f8a4cea72fc0e301de471c64942ad855a107c7674e5da97200d2602c4a701e23012703c425085a3d82700c03d226d37d61048f029bdb35843538d729bbf129c15686a71809376e2e38f4a9b873a343538ea49b6b42bc6b5936d1cf136be107833785e60cda6c4c6a7085a084c6bb89e11bd135a62e38e0097af082c4f08bd697f730445fd8ce281070bd40414d67a14627846ee4d55809e01346fa4ce9809a01246744d4d937a35066868ea5041a39ca4dec4b9094e428c1568c1718c226f44f08d409a9731fc6a0c0051bb5343610582131cf933e610e957528e133de02a8217012133ae6758deb05ee381a4cfc99f05e60bd473a4ceb85e60bd46f64c4983fe312462f4ce18a0a489a667c0e70f85330e25984b113253306999932e995f090411c81dc98cf319c6b383d11ad1325607880e51a5532466b08e811d2e081c6024c7188861ce45df87a498db00f4a174c6981e203d464e4ab3956642725eec0f517b9319e6b58c711ace5534670479d884a1e72630c14d0296050c6ec4c5f9d063a2262cc42507c9314e0a3800496d3376c6488b6919f13146028939a989750dc0674c4980aa0242622cf7108523d7260bcd6b2146)) (q (ReplayFast.packedGroup 6 0x6c40b68799055a058c70e84f7090e04bc27587870f061e243a986a50bce493483385e91bda182c221864d0cbe0f0c1ef82b322965a4455986090cfa072ca6f8034896f3afc76a8c931d3e377425b8db48cfb083459386ab06ce0da455744b79d3e082c73c412d800a0ab43c387830f1202a43cc87530d4a06d40d5858d09ce13cc1e18327096e19f430584432296048c92685e90c9e04b428b85fb055e54845f4412d836a13cc2f4865f0c9a4934273908b2d222f940d58587064e16342c7857b0b2614e430483df039600d40bd85ad0a0a1ac409687d70fc622ac675883f041a2ae470b46b18a0a30645668d488cfb06d427985e6896f1a9425b85171c3a0abc8f486b1280649342f4867d17d11ac66a68c171d3e34346b344b78ea61a942f3844322965a44304908b024649342f481cb00be193463383df133e00d410680931d52324c73c8ddd04ae486a193c0e323d23042002c6a5000a4174260400b9d8e3b9464d8de51d4a429c0a3800a8563013c5cc40838a2e0abc84a4005876e0ab43c480a90f321a940418443056213d427981950d62381c0028b0d096e35a40dc8d6918a61fe43fe91790fb235541938c3f18ee48dc6bd44b79ad63a7c73c8e47041e2dca002c6a5000a12dc586ce1d28060c7a25bcbe518a606e43fe84b7161a083c1048dea961b2f9462989c10966373c6a396e7190112de5f281b90ff21f6402594912c020c9e10782091af1001625b8ba5000a2c3408983271ce608246a243278096083c19387e902692e966308d3d028e358a586cdd9041e352a358cc130d623a446c38ef51e920bd43e146b1a0ba3062158c6a50f320ab4041905d08860edc05482b109ee058c0c68c9f1c3a1abc2828b0d1c0e30643588d6903722b343fc917917551ac63588ebd1d963afc76a8c931d3e37741e88469041e051c90a40059912390c722820f00092c3660c8e911bfe32ac8668e5085631a943cc82ad01060dd43c387830f1202a4158895d06452bfe6718bfb050e368a355c20d164e2bfc16f868904661aacb06834e85631d4c0d6812307e2176498194b9056239dc5e593288107020c2f346b1809e012c712420d89622c32041c3b7055a02a427b84f30562083415680a909e613dc15883b701050ac621d84f309ee2ee2106c2b11bf6314c3588ba5041a083c6fa4ba59b722e947cf82f51e2508365fe87dd17da171ca488e388107020c1098211041a3bc2041c2b11bf635cc6298bd7175a361c7b28ef501063d225ebcdfb0d4e10b46ed8d89226e2f5c0278dfc97972b8c5e54e778b520602156c0a90d4a0ab472f8e7724864c342f34e77874e0ab2180c4eb0601397e27b84f31c270ecc0da4dfb9ad205140a88dfb0d4e384a6dac1471b1b11a40054d7381e6304a5c7cc1301ee03bc64942b1856242bc5e28b8f0d4e324c74f8ddd01de36d430889e098e703d42e08059226d1ac63588f4f1df20bd46c64c53807200ec01b8c72971f39f47528e971ae60bd45c74b9fa1462e7c62986a71d7e324c6ee80ef1d01323e01695149763323c5d84c53a15e304c6298e8c9b87548c188908a973f428c74b8ec7193637945cf8e80991f17042e39036855b1a943cc838f17c613dc27982ac97c7490c2f385e92652192492842ad8d4a1e641c79243015206d41db82ad0bce140426c9328855b1a94921905d09d210ec29b85551c5a435c994814117c60ab46478c191761323e0798bad83721ff410886a7175a30163fc87d90ff600e4a48930b1c490ab635290af055a12e472f4be38d4a490c9948e2d17c60ac68578bc51d22301464740c5815213dc27983a1036902a63cc86a5015203143c487830f0e0ac46e18e7182d2087c73886af0bee13641818e9a9ce34ef469f955e9c3b10d48d24dc38f320314158816901521d4c6e183031bdb179c85886ae9b870ac406287870f0602a43cc86a50bce17de0b4930d0d5e145c30442b1a5a20ac21f9c41f0bed0ac670e808b011a03143c480a907e606441e187870f321a9415880cd058e37b2158c1910786040c35284c90322062c0c986a50786040c16d91511b8637341584e1d8d4a1e64062878907e606441e18103015259c470e826305a231c42f34e1d8316064c0c8936f22a1377e6ef850087e703143c480a907e60f0c0d181a90ea63872725c4b70962243489b4e1d92ba14048588ddf89b616b26e6d3b520b90fce35281032d5a59c46ef81631b9a4f6402881030d4a0b1c165909d260231c41f94dd78afe590a6e6cddf02c6069408180c50f0e1e2405487990d4a373406690491b8638749ad8dd723a538761588cf70a8e16b26e6c0c50f121e1c05487990d4a37346f64ddf8f3202a406283b70f0606bc27385870206377a6f6c1031bd200ac061887f26b64f846eb85e69bd35444791924c9bbf1d4c35285ad0a96151c6eb8cf90bcd37468ce88b69b9b0b1ca88802b014e21fc15885e7088607ec8a54d3b805e060226fc4df09b6540a062c0a9018a0e9c69d4d539b464f8c70e4d3b8d4a1226921930d23f24102062c489018a354a209c57d0b062a4a062c0a90f320eac20980cd018a1a9469d905c9b87193cb2c4d3b820608749da946905b61a84a8244138d4a34ec2094d69828a05447054d5b8e421cfa6abc09d1615354e1c783c29a77098c926441387565444921802d005621fc69d85470e3e) (ReplayFast.packedGroup 6 0xc7c10b821504e10a062c69230845337fc3d68d8681b303643a987832859036602980050ea61e641d681bd0a520ecc28f924f0f26037c32a865301b2062414040d98ea600143cc8529075a0ecc0de851f249e037c3c986550ca608a49218b0100a6059c2a3809103fe1a94264967107820ee4a4f80d90c161224a60905d07e6306435480a9082a22bc4338283163e0ad405b8afb15e6439c57a42838bee177a114c4d900a613dc0c1819707be02d483740d98766147c29481670a72527c0ff84d924861d4c9a78501276e4a0c1148681082a076c1fb80d90bb617dc33e8af881b3002c7d98fc71e5a3e0c7e28fbd1b323464141814d084617b424d803901d20362340c3f7183119f657d8af71bae2bd22fbc2b51425176e2ed85df06da0d9c57e45df96022ab45678ab48bb70ad4273ca1506d2288a20acd871ea63d241f4c2f305810ece989939f011e1c84820802f023e389c190428189ce13cc0cf86ff07be02d48b44005850200143a983050e425bac1f483b3035e139c97c43e9860a5a1426c8e9a85bb00e40a59136855b00d429a83de85030014140851b055a1e642ed42ad800a0574140851b055a0fa42f342ad8e721aba140c0050d4a0b743cc85db0a3e0a0427b838f05590a061c78281000a0b743cc85db0a3e1a94156d2430f2612248fc4281800a0b743cc85db0a3e493c2a3852902ba014c3a986a509e61774156841926064ed40e4922907ee21fc04381ff261e037c1408bd9183220940a580390016105489b861117610a0660c82808bb705743578555011e10eca38802f027d122639c84b6882b10547cd85bb2a6910560a591352d510a060058bc51db24eec74f8ecb19f610540648e850072053421185ed01b10936126828112450b761c782dd0f321a945f1446d933e357c6b182f11ac91026b5490bd284d02a620480a91b320bd4783441986f6424c1e142ddace20b7220aced719f6126c765440981520bcc1788d7a87d31e6421d836e85bb1a940028799055a490c1f084e909e613dc0ae875317be147c74d949f269e1e4c16e924f1ac24abc340950306ca0dec1db85e30c16226ca10905d07e6306435488b1115e4374425905f0f5e10240b683e9018a2a9454d870329f10fa61f48873056a2b04561904d156d102635488af10ce06b405b8409018a29bc236844b16cd102651f8a4d21ce29121f9c6610cca579a062c661272203121f4cf6d17c23a42156c15d0ea61e144c68bb283cb052cb6f40c58e0a59ba060c151289102a677f8d9105ee3e0a005c04f009a012468140058d4a1e64054800500161c841c780c10f0e397c73840c1871e397c244400b800a02a43cc87530d4a002c3c487830f0e079406084eb02c6387415680c50786087467c86ff18e20b4c91442ada0ae4ed430482ac864f087413092290dfd030635287530f3202a4002800b0f121e0c0f287870b2614e4060857b0b1a139c26083f303560f0c19382b3043a33e437f81230c16110c2ed8633039248a4a5c85eb2d22092cadf803521260f3c1ed814123d60fa40dc87f70ff2216c8bc880d0812374431a4409841a316420a841f081212b424b80bf18d510567c78fb705e636a21f4cc6727c62da463f83e91bb90fce00580050f120312060c6a50ea61e64054800500161e243c181e50f0e06d40d6895d076e0dec1ba93b5018242c42218221082a18ca0e5c02b1a75030678f895d0f061e243a986a523a6140409190b10982137426d8b9f2c6233a4a208be5025a072c89b81b9188a0fcc57f80c1180a38ba20ac3dd0c11079627b84f3036a031618f837b2769002e0f2816309ea0e3c06280050d4a1e6492184b71a7e02a43ba85e1277a474c32487930e3e5b2c2aa841b086a33b40058f1f025a2e7c6fd8c19226e00dc20c400b99da1a9425b8be904fa002c20a8d691762106401b80ed226e084c1038f268833332c2dd8ccc882b1a945d884b109662d4c3068b508017317c0058e9f1d6637747428385028e4c74423400b8d4a12e425884b316a62d44306800a84f70dec1e141e5818a00143528799071e490c25b8d3f01521dd4181920d0bc24ef48e985870c92197c3c9871f1c5a10541e18be910fe09f401981bf083209ec5f281e500d206e43fb87ff0bbe0e146a945df8d4a12c42598b53169e2d345aa8613128d07960e585df1aa60e1442387ff10221fdc0f290b7194d177e1f98c7284f7317c4de827a882b1a943cc80c5000a0e3c92184b723a64ef418180a9076e065420a44b7888644ca20ad3b50d4a490c0e585e11e3e1924327879305561c7c716812d173e2f9420a841b086a33b489b441597ca04b415793b51e3e072c2aa808b28e200cc015841501b633b489b8e4b188a2bfc9f188f48607490c4aa85010f26136432493290bc10ab6906844319e1072e01c803d006e31d2062c005018a1c842ef92430ea61e4c98186a1039249e2002c799000a0ab43c387830ea61a940e584f30605072e3cc8005055a1e1c3c180a90ea61a940e5830382d2179c6f683030bed072e27b8e12825b35cc5c74005855a1e243528005025a5ab408583c2825b12dc054812d09ee13d400281b1064e1e640b184870bce49340e586af0a0a2b347158e17190638846f7825708d2285a25bc0a9055a04b427b84f5000a06c4193879902c6387475e84b703970014054812d09ea))) (q (q (ReplayFast.packedGroup 6 0x23d233ec1111ba917a68e596992d2d15be07580f71a25020e04180052c5115b621f9324882b03bc0788f7287e71e3c3c886f725090d4e10582051ddd0c065578b068393052c0a88d968247126c69340838f02020c0c581230f02020c0c781c915690a0621f84868393048c04184f70f02063c002818d090e060c2a886a5277e46f43c08083031e048c27b8715000a267c3c6875306021d02091c0830246058c35784f70bce020c0b181230b5a155427587810ade469c3ff87530e4213ac37f81c91101048e3c080830316020c27b81230ea61c5427586ff0f020d4c1aa818f000a484c1c085510d4a0a04992908707e50a06041878103060a04002818d23790d4e1408123010613ac27b8715000a1d4c3c686490dfe18b491485e88503001404187150e821d4c27b84eb107d048e0418781000a0e3c33e873d284a2bda041c7810106064c091425d882a1a02091c6a50ada0d4c0418123019a2b2434e875307662b0433b905d28c21972091c6a5000a1e042b683530886020c0528753024654448a5825d22b21a7438e94e50ade53a46f483552605048e352856d000a1e041a98083014a048c067889b071e4562091c56d06a61e0404186a5032202943a987ff265219e438e81232a3e0a021a9c7810106064c1a9448993a639021a9d1d3010615b415787810a4600140c886a51c5a1ffc84180a5267a0d4c131817911550d4e99e81d90501020e244856d0f0200143a986a50b1a2d342218ac92626456434e871d036a0d4c5a780830c12489457a8dcc969f2b2438e869d0ea619dc9bc925e969b474c244c38f169a1a942b6800522b24ca41578e2d0f0250948f480d918223064804902d0912184cb644b4d8d4a15b40028e2d0f0250940b393130312387421d8cc7183240246dd8e31132a3fd23c3d1590886452c3c34b27993a3b9c2338eda959f039c0768c6e8adb2b3c3c086a50ada16b2586c2f125e92c0635291d309812bfe7028afda7c6363a57dd33519e52bd633c925e8adb15b42b4850107ee1302567c781159e2bd4002838f030a1cf40c883c695f30dec9f04acf871e2bd439e87150e521e04002959b159e15b42b485010bba30646dd8f1527163e8257bd1592a56204257ac005230d2bce1bd81b4860f34ac6688095060d2b3eacd878d0ad24c5a564c4430c66088482e4ac188a616b255ec1b921761a5255dc143029a385255cca4d14260dac51e49bd937a3e0220ac4151b060bc46bb4ab5ad9613dc2434ab395660da4b6c4ab38afe2b22557c0f317252ab60a281511c29283e7208e0513a71a9c71849bd9e4a17b47b449a98d4e3fba4cfc6492bb903265ec80c891eb3dcc79e8fa11c62035469548b785ea54fa06ac0e901a9187e76d8e651c6234ac5ee81450226027430f81b88f03513c002838f0e421e02455c5db0d5514de6938f6d01d214da439c9a90afa27ba41fc6ff277a179c10f92288ea3311c80943f387e6331c3a848259962337c3538cd0902349f46ad47ff80f601dc2aa47858f0a363a3c3d15924060f2a3c2cdcb0d4e36ea3c0c78d2b36194ca2e475194de28fc52894ed14551ac610791368d57409c7be86a72075187e89c81728bef088491445db882629bc2bf8a66891338c46dd8c2d13c10c1e7188dbb24363342181c303060e12247ac45d9a1223a622c7c10f230914de7158f9b1e72349c06ac14701a9148e05280ce893f03dc0a689d2855b3e8ca8682ac89130a2c79044158d020bdc1798ef08563012c15843b3811e4c9a1acc22518a10c0e24f830684d30974134865c802b00542349342858b193492b42838c92565a140c5350bb5097e38188b92d8108a65f28ba481b310d420b40a9845e4f52002c005077e00140b386a501b217dc18184d90a92151c12f858f0b0e163427a84f3033e1d441e083ad037a0a046508bbf0442187c9d982710c92193c1558c1901520a0c1144281a77a0b1212fc005075a001412f819709ee0c0c2a3854902ce06dc29c86a50502182c1e081bd2d5a32845df84870442187c9d98be30c92193c32f859305562c0460c86a9116e1ec42e842818606001412f819709ee17dc06c848905020b1664885e68503281c1d9425f86061c7c2a3854909b217dc06c800502ce1d4c35283c1075a59c40de949f0992097c638822103fe0a049b78e9b0a02283c2ec81b30f0252e429b835924bd0a061408271030a306405484150d560b1212fc6a5000a0c0c2a3816701b217dc2a481bd075a1324a4f96710782097c24485230f0a08a464886a5037a132405486b08f0b1a9426481670a72061464880a9063e015404881ff082a2c7c5618abd1576375c5604283963e0a0a2edd6670069148e181800502ce15249b78c1889131224aad426da87250dc0c0425f800a03642fb830307820eb42ed8785293e136429181b301860334136825f277a14de3a9853727521e1c32e47858d4a151c0de84c90a92059c13880a9030a08a4358c2c5063e015404881ff0d570b049f18e0a8bb7148c0d980cd1831148e0de818523d2148c26c85db07650c0e3cc83028d033bcc7a382f51b090c0e00283ad26264884047807b01b20c0c0cd84eb0306356ca8b91770b590c0e9899221011e0c0c2c385ad2a2e356a181d31308761a946ef83028cfb13dc9de45f7877200122efc3952541176eaad8dc30913145c92143b39ab6) (ReplayFast.packedGroup 6 0x38a472085ed1bf12fa680b903d0bda3d0a5f2c1cb191e047472e4bdf8cd208bc3d94bd981e603b46564bcb8422083c7d64bb7888610fc36b428188760a025d2c1f1063d26368a994a49303404c9ae8f409293296c1c18a348ecf2a3c2cb8a788eb71d9c3ad8764916f15fc882876511a2446c82588c6913741843b8478d8b322a3a3a8ca6b095629e230fc5990afe172a28cc21d2451123e8db94088563334476d8dbb1f42252478a404186fa010214ed48525ba5aea096c29f227d0106096839d076e0ebc020936b227a44fc16585470a9650da0c8c4e12ad901061bd8191025a0e741da83b7075e2604282829d0a361e3c020429d98323b6c7188bdd1599010660c8fa11db63f848158c551a56315c0a88bdd037231e43fb87f909c256343e691792a224d4c66894850082514a114c0e7267106462a38191025a014489f854b21390646096839d053a14641db81910f1a42143a985170a36144c22e83b5075e2604282837b064e123c11481a703464c5a114c6a5056208a430f810305b607fc44d88b701ea392a30fcc11131a187a247c6530c92123a0c8c29d0a2e146c289845d025a0ed41db83af130214142d88589248e06440c68c1104521d440dc8edb1da22f7a580c66122610a7609683b7073a1e3c4c0829d174a2c023c7c71f0f1d2e9627084532ad92c0609683b5076e141463c8eeb1c7e2e3c566429d825a0e741db89810a2a147c28e95950f1e16342f48c7914ea2f3453e429385260a7432e4af18cc252bc71e4ae38d4a4efa4c0c6a52c7e04b2244c6850d062a72096c489034204b2412d0712d7504b6244819517d212240d48981091220942c6812c93031a944c08488955f4554a0c48258a3e122426c84f5104a2e5c5e88bef176e283e076840893670f4420e840a931b1d440dc48ab844209ac91447518fee1fe43f19179115652143a88cf2915731f49988c86825b141460c812d1c623b6c3558e648c3f35d464e8e4d0c3e379a44dcd751d4e379c73f82f52a7520fe1c885b0904b263437f830507951e1eafa8aa48ea31fdc3fc87e322f24b9409b46ab828a1a560898c488d0345e434a461fa66245b4a3245d982264f3a280d58d22cd131652b859714a512262628187091213145f4837d02ce06741d885d9033206f45f68443194242e426c85010bba176c7be8cdb1b8a39ac78d8fab15e23d022ecc6a517d215242448443098a059c26c83b10a3614640cc81bd194217649b7861f0b6215dc8db86808c3f421495386808bb3110c26c93572969131626281910bb2187c262854917d2068c1be90b91366152c9b7461f898a2fa4289851b0322068c1be85d90d56226c30f85da8d57144c9ab45d9898a1224221883e898b1a945f4854909121aac3a885d918321314813475186f6152c4128ba50982136482e8657096e0884914926a8d570df4244854917d21aac3a8818d0f0e05f489486750eaa144c629906e8f0f1a942a4848917d216c41c787868ea3145c28c85130d4a06b427b812f090e1d442ed91290aee538c33a864d0ca62d3c5718aae8ea3409c809841f0ea11aae1bd84890a921a942a586ab104b06345fe46ab974a130482e8657044248a485845d9890e13dc5f644c597ca3b6a244c5d909b2151c5f486a503220df4244857323a6131445544898bb2068c2a585470a922fa424485d90a8e20fa2ecc6ab0a36147c26c8be90bb20e7c0c3878f0ae6209463c8bb28bb31aac28d8be9160217623c2d1d30bb51aae2a585470a922fa43c283b1141e1aac0cc81871795283e3c288258d4a309a3c2cbe916021e142eccbb30bb216ec355478597d22c04282851706fa1aac41285d9185a283c5ec818d0f092f6641285d91cde2f6463a47858f0a4cd42e3902d04222f5263ac8ab0aae17640a28e6f012e4b5a30fc55720da06b460c92d10c3d31ce8b4832298e303c477b42418482460a176c58d05d931ae3d1906498cf1984afd493f841624fa630c3392dd9317e3aa961498a71374b3345df8e42177a58dc14b1635074e10081d2988f11449b94c45843e077261fc62d169901fe21f807e982f19e482d4c138d065a6a602c72322e126a64d48fe089131e143d685930a3612247024bfda6de1302244c78517661eb428d848897c720c419a4be1ad4e2f842dd8be28caf192c32b849097971e145e587ad1c612fee3168740916f36ec78a8fa1116e38c25ebcdc917ae3eba5f6c4d926ad2fa62a486a5000a0df43d24be58b7640aa3bfc09d0efd2f7e5938bde97c73bac2dc8eda97c33bac2e3902a97bf33fc96a8c9c97b3117441284872dce13dc3c24bd785ea3c725e5c7851cde209455d92ed08ce2f1607896e4977337249f18e3e976740ac9888f7e97630c7c6509186973f2e7c8118cd908ca3fea1ecc3d924512eb66fb81ac975743a4877824e974b13dc9e381ac973f2e7c662846319992e7e23384691fe50aae324864f05552e669da922906412e4e5c980f501e63dba5c9ce9501ee3b5a5c7c0f501ce34a25b4c0f301ce34425b3cd8b1b8e1a9c6db4b559eaa3f543538fc496a705440a28e0e96a336746c982f11af92d3e961945c969b076c99e4b078072467a57ad35f0d592b265278a13149a28f4a598a26955f110ca8041238246400a4e9c47d238d26ce2ed889b9832409a41fc10513651e46b348a408f03120426046819832)) (q (ReplayFast.packedGroup 6 0x39467f48439526295c1b48a449057083c074951c903b4e3417290f306c51d4610f831e810b0234042462998321d421c4c3890c51148e7b78e631f8a33346db85231f391f265558e4c871333041c4462999823b82161c0ef041e0b0a313c6290c4e02423c2c097013a31ba3afc05312d117fe2ff8e6c8d8746ec35bc6c50d7652c22ffc5ff1efd19be04e881c8bff33746e48fd70a463eba161c255058625b2291cbf9253225b227dc3511571139e7f085c31fd5137e21e8ca0874f1204003847687133bac2de8eda86e33c8c131802b10fd02fe35d80be86af38d48668cd686ab4eac260435189ce0d9c1b68a5e867f0b1414194e686030f0c36183c6857f0f0c1e4833d0f4908f617e81f990561d8a0c0c71b293505ee38282df0f65021604284c88167137c3b9866f0165058617987c281670584059830b035d058605981af0362137c595877302c21b341de93c70f4a04c463a4161816606c496880b30362137c3b98105189206bc1a88b5d02f6315c1e1816112b61e147348ee31a6238dc04e8b69227505ee0d88b2b074e05ec0d8877316560414a1091d282f71dcc5958105284250a402c85db27863b8c64f81f91ff6106c5b48bcb1c01046e07a9338817f1b1416a8c7681670d4411e80b309be2cac6248773017e046c5ae830b036a148c06584730906316c3d2833d07860cfc6e08ee318ba3ea4a0482f3199e34c208dc77318922cac22e811b0316325c0bd86cd077a1e945ae872903f23b8c7d480ed1072030412b82051e324ed479f417b9892117464f825516ba3b8c81781531071046e5ae8dc127c638da05fcadd036a0c2c56e81b509be1dcc6248b2b016608f41a880bf16ba2c4402c811b04aa060436683bd27824efc3d2841b087210cc3948c830b8a3a8c6f18ecd1dd2142c10985fe82372d7408d816d02f62b145598ae715c22b6c267844d274505ee0bd82eb006a14d492941819eee171474a40bf89be2b741a8823d016631240da8b5d16222c9459583ab074e0e043b984a708ba06041a2835707120d54a7b83010d6e1e94394892909f613749b2860b0882104405f82551c063ddc7af85451ecd02fe05f87c910860dc42bf875f15d20afc572492988f611c427893710cb91ade36391d283032d7408d81cb03023e8c05886b7261e07744948ab31445316e9d784bd13392b7626f8add01652c9662d85c517d52b763b9818b2c55148e08e83872a0502ce11e835109be31243b985231926325c059817b16ba51e4771902f02a603b43b98b2b1a622b7404a8255164a327c13e86cd167d327e7bd8f750b7e3a4a059c4df047a1dcc2918c93036a046c1a880b295bb2b74771902f1a6203b40a9809527ae06e264bccd919a616fc64b40b38ee62cac5ae818118ba02cc05886b70981324e1a885da962332642e28cd490734bec93944df86a216aa11ec351107208f41a88b11036a046c64f8c9304760ef426f4cab8dea13ea653c38322bd327e11e8b11036a04c408d835109be1e94649823b20fe424c9b295ce847719fc162911f092208fc11d950c992708f42604c75a0fe4d9a11ec351047a20e62d5877289bf16ac595423d86a20b5433984df047a09dc0c5883889bf19cc16a8c7509be13f241cc839036931d60c5811b04ee08fc0c04c5798ae31d219fc10b296e0b6caa78217067d324622984c08e671ccc37f4ab789b613f215fc2bf2c8d0d461a88ab6960b07ec18f494992922a8a563cac7160a170c2e28eb28137108c800409981360264323435186a2114c2d991de86a30d442604b0b81ce2c2a641cfa51dbe40cc7fb8cd50426054401e95e898af315c2df85b71d6d315e7f185bb1d69148e0828522967f4d6c9924b11a78e062c2814351a08e0d42563cb051fba171c75a499d867635ba1a8c99706a2267455bc5b30ee52676366899c86a3323c1a8899d8b662caa1a8c17d02da267426d95a30f4616cc99585710ee6196c8dd8351071a458a1a8cc49158a1dcc26d857108e62b1c55b965129ea45a41a84ac79ef63364564825509cd0d4625384db0ae2111c3aa8ac7154a238c82f86ff0e4a2a6c1a88b3f27022cd21a8cb1106a2413c5614b7baca22dec51e836d14292dee1b4836b14252c167f18fdf0b923ada563c77b252e1c445bd4ab78b062adc582836d158d2ade1b4836b156d0d4616f915f2b9a0d42461c70911861cba4cec2d50b66136c2b885730ee60b140c58839a852140a2b3c6851072159a3b9c99d18ad19be3b9866f0cf6130262acc55190531266248c9298eb3ae47f285c51fd12d4e63a96a496572cac64841f996a607e46f04c939f963ab42df8fd099073f2c75685c91f85315e62b8c930b7e170480d4c579dba3b8c2de8ed4933b320c4ce4c4998ae312225fc4bf097a02420e3c1c710fd315662a85c50b8e3f0264dc23b0069324e81185c9205d324677390310b7e40e2647c4db191316cc2b94c818422431263ad69f1dc2170c76d499d9902267476f4b2b965631d2641c5b70b7616e47694c818b8a171c80e4c7f81ce355a63bc10524cd221622688852b8131d677585c52069315e2db85bb1d55315675585c31d51312675785c51f992cae2db85bb1dc11b0659a84ab16551ade35b86c096232b546248b1098a70e3c8ac8811063e085c1e54c49a6f6418494b40ad81fe02b2360c6c10cb92ff6082954a97db) (q (ReplayFast.packedGroup 6 0x37c9768d8e8f3b037c6c7879d1ca6044443d83b11ea205340ce81a119623df423392ef160521ee4de80df1b1e06dc43d8f511eae1e747298bf90fbe20d44ad4cc5a8d6344a4dec79d1ca63d5c7ad8347078a303494d896f1efe50fcb298a6092b705341b2895a8f3b061465880df1b1e52840c481871a263df47ab94870f8a20c43ce8f51029a256a3ced4a11a26061465881891efa521c3e087cd012a03c4186879d2111256e19582f3078a0cc418b8aaa8f3b508c79240df8f3a037c0cc83130789037e3ce8f51181a04640ac895b216a065cb75819b062e32c47bc8f25155601341c681bd137a037c68949bd82aa3df407289bd1ee633146e285b71efd33160aa8c0d0022372a4dec0e5006e4654a43495b8f3a06641e2479d8232056460681831ca65a1c7bc819b1efa0c142db8f7f291a3da40cb8cb1012e0c2c282830d216a014c0de84f11ec611a41e88cc50f3a26f44ad8f729bc311046504ddf84262ac26eed2d11a250f260db83c89bb7064c7294dd9811e07fc20883cf1211375e0c18d8e9ba34bbca434dcf8b8a3df24e4c9c91c09372e2788f629b8f10e40564dc5884e10847b18f6907ae4baa6e1cc0d02a605440a2814b1ef23d4470296871b1d36e60c98f7c9b6f19b49334db5887a02dc0cd81990306253c6da8107044a0d64218910100a613dc6db8d011e36393c78b8df31e220254089850b2ad602048b694c89b6f00dc12b82011a363efc7e78e1b1fa6396c04a80e508420524a69850b25ae1f14a644db59dde095c7974d6f82761c9c2a5853099df35bc70649ab935633ba6d5d3b11b7d36a62e48fa49b4717042df8f989b3b03b40728cfc9b373e6c39590249b33337464e85bf19ad364e2c69093047536461a3918a9b130a1c5a54d878262336a6c2cc1528bd360e21c958309812e0e2c38be08c1f0da448043fd87fa183c95a48198e922e0a12cc6691aee206412c4c4780a646ca459c5ad24851ef686f89508ed30fdc2c6921e81531a342e9844d0e9e19a411780a9192e1ef4468855b0ed1222630c918d276a5222431c4d926ae0fdc33b91d3276604c490f84430122145c0658c470cae124422a906e8a231a0c459425f8e16097a08dc8890f62218c9e585cd0b96046c2884d7d8c1a03126bdc6611b5535e63e993ea85f31c1441d836d05f11f563ea96ba9aef19a43b14d639ac62a8a452c6871149326e82481792c7208fc64d447b88f611c432e4d7382924b8a6b7c50b0a123e526b6c701240d35aea9d8dc89ad351047df4d67861606aa06ec02901b9359665c8e591c3243347574d63950a168c547481fa1ea2d9204cc099103d35861bd828295e31a2457843f387160fca6afd5651159356e8e482a725bd355e2d28a7c9aab1984af54d538c1658ea467c6db2b6d00b6016803308ae233a6a6d649127d352e54485a3152535163858d449a9328cc1c18a589a8f44fc247c0fd091d351634195a884bf174c306825e9a871c243888a8698e732dc63945678b46159a0bdc36902f51de63498778931b1a4c4c64adda35e2b7269ec6fd0a0120463aa881097930cac5e44089811e0222199c147066525fe079897e8a33098428c4bb1867a2ec269dc66328f9305e01b9180938b10dc4e248118b12305a3cfd15910210226044879e93f7160c4fd48df8cd2237a199c20506652d261058b4896e7082c5b94d2980ea01ec2644d278b1a130a691c10b087e443a439c8730afe160c4cc47138e265b4a68cc07b00ea130a688c7b51a1b20344984d03976e155267dc42f29a5324e3808c9299f3051c0a88de699e32a7c29d8a8499db14d427e4aab95565542574cae906450d6e18f835b03f91f263e48e6699d70a1c51a4ce99fa63f3c2e18fc899c712049e144e789ce3f9a5dec42d08562ef266dc54b02d5082610782091df9335696d85ac99a7081c5584bc995762f22639c72718e522f645e8f0f0e8d24a656789291939333e21c9480999b10cc1c4464f8c9e465a665c5fb2d6d33161e8841d281e102a299c6fd0a65330626c853299071c9c39f4b1b82aa05346cd499f829a267a587d2c1161e320a559cb1b1565267e0a38d42893343044cf41238246125424c8d22966f03fc84a4ab3966e2acc0a48d3c955f1c8c5574cad8a9e153404845f98bf21a8a64fc59722892c3e2df85bd1d5108361068b0e992f08bc3a7952899271834adb90f118cd320e7e285c91d5d251e8b08947118a18e4aff4c75a44e556a62ed65522c1316e30583f92ab629624c6c383131a57ca62bc60b18cd2bc615a8af098931a1c8724c198892198c3234bd38e121c044a144bb8b9a212c25d47458c564ef421d87448acf133c2b3468f8ba61a3c91a4b838cd24442252c40510e2227425295a121b51c5e305869f0e2d2c8e3808b230e0a2e0a3bcc23307061de227fc6f509fd2f2e871929c96d31c24ab3425f85be097a063c67f018d116e1ed845a962319dc5884b258f3249c2588c3f729f52ba6a84832884cf116422b82670069179633185e487e30fc41ef959307f2182c4514ae78d360b3c3d19450916718345e946d58d360b2436a489b8706226c4594ae187ee42aa3b8c77120c2329a367c64d0ca61b3a4d4c9a91eb52b769048ca10e812b6e65b8c7295731c841c783c50642085c71143579dc20d5c7334ab396362cdc6b64aab840a083c7924929959e) (ReplayFast.packedGroup 6 0x25c0cc8f5703363df406f801b1ef2005470280bb2ad602042ab87e522f21fc46c88f5b2992344c41f91c88177035c74c8109002a3814282850b1ed210cc91390a527e1022e06b8e9903363df400d85c31ef1006e0458f5100363df406b8e99002a38140cd81a11b1e54c47ab408b80363df406b8e9902ce0054702819b1b1e06240d0819f1ca63d5c6588097067a13cc3d68f63087e3dcc844946725a6364200dc0d71d320054702801b04ba3d5c84480df0116363c0cb818309ee32c47298f63012e0d1c234918b0fe61fd43f387c7026a019c05d408b81ae3a6400d816701160054702843f067a1eb212ec01b01ae0ec474c408b81ae3a6400a808b1962065c57f408b9ee616e47bf84670116145c12e8d132a364b5212ecf730b723dfc289857b01ae3a6407d91b7254e47a48e885770b61022e7b9846701ae3a642dc8f7f00360e9404592a724fa16ca045cd1325aa546c2d9915901b1006e7a8825d1eae035c74c80151c0a006ca988d8e8037035c74c80df1ea20f2400a8e05028e30340cb81831962394c04b801b0ab215f47bf92010a0a04dc3f29179299202ec68980ad0829006e06b8e99032e32c40c18e53012e037c0b381730fea13dc3e38f6308d2519ca428f731a26022c00d43c981ae3a6400a8e05028e10fc21d8443086a3dcc7b18f811ed2118c10989951b1e065c6388cb084bb035c74c80151c0a066457e416185e651d45b740d781ae2f547be851f1ca6063c6c780d71ee617047bf8569079216b206bc51f1ca6035c12e818f1b1e21ec65880ed2d5234743fc40d78a3e394c06b94cd1a25035e43d8cb10a3e394c0b08f791b86025406b8e05284a04742498f7f1ed2126c58540d790f632c404a81611ef2147c729825d031e363c2bd84a701da302c60484f32922159490d8f630fae19ac23087cd01ae5aec2cd91112c1d09760b08f79087e21ec65880ed0a3e394c6e18c0d1efa16ec7bf9425015a3814689825d10f632c404a80ed1b86256c8be80ba92b73df443d8cb102c23de42348b0290f74b444ad8f7d10f6147c729818b1b1e05847bc94251c0a344c0738dc32895256e6ed851f961a05847bc8d8d1efa2f5421f81611ef2256c0b68d8d09ee3d8c2758f7d0a3e344c04e85bb17aa3dfc6da830b1c0a48043bf87f50b5a1f1c8369431278632c26dacd8d1efa16ec7bf81611ef2256c27b8f630a3e344c04e8dc30a0a146c28b8e051ed2044c09b92d707a210743f2857d23e936360b08f7909ea256a28fc95b02c23de427a851f02c23de46068c43887e02b24adc4091b1d0f260b08f790a0a146c6e7416192b60f246da81b70b923dcc0b09429035505864ad8e530792363c08881611ec6109c43e85051b1a024c04e94791a25256e4ad85c51b71256e6e583c91b6a06dc0da8cb10b923dcc4ad85690792363ca668d13012a310c6e28dcf8aca38126e2cdc306120c347ad8f2505162d2a1e4c3c91bae394a1e4cdcf034a32c45868db51eae370c0b681b703721fe48bc93dd0496253c1e68c452696420c27d41619b6a372c0b08e531b8a0f220b0c1611b1e375e0c78dce9b9736d48b74dc58612381408981611b1e370c2e2853b1efa02040d287e319621fdc85b4161961a05846da83c882c305841848dc482c336d47ab81611ea136d66da81a71b9d36d66da8d8e9b8b381429d85649b6b17147be81951ca6509c6da8cb101da370ca224db58352373a6c6c95b0222509c3eb87ef28b52c3607680e71bba32c2577caef280d2c0e27b8f6295872bbc99846958a0a1a524dec145257d256e2df8f7e90f716ec7bf451f97aa3df212ed44b1b1d022e0458cb103fe065c6c7819d07d23d5a045c1ff0116394c0c381831eae0fa46c7408b8212147c8f2808b01be0054702814704ba363c976879d8fae1f8c9f2425d812e3e047028147065607fc0478c0d09ee13e47bc91c50e8e3df421780ad1a264d4455287f50afe05ca045c0b703fe022c047822119423bec792825d1ca6025c5b98d8f09f206646da8f7d1eae09c417892f50b062b0a28fcf630a3e3d8c7c08429002a38140a3887b0f3a3df243dc08f0212349a3cec1ff011e30346c680e51379147e05b81ff0116023c084822119423bec792825d1ca6025c5b98d8f033606647be8f57129e11a4586425d81be0cac0c3818304ba4d246c740df802a3814089810f1bae394a00ac79d1ee6042406f8d8f02b2147c0c294a10312061c6588d131efa039443d841b087e10e42198f791ec63da40a7801490f73d5c0298091133a07fc1f48f508a3f1e747b980df1b1e147c0a7814d1ef23d4421f895a8a3f037c6c78e5302221e747b9851f1ea221ec4adc79d1ee60424029899c90f7363c21c84331ec63da43efd3150251147e729879d1ee621ec3ef88350a3e10fc2208f7929aa3e0228fce5310f61f5c42d879d1ee604240ac8053181a024428f8f6312b65074282851d0a363da47bf8407093626f60568d1292b70564029879d1ee604240488e5310f61f7c41a80df12b6363a28fc15900a61e747b981090122394c43d87df106a037c6c7851f12b73de45b994d51df608847c0451f82b2014c3ce8f7302120244729887b0fae1fbc60689bd283a147c28a851d01be363c729811100a630348f284f31efa15ccb45934f12b6024c15685da937b146ca0e495b9ca63dfc2ac817290f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41dc8d891170eee248c14486e50ce10dfe35d82828667161c951426b842212d48ff4261a496560c21c93bf1405095e2cc888711ce255c2af425184665a0a00bc4230bda005c20542018a92020a0bac5a9010504ae38c87a3187e31ac8da854f097d037e30585392c75035e393914d03f6410c34f81f7048a103c6029169027a3e4a05ec2f70255003e0078d1b01ae037c68b400f840233fc05e818519ea065c673819f06ca035c68b80551a16014c679802500f209448c48d0103ba0dfc0078175131e0d1c1d28d1e801f080467f80bd032e06140cf8d3319ce0154685805319e609448c48d0100f200940ee837f019a095c1b280d71a2e0da4007898902eb0e94956400f840233fc05e8197030a067c6998ce700aa342c0298cf304a246246808079004a07741bf80cd04ae0da413180150406050c0878cf500ae34942c081290fbe1f5c3ee8d210fde1efc42985dd04c205d469c806b001e17b49a082b90c29095e4c1858312e509461008cff01ae345c012824b188a3404128839a817b080467f80571a4a0154685805319e6009403c81f318de00dc12b8183033633d46998785022609ac690841d07a211a41f1884f109a1e9c3e281c1017a4bfc680426b80a633cc1008cff04ae060c67a8c6f01ae345c02b8d2500aa342c0f9826b09ee34bc0a483bb002a095460b425798de080467f80d71a2e0154685805319e6339c12b8d0106660f24077839b8776005212bc25723110cce690805319e6050c08780570fbe3492100c0571a4a0154685802500f2080468081dd04960ccc6378acf0736339c1e48d2107a20f341038203299e34e400a845d08ca492469543cd80ae3494690841d00a62bea1e4c0551a16177469c820704c10e6e03c802503ba092c0298cf3028a0f241cd8d208793015c692826b006e07cc1e88931101a21343da87c500ca533c67a8469031e34ca199c2011a0201e401281dd00ae349402a8d0b00a633cc1318015040603cc1e48ce7066609ac6368d208793014c679814500ae34940f9803904c2348420e913684c3015c692805319e617745c58d388403014c679814500ae349402a8d0b00ee01e401d820104c234841e4833319ce4624045824b0fba2c5c4e08d2a8667069419943c984c2348402a8d0b00a633cc63782572312339c1cdc4f9066713dc69985c51a5d098602a8d0b040200ec0298cf3028a015c69281f3083a09846378acf04ae41ac3da918908d245e46738d3327ba063c67a426184c2339c0c580571a4a107403b807500f201ec1998c4b00a633d402a8d0b040200ec06b8d1719e650bc07980150746347c8398347120d0cce0298cf500ae34941e8841d19e6051422e83e3109e1f8c95f426180aa342c0298cf300ae349403b807500f201ec8c4824b189611744ca40df876233fc06b8d1700aa342c0298cf307360ebc68f897f0029035e0298cf301ae098419980df19cd0cce13080d700aa014c685820519e6051c1e48197031633fc67a87eb0bb109ae20e84211a4213dc69742618656009403c83331a020774130826b04c6346c1798ce7032e0f32130c079004a0ccc68081dd01ae01540298d0b040a33cc0a380571a4a07cc63780370792339c99882f30fd2346c130801501de2db4558841d1a72177469043c998de035c0298cf3028e0f2467f81990306346c67a8785022604dc3f291790fe225b46c880150752347a1e4c0d700a633cc5678acc8667035c0298cf3028e0bd41788ce71a3606640d1818d034e33fc6378cf51a661e142ec92d70fca15f434043278e520cd206bc0d70666014c67980571a4a142c697850506561ffc394871b0e820c9c69084f70bba4aaa06bc05319e6015c692850b1a5e141403b80d68667014c67980571a4a142c697850500ee0ccc06bc0d728750cce0298cf300ae34942858d2f0a0a01dc03d8d2b0aaa015c692841f00a60154195831f19e6342c102814703e61ca4199883311de0f2486243279a56014c02a832b063e33cc02b8d251a1608140a381f3007a0c9c199883328fe0f264e0856f075233fa193c03d00ae3494695841f00a633cc1958055064a342c10281470042009c0f9832705e2340486383d9192a15bc1318c6e864f015c69283d1007a107c37e80551a1608140298cf3028e2e8c0f98d1b0792340419388ab0ade31bc3da846523e90f2668d805319e6015c692850b1a5e0bd467384f5033234cc2e38cfe81af014c67980571a4a142c697832b0e361d0403a888b00ae34940298cf30a1634bc03b850528761ca402a8d0b08ba035c68b8147040a0fdc690841d07a20f8c8e6885684bb20bc19840dfa54a4cc206bc5050a1634bc39e943a817708144ac408b85ee122a00dc42b02aa1eda00ac0d71d320054702801b1ef2052406f808b1b1e0f2420a8f7d04ba394c0c294a1196202ec6898dd11ee5097606b8e99002a381400d8f790292037c0458d8f02521f5c3f783c90a0a09747bf85ad0aae05cc3bf80931989105606b8e99033e32c40c48e53012e0054702801b1ef20f24282825d1efe022c6c780df029216b42ab8173292604a21e4c08b1b1e035c74c801b1ef200546b98e0484bb022c6c7801b1ef2035c74c80151391022e00d8f7901ae3a6400a8e05032e066c0c18cb11efa394c04b808b1efe14242ac956a8117035c74c808b1ee6065c65881831ca6) (ReplayFast.packedGroup 6 0xe041c1851e803f1e8400f426d86fa443433d84ca808f009c3ba804726aa16c208ad07b0eed034e007807500f64784261405580ae01543638604817727b426789da80f3003c03a807b132e130a013c027022901461c7918e808f34640074027801e01d403d9579099100964f28405136d0086694800e803f003c03a807b24261644261400f804a24944898021003e0ff42c98051001e01dc03a805700f201ec05d8939008e144c14588f9004e32dc821892d0656247c48087030c1a4b12023c07700f201d403d801f127200842a280bb07fa164c028800f004a015c1c0911711ce21840238329028e035400a9127071a0e1c1d482db121623e490e824b249603340699339107209b4646404780ee01e403a807b003e24e401083fd0b260e0488b88e710c223b42a280bb00a2003c02b8047074a0e8c90e8015019205141018285297e44dc33284af0bfa30b21fec05700a20ff200fc9130042009400f805700a2003c1c78512803f5a4402b805100f201ec93e855f0e5218cc00f896b12ce18340079019205a125c4b0401f80f25a4403d855f0e5218cc0288925003e003c14580ba8abf0e04013892c803f5a4400f860d1375007e1c0805500a2007a012c02512251516028800f00ae014c2af4025804a00842a2455fac5e38a22a2c0bb00a2003c02b85130516147e29988f88a273f8424b8fda804b0084012805700a2164c1fec5e9122502ee028800f00ae015479b84971e790096012807700ea01e403d838f127100960109059004a008405d893500424e0c48f8025125a0e0488b88e7113a008438083fd0a3e144c0108051001e034c8f9832b0702015c02a80530a8a182c87c92b5092e38c447a8acd075248722a2c02100a2003c069805700aa011c02986d717da0ea40a3921d11da44da28fc69100a2003c02b88c30652182cb2745138cda008445488f889774fcc4008bae86533e8424b8f9681771dd4028800f0702270c4e39297270626ec05d91130652252c36a8961050a0b5400a43298d160e0446f8387131502ee9c189bb11c61ebc4e389c30e02015c02a860b0a2647544c0858d13250096010805700aa014431080250bd226ec3128be8804b1dd44dc85b28043008401287991259009608a80bb09a2147c49287590f4a00942b789b90b5500962c08024804f0cf465b40258b261a144dc802511c658843bb8a65239e2742012c75910e6440c3d795b712ee1b844b9919112f5008e3828a4a8043134405d851f00ee01d403c807b0e521d643d28bbf2d22015c02a80230042009401384bb0a8a0ca44fb8a05134212ac2c19025200617b479c43298b261d6439487a509765a440028cc3065216a42af89bb1326160c609455f8e02157c4cd961313a9157e6498583121515162bd8925123e324c48944bb80ee01d403c807b0e521d643d28bbf23a50ca62d687290eb21e943c1878900aa014c25d83288a67015402895988a3f02ec3cd96b10ce9134683489348977015c02986f70a65048e1bd86bc822b01dc03a807900f624e205dc913097602ecb4880571232247c50689150b36101480284ab23c2242a05dc597097641a402b80510a3e02ec6968005225a015c02984d113ad02ee83484bb0a3e014402b805313561134b4880550a72052429789df11e627542bf85d3024615144eb879713b61c042a0870b022a1634532876b0956223c4628f3b200a173c2af8b8f01761cba2a2c05720d2014c29c852f13be15fc25d969113aa324c3cc89da8a3f014402b80531356141428f84b10106268c802451fad22015c028851f0afe27f45008405225a40142e18d2c8a3f5a4402b80510246147c4fb89910b1a268228fd69100ae01443cb912d1a5a14ec4fc858d13222692268c71f283112ee83484bb09a224d430f851f00a2015c02985a11356133c2bf84b50246221c434858d135a199c8c984ab08d657f42a290048c3f41a426889350976015c028861f13c615fc62381230a7257f42c689ac8c3f41a426889350976187c884805700a229942bf858d0245187e26890690976187c623805100ae014c2d289ab00ee01ec4dc84f50f5a36c230fc05100ae41a425d84d1126a15fc091451fa42e144e2bd867489a341a4268858113dd134683484d1188e14e425d89b90b0227b44f987010b3e488c4cc858d0ce9134683484bb00ae014430f81230976014402b80530b0227cc5ae89d1135643d438888e510ee144c028805700a626ac4e8807700aa01ec69685550e6a1ce439d87290c0e147c4f2855f0a1e3e5426894588c3f014402b80530af616042c689f316ba27444cc89ab21ea12ac47490050f62142c82a456f8b1219d225dc05711e2271c4e680470046008401280530ade1a942c089b70afe19ac2cc89b113722abc6239419138626ec29c87070e02450491988e521d612ec30f466b8afe49143d189c28b03161c33a456f938e27344df87a5137225d44d88705274a25044db858323c2264a2afc05500a217b468484971e75147e02b8051202a34d424b90288a27142c2e190048a131a1c87d44b58b2e45fa091c123201d12b63849387106d1186b1e8aa0819f041406744159eda10547b7441f8b7a170c7bd44158b6e3daa1ecd3e31b910f362ca9192879302cc0c18ab687371a1c22484ad09410a2633386910e92160c2cf91d711b2234443488712096)) (q (ReplayFast.packedGroup 6 0x1e2e5c285d70ba613a497c8c0f04261e260f48785a5ee2fda3c1c063174e01745c2880f102e1f64401880d108a01b461084e925f2303c5a48bf10bba30cc03796d107cf4bb45e3406f8baa174c282851d1846108c205406d82ba17541f283e718b224c420d842908ba30946118c33021252d428e855f2625018e5c285d70baa174c031806f17b6066c615806d032e13dc5fb8b8d184207a4234880f101a0f9a031c063181e2e14102806d17ed01be02e8b850bae17542e984f7184201b45fb81e9101e1efc40687f707ca01ac0dc406d862a0c74b754063970a5a1a02ecb8500ba2f6c0a5815302a205145d38c29181e5a1c5dd405d80ce01b42eb85d300ba30a40a7814902aa2e9c5dd8c0f03060c14186830f178e2fdc0f4880f22f22e140cd819718562e3404b943109e2308202ec06f1776050c5d3806700c601742eb85d50336060c0cb8c2b178e2e3408980970f4e1f04a1884f718411dae04b8759832e2e3206ec183178d01be031805d00da175c2ea85d301ba2e6c037810d023a04645e38ba7013a05343d48c0f101e0c34361c1e917ed01be037806d02822e142eb85d50ba64e7c24990b50a0a308c205885f102a07a43ac40dd80de01b40a08b850baa174c07d80dd273e124c85a85051846102c42f88150d861d665fb830d062a303cb75814d174d1b0e2eb85d303d1123e2d685770ca625c42d9447f8d8613048e4847f091d06063cc81808dcb21d46bb45618dca21042b045a78b3e160c08a86db24450fee33185a70e22007c87a88e710c2355410884490d0e21c425080e9093a0fec02788692386160c08a89cf0a7a3442237c8d911ce233c897424d88921a1c331886910e22184323846f2362093428446c1844202ea2c5c509115a12963a6844d11490f363d593de81a74a0439280d325050df61be879514be0df43cd8a5b0f120f342528b39210e2cf4596925921e21e0a252c71f14ae493c843859314ba294c3b588af0f050f363cb837d0f360e4422e8b290e1a199c29d92590b0615f46b688db166218343d88a592ab2172a1bed08706fa29741e687f308ba0e448ed91590b26296459a86c1089212921bec58b06fa56c22c5c7f30a0a162c2d691da879b1d643c487f3079a1e2c5a28b2f0afb1c0429d8784879b1e2c3f983cd0af91e2e5998b430fe614144c88a590b5a1e2a3f9d1d114a91e863828701149515f622e86c1166a15f444144a58be634145a3422b8d1a54b411584a48f131e243cbd08714b91e263c4957714a91e26380853b14a61e162cd92228eb715fc3ad47838afe1c0464f8c9318b6319a3bdc271260e06142bb47518d4a098239dd51903611cd634484b31a76172c2e782b9056e150c2a091368e3306dc8314231842a1d42012c0251d423a7c2de8ea2813f027c119823106ed078638783832ace239c430889d0cc21234380860d1a8a54f487f84ad13ba078415c842125190d2e0dd834a84b30dac11782588c9f2f6474a80ef19311816215842f200d06060c088a1067a1c6c1c382e50eae181432783cb042e1ba4a5686fe8c9f0cf438d810915b91816302818124fe0564450833d070e528c1ba81bd23fa0f149ad8cf68c0b49fc0c0833d070e0b9432796d10a9218143a3464f86c60d741da864e8dd305742c046e58d261ba21b3c36711351b862bf8701128d1b660b686d5846605ea1e4c1532529003e00783c884c3003c13040d7801e035a35ec00f10c504ae007812a8d33003c6c94681801e326a280c00f0a0100b6007802c8cf7003c6914675801e33b2338c00f195919b60078ae08cd7003c40e4627801e189a31ec00f2b6902ce00780b2897f003c25f4631801e267211dc00f047518860078be48c3f003c69e460f801e2d3a156c00f0559106600784188c0b003c8f645fd801e48ba2c8c00f2db9031e00780c68b03003c6f84575801e4dd2021c00f008501fe007807e8adf003cb6a4241801e09022afc00f0c611516007906e8a6b003c8bb4533801e45ca28fc00f0d310bb600782ec8a27003c50144e3801e45a2268c00f09c512be0078574880b003ca5e43fd801e43f21d3c00f10210d2e00794168653003c823426d801e22020b2c00f20fd034e00790f28177003c8804091801e427203dc00f212501e6007908080ef003c0b24075801e3fc2030c00f1f45015e007853480ab003c8564035801e00d2029c00f0121011e0078968804f0e9c9828772804b368c6d48f9c804738d46f385c91c6100869c8940a803f1a1457a400f803e24540138021001e544c48c8935274a1c14480400f803e2454010800f008e28240138711003e02ec4f680230db1008600f80270eea01e2007c027003e1dd403c853b004e1674388800f094e00842e58115111e223431e86930d0a440c82588970ef625944f483810a650086010853b004e167400f8077001e50ec03a807b0992007c0138775001e015c2d590352016015401240218a76009c2ce801f00ee003ca1d8775094e15fc8348021138e16ac437903500aa27f200fc4d1003e034c007807500f61324013806100a6223c4469103209645041368697136909b64f289bb0afe231a029c00f004e01843ac805700a6007c2978539094e269c2e54047801e01d403d826c803f003c03a807b0992007c02380270eea24d42d8816d0b26009c0bf89070652183c1a54329804e) (ReplayFast.packedGroup 6 0xcc61084f7185200cc61084f9185604740368b8d01ba035402e801b1776012c2eb85d50226025ca97406d8066308427c8c2b0b8a065c5ed405d8066308401c8037174e2e340cb8bdb09ee30a427c815a808701745ed8c250b8e00cc610804300da30a202ec0331842010c614843b184a006c5dd804b00ba175c2ea816700de2f1c08980ff171a00dc04b87a70fae03645cd80fb00a6021c9768ba681b3006c5dd811301b1021e2ea85d700362eec0378bc7022603fc5c680370096025c3d4880f184a03c40198c21008630a421d805d010e07fc3da81b5085a30ca07fc0ff032e2e9a07fc0431852067c615801b177601bc5e38113184a012c02e85d70baa00e41e68093013a2e6c07f8505026e16e461741378066308421d857502020ecc2d9908701b503fe00d8565177501be0378043185200cc61084f31856006c5dd8183174e043c0b3843b184a012c02e85d70ba603c46e8812917361f5c07d93ad0f7e014c13e81ff03ce1eec5fb842d09be30ca037c1851719010e0378bdb184a010c5d3801b177603fc08980dc81ff30940378bdb00862e9c06a80ff03061dac5e340ff80362eec02585d70baa02043f287a9006e1d6206cc0eb0066308400d8bbb009601742eb85d50f5203fc3f28497026e338461140438066308400d8bbb0086036207fc5d70baa47ba06cc01b1776043c01c804b0bae175499887e50f52170c615819f171a025404b8b9b29422f1a06ac0331842006c0218bba80df172461240438a0a142c0214033806630a42ea806f251d01c6a0387ed03a500ce0198ba700364f8c5dd403380de17540198c3308520f92019c06f0baa0f940388425083a30946118033173603fca108c348067058c0b28c010886006c5dd80330ade328460780d517ed00ce2eb85d3020a2e340198bf7050a1f540f34033820a2e3400d8bbb00ba17eca3980d900661414665827d104a04e20dac5d70ba6058c65086c280df01bc5ed884f0fc6006c5dd81d5174e07b40da89bd178d07b60378bdb101a1fe400d928b1775075642c87e100362eec02e92fc83a7142c4d941b581da062c5c6415b8b8a30aa037c8590fc2006c5dd806f29222e9a037c84f007a006c5dd804b0bae17540cb8183171a2f1c04b81130f4d01b62798c2a80af028c5f94043a44e308a00dc0431852015c5fb801b02b601bc610806d03fe081c1018c33180202ec0b28107184a17245ed406d836a2e9c01c806f1842006c02b8bf7009a010c614805d0bae174c0f487bf102a01b410f81d318020754612842b266e1edc5c680eb25a22e6a0eac439021601f20e9c01b00da087c2eb85d300ae2fdc0f487bf0fee06d45d3803900de3084026804318520174a6c8c250872445403e8bdb020a5aac5c6406d8bae174c02b8bf703d2203c401806f1842006c0ad804318522fc40e9824b00da10ac2178c25186605941138c01162e094c5c6406d8bae174c02b8bf703d2203c4018bf103a6006c0da881710a220545d3803900de30840ad804d00ba1edc07185911866185415e806c836b01bc610801b061e0c145c284f080df006c1848c1f02b6015c5fb80431852175c2ea85d3084e01bc5d38119062a081c1018c3318020f9442b884f102a216c0f6828b17360d6421b8c230816141409f406f808630a4213801b0612307c02b8bf700ba175c2e9806f10ae216440a87e103d207b4101827d051630045cd80fd24160f9a00dc05717ee010c61485d70ba6303c10281e9101e203400d82091841006e607805717ee08142eb85d303d2203c401801b174e07545f880431852205c42881b5092507562eb82f503a9006e0218c29181e175c2e9805717ee08140f4881710a206d4619880f22f2055c18a8c21087a13e461585c517b6060c0cb8bc7171a00dc00d822504423004b628bf08037175c2e9805717ee08140f48815009a010c6148053222a038c00d8c24863b089405d43158bae174c02b8bf703d2203c4068043185208262ea928e80af2e1418a831d00ae1bfc26c830a823b17145ed4057861a303c18e8315008630a45d38057105e227c08e8c21036a30cc2ee893f17e106d62e9872b042610bc30b411d80860c3418a831d00ae21745d38c0f18522e142ea85d307c2109c1f2885710b220243f08b4917e234fc37f91ab09b62714611840b0a0e16b46174057974e303c6148b850baa1f64401880d16922fc40e286ff00ae04749478c20823b13645d38c2909da532c5e396d1014a06d2037c5d507c9018e10b85808087018c5d38b8500862f6c03784f309d24be46158c0f04120b0417a8bf1023a1e2c249c5dd1865047640787d9284e2f1ca1285bb185d01be0218bdb00c62e9c2eb85d3184204741868bf700de07a440787d9101a53ac498810d0926308a08ecc0f184204741048b850bae174c3c4815d00ba175440787bf101a20b449883e5066a308c21487290a3a1abc6194209970a08143c2411d824214549a6406f840601b660083bd1869010e0318ba700ba2e142eb806f1866010c600811d10b201b461084e90bba4be45f88209181e0bd40ea9649213504760378c3300c62e9c5c287e110161e545e396d10a2a047461085dd25f22fc45a48c0e823b04742498c232da214142ea85d300da1074a06406f8f06018c5d3878b184201b442788590fc21e5442d8bc700de5b423cac05d25d9))) (q (q (ReplayFast.packedGroup 6 0x396c02d8eb0817732ec05b8e5b1d62004470d80ed028a1a5205bc18f00ff3ac47e9807f0b8a3f3a03fc4f71f763ac47e985c71f9232ec23481b11d6203b40088e1b028a533473a8d1a80b703b400886ab1c35013e02d8eb0802301fc0278eb1016e3f3c00885bf1fad02de28e8fbf0a0a02dc0278eb100223f5c2dd8fd309e63eec2038d0d10b902de05b807f80fe013c75880111fae17042dd85bf1f923f4c7e7843f19c6506c0d540b7809e3ac40088fd7016e16fc7e740b780223f5c61b851d1f7e125424d8fc91886346a03fc04f1d62004402dcfd70b7616fc7e984f51f9d013e0088fd7009e3f3c02d85bd1f91016e0278fcf00223f5c03f819b0022042402d804f199e349c7e78fd700ff16dc7e94063832e32ea02dd6d100223f5cb1495e316b9013e02780111fae016c0c29629033e42e463c405b80b636840278515186e01fc72d80631f9210fc88a83391f122dcc786821d28860f12031c07f1cb632ec04b804f0a3a3efc28280111fae12540318fbb080e1f2ca33406380c613cc7e9407f80c601e60c48fd280c732ec02d804f00223f5c2bd81b300c64e9c9dc85b91f91018e2bd804f0a3a3efc0088fd7294216e468d8fc909364b5421f845d0826568ca5a405b809e14747df850500223f5c61b8be70306066ca1f95e3210613dc7e9895f082650447dd404f82b204fcb688e5b00223f5c01481191b42013ca358cbb0062346c02d9453093635a202dccbb1a36039401787d10f9e016c8bc8f8927b60eec1258c45129d013e0908011009e3f5a02dc7db021a0534094404fada258a40cf857316b9004618a80110a364ff4017811f157216ca008c1b500c605642908c370022013c65d80e501e203bc68d8fc91eae46ec096847f075215dc66a85b0809f004402d804f1f7d016e031815925a2523468d803101d60752027c04f1f76018c18a8f89036a065c72d8da102223f3c0aa87de809f018c18a8f89036a00440cf81971cb63684088804f1eae038c61b8ce908fa02fc8e3404f9b42016c035882b1a365b6ca3540119f9e018c0088cbb032e06d472d8da102220c547c4815500f23efc02784210f7604741ac4079836a396c088806302020c547c4815502b24b4403c81f30f7607fc1098f0f1fb1004618a8f891f9e05540da8e5b00c605640088fbf0a4e01e4a46830b006204346d092eb1f9201bc2328fbb01ba04743dd4011862a3e247e78155084200dc027807f218a1f740da8e5b00c605649768da10616066c282801080ff06d472d8097062a3e240318159041e084c08e8f571fb201fc0b28fc880233f4c7e78421009e02dc01b8f8902aa2c5400892950f8a33a47dd957127b604240ad80bb0442253a0dac3151f12018c0ac96d1284a060c2938fcf163636847df8039009e10840c28cbb2942062468d8fd301ca33a408481b5160e4a34008957123361b047dd41b583fe084c02984411fb101fe5c48fba80c73ac40e980631f9e01fcb4283091cb63ed410481531a3602745a5828b061a3cba03fc07f1cb63e24758806323823f3c2e28fd3036a054c0e9821f061636840d5803925a212040f986b11eae49247ec821303c901fe75880631f9e17147e981d30ad2243c1c785ae80c7509403196c72afd018ea128e5b1d62346c04e807f1f7e5b1c6d0814b00c60c247da8d891eae19ec7e4849718fd018e03f8fbf284a396c68d815d186e018c7da8521288501fe0e98c370a520f347c495bd1eae1c6ca128e5b02ba3ac410f807f1f92171c7e9840909ea36821e6c4350a564be2104d2d11acd018e04e8eb11f12054463f8b4b1b12125c1458f571f92018c797411d9f12082c08e41d39d62087c282851b0a4e3efc1048315079a074c65d411d823a3c320e9cfcf0842013c7588153186e47042e28fd303a611fc1f28d1b08ba11e4a428fbb07cf1f14426806c83a73ac47e791c11f1236840a9801503a6083c5b694cd0fba4bb472d43e59f12368401c8fcf24923f64ab8821325290f3618a8f890412368401c851b1f9e149c7df8421009e3ac40a98505043e47042e28fd30902064c72d81110d623d5c924957110f90d663ef8fba862b30dc4b742f582ca3f62104c51b1f9e3ac410f8c3705ea25bc1044253834a094a17ac03d1f7613e4129c5c51fa5087e07680e719764b4468d420982ae3e2428d8fcf0a4e3efc210804f1d62054c35891c11eae059489b82131fb107b607986b080f310ac03c81d5a5d63f220e9cd1b1d623e2404a80b7002a054407981b916961fe414291791e5e02e412593b5129d06d6213842f084201e47dd8fd91f7e11e4a5592492b3e13020adc1bb02c905067c48807197600dc084801501de083c6ef90c51fb210742108fbb1f9e059c20284df04423cbc786894f256213dc8cd40878282051c0a180531f12368410f8086826f50044098bae823b3e2410980ff8bba3f6206ec04f01b3489c7df40d5986e03c40728fc9015a346a043cf0d04323cbc1138fd9011e01dc00a8183032e396c65d894f2d861f1440294d080f310842138fbf07ae3eea037cbc525d901b61e8841d07c501768bc889e8093069c5954043843a01e2019c1110072175c2ea8049013a0f3200dc01b173600cc610804308722e14056401b8baa175c00d8bbb00da2e9c087805d009601bc5c680950f521f949f2406f80663084a14804280db) (ReplayFast.packedGroup 6 0x440568a3d149a160c2bf8a3f108600749254065849601944a480d501b3293c53083691551035603280bb2ca20da44bb866111b221842848a5280cb3e347f58e610336067c6d38cbf17f20bccac087dd0f8e019201fc159076a02b41dd83a9016e0b1c168807b020e0564b689219030a03540c48183007e06240c181cb09c2151c27e403f83fa10342a3806d0a0600fc18e860081ab06240c183210dfa4a2205fca4f017728f41c18a26816f0f041da801100f213ec056c159076a041c1dd83a905d656148fe938505ca5b4490c8321042e33dcabe862303f9021e7368dc91f5e2dcc78e408189b2151c206926e80ff0b1c27d40798782479203bcc7921d901c61fa94710bcd01be37c86fd0dea13649f7832280db49b40e283f50c3a51c2031c38f208100762c680cd00da00741a2807105a2447c340808f00c600a461e873a803b01c41a2858d019a01b40378077003a447c0b291d280ef033403690491b0605e4031401d819a19fc2c6865b047e096c248873b003a08ea038c3450b1a0334036806f0cfe58dc16a837f097e196411f86810476088439d812f0da206cc1d68621046101be06682712462557421c807a80db04c40dd968080c7033434c405b8e120e0c5e59566808b0a5c89f40438886328201ec113028e1fac6de40118022386c01e8da1021e050c09480111c3600f43ce8da08073004470d803d1b42043c0a18129008a3f2402d8fd70022386c2e08eb102ce00f46d087d70fba1f8c99885050a1a166c7df84350aaa00e40218a4080b701147e480111c3600f46d0810f0286018c036805b275a061468d8cbb1ba201e2036c0451f9200f46d08e5b00da3ac407a840880db018c0228fc90a72004470d803d1b42043c0a181290fae1fbc2b285051cb6164c03681b327b2346c900877e80c7016c13e80111c3600f46d0810f028604a43eb87cd00c6061465d96bb2942346a031c0111c3600f46d0810f028604a43eb87cd00b609f42c980451f9214e472d80631a3601b496881b280db004470d803d1b42043c0a181290fae1fbc2b281b70af6067c2e68cbb111e01bc04b910308be225c0b9406381d64faa02dc0451f92004470d803d1b423ac407a8ba08073004470d803d1b42050c01c804b00ee1cf400a8fd901ee10b464040438022386c01e8da1028600e40258f892336010c00a80f7041e4314a3f842d01fe3eea022c03d087e0114031805b036e338c0d5405b80b63ac2031c045007a06bc02dc43f007a36840088e1b02ce04243d680471f1210fc084816700a6004470d803d1b42043c3d687292a76466ca2c82211fb1011602d85050089016e21f80111c3600f46d0810f028600e4025806302ce4c4c08481850312014c65d805b008e07fc09480d51f7e1f7455882f50281018e0088e1b007a368408781431d62087ca23405b887e0f72022c03d1b4200442b28e1a807b011403f80111c36044c01e805b00c63eea02dc05b0022386c27b8fcf280e0362031c045007a004470d811300da3f2408480631f9e10fc043813480c701b47e48045032e32ec0cd8fd308d2042402d815f0022386c0258149280e109c7df843300a603546ec403d80da3f2402287e522f200f47e7843f09ee13d47dd8fd3032e32ec04b80be807b1f940388d1b01023eec406806d1f9200f421989311f7d00f60088e1b029201c468d80811f76109c01e87e9008a01b47e4810902be012c029806303fe4312031c04501aa018a040c06d1f9230dc6e34071808a01c4072806280e302740088e1b02921fa43e987e5022601140368fc90212057c02593eb04fa02047ab81651fb24fdc786821d00a610e42198fbb1f7e00f41e8807119a61ea42f58f2f037e07f2040c0111c3605243e9804500da3f24084815f29863cbc6f08fd9085e08449a8806280db01b40088e1b016e396c08984a7008a066c7e9819709ee32ec7dd8487012e519c3e087ef02e6155c3b785da80db01140cd84a719d1016e02281830022386c72d811300da016c7dd8505008a02b47df80bb032e32ec04b8fd31f9e004470d80810fca33a48bc8433017f0354a1840bb83360112056ce5b002201b402d8fbb07a2386c0898fcf0a0a01140cd81971fa632ec2348081279a09d2036c05b1f76011427a85471fa601b428b8fbf0306065c72d8cbb012e11a406a83e7286101b6022807f1fae13d47e9805b1f76141402280111c36065c65d8469012e044c2ac941280b713dc02d8cbb1f9e1414022806d00fe10e402280111c36052461b811301021f948bc819b015a3f4c68d94c92bed02de0c1804480ff060c72d406d808a066c674405b832e0116022804f1d62016c7e7816309ee13d47dd8fd30b8e3f24082806d085210747ec89d91f7d01b602d8fcf02c6011475884f51fa6171c7e48105087e014c0ff84f71f7600f4027821f0022386c0a2804b00e6216403f845d00da0f8c7df83cf285501fe02d8fcf1d6213d47e985c71f9210fc9e1804480b701141298eb0808b004470d8eb1028a32ec076807f09ea13e47e78fbb084e470405b8e5b022602ec02d804515de3efa022c01529ae011410882031fb217ec79740458022011470d405b817601fc27a91c11f9e13e47dd84271d6232ec07680111c360514025810b00b6142c7df84332782104431e84c31fb20f3c7c4845d0426242202dccbb016e)) (q (ReplayFast.packedGroup 6 0x2e62078c0cd06f606c40d9801d025e01ba074c2df0e0622ea05ac37d1451028e54f8a4b1442198408640218cc20082035c0b51c1a38442838e0880cf0fb4243402780ce01ac07580a3172603a4791802723a503a603580eb00ce028c07180db1dd601ac0758b93052e3a1c13e8067077a04da067c16300f501ae0358067019a03c4260406b81e201ac743806717d6033c67e80e91d2a085c8df829905224c1426040cf80d63a1c03380e317d6028c12980da80d701ac67e80e91d2a033c1458c411d7103e6131821d08e646fc0e393aa819f033c0358cfd01d23a5403380e301e203e4131954081f303c4067806b19fa03a474a8067004e3ba473d8baf101e200ca6893f3049653fc11d40f180d633f407480f91d29033e0358cfd01d23a5416780f11d46033c13e806901c607ac3df882d037e5ab476f41bf804e535477440f180d633f40748e9500ce038c5f5821b01e23b1423e89d3059236da078c06b19fa03a474a8beb00ce086c33d80e307c206fc36282c918ee120425e80f0837f033c13e8069037e079c407880d01c642544988ecc837f01ac67e80e91d2a019c0df81c12a7239ea10dc06b19fa03a474a8223019e09f403380271dd2038c350869b075e086c766878113a63b141129341037e070473d826303b9089640b88451366141433d80b284371a6c0719094819f009c071968f019e1a6c84a40cf8bd6009cb4791b9086601ac67e80e91d2a019c5f580cf048a4eac98f41379cf608ec25d40cf80d633f40748e950bd6009cb4791b900ce2fac13480cf024a120c2f040f18c7a140a035d2d100cf32646ce80f11dae019c09b864f17d6130433f8d4680cf32640788ed70c9e03e464c8d9d00ce02bc07180f11dae036c13e8beb0c9a193c32994051d0e009c0358069166e1304766968f08ba11c476283d107c6215c40a81ea80cf32640788ed71b3a193c0718beb00ce1adc98782da826f193c64c80f11dae03e63668eea80cf32640788ed71b3a193c5f58295281219dc1aa4027804e019c9e0864e80cf08940138beb00ce3ae407c8e9501d233f411f93d881f311cca5b924909060a4a033c0272782009c74a80e919fa028ca5d802700ce1b1c7754067804e110474a80e919fa019c112838104fa04dc07c8beb04a63a1c980845d28523b140358b371d9a0f441f18857102a2ebc10d8e7a84eb110435984c884a7028c15282a117f9086e9da94692256021209bc21b044e08847438ea31cf608ec09b423f81460a9c1518bfc847739ec75182f12346068c7574225844a193c06682250c9e009c22093c2844b4f04013c23f004e0b1c5c9402784763a8c0758b93047e0a7c76b80f119322fac14a930108ee11d414d82cf1dd60edc7578027044a41a43d28cab0f250896112844318a205740b18de32a6235c2013c0eb172608fc14f8ed701e232645f582950e72009a11fced701e232649ec80eb971e3b5c0758cfc84772e4c1de902b01ea3baa11cc1131b7908c63328a37189229ea10fc9fb051108260748b76840f541c24241fd8abe1b5a0fac661089a1a1c2cb8c6709621424b0884a1093a172c2e7821101d2108c1e441e585ce07d20eac72725660c8a0e9d2d1055106d611c82770c960cfa0bdcf091e020bdc7c2417386c2358a0adc6290bb614da0a6c16305b2052601f80748283152c2a38074826704cc5b2859516bd04ce2cd859716e904b66a58aa8825329942d18a66824303dc0778cd0823b1e94008411ba3a60fdc33b912309221104990411181ca317a086c22f02f502ee9da80ba820f0274082c1531695040646d85950e1a14ec08d40ff856e0ae486240e588a619b42a991f081bb0c2c94881aa81ab20ec50d40bb8c1251bc301403d8a3e00f205bc10f22d500f63d182d905ae00f402786250e8d005e1038016816b04cc677406f819a01ba038c08f00e101b610a806c815b1084302408789b235ba040c3c5003a0f1a03fc671117901e626e83f080df163411d40658a921cda027c5510aa6014a01ec7a305b2011c2a8803d075e007402780b30b0e16ac1c4404f85b2011c317834307460ebc01e87a305ae0b54a89801d0b0210e40598065229213fc2d984fb009d01968a484ff0dee063c1ae403d8f460b6401e80470c5e09fa01ec7a3235900761e0801d2c521d4c3908065285a06ec1dd83a92186523ca2683b512a219243b6812d0ca619549438011007a065c0cd8183016a487c27183eb00f613ea01ec3bb003a1d4c1d48721218606ec1e0962900ca5234290948f12a204b43298655007a06240cf80b521a6138a032c01d07760ea41e08c610f3d00f61e0801d2c521c840dd8753020e0eec1d4806f09fa4a24a168c6100a500761dd801d0752318408381bb00a601bc01e818303124a2201ec3a9077601bc1e091e5003a318408381bb00a60ed4032831f002201e403684fb007a320c854889500fe161c29a407f921e2d742ed8087033640e201ec72501020c8c2d9850116ba38fc7d78f1d1cda0bc4105803c80f30f048f283a907760ed400e8c6100ca01fc008406585d647f41ad403f87ea189cac9401d816e0b54163803f07820ed40088079015a0eec1d482b300ca036400e80bb2ca2160c2bf836914a24124421401d8af6056403d83c1076a00441dd83a91f1a00741798da70616151c03784e7087258d200ec3c1076a) (q (ReplayFast.packedGroup 6 0x15f405680a314d102b690880a314d502a61b580a8813702441e5400ba472002a033cbbd013602b480f400b872a0b941b987530f7a0dd4ac290d900c605dc033800b077a4f84a4785de80cf0e541728362801756141ca837521b2018c3a9800b03120f0c4b7839505d60b9439080d315d1002e3de958502ee0e541ba82eb21b2018c4a982e52b0e1c8400585df15d20efc033835b0b5a18a426085051daa38ac0648acc80cf16b412491550559002e0c087bd12a60924ac28177072a0dd417580350cb6436403182e52b0e0dcca12806706720cec1df8c452d0a0c34290948d29b60f7c82982ad00160d6c31484c10606406c76a8f3901924af447b8153015a44da033c1812b0a0dd486c8063284a254c1248177072a0bac01a865b05ca561c1b9872112c60f0c9da8159030a060c0de8521291a0f7c26f86012b124c3c033835b02f608345258d9b20350f4e29d805d19e10df69ad93e10aaa4efc5a9436387a647ec1b1435d80ba2a7a0bec17d09c2073625781cd0ae10c9e88187af0eb50b0e0dd81bd007e189c5a6805283b7154c2a884db067a10640de83cf03b6013a0ebc53b14c9066e989801d176d04fe31681d70bc5047e09f875f023e51540f892ca8333410c28e8b04806300c4014813d15b5057e2c98c7923ba1e3c1f98381098a057c1748a310cc253b4522415f8b2e0bdc3c88a2c82b740e466e902b08ce09541be4047837a011a02cc2e506b9011e02c819b0306056c023879924d213ac247404782b6066402c815f01021544023415f82b6065c0cd84f70f46057c24382810991057e0ad87390f460efc0cb81830336066400e8059282a13ac247857316ba0d6c7d4903720463f447348cd91ef61a9c161415b8616065c0c1819b003a016427b815f0aaa4f443578ab509d6056c2d9943d16ba2e7c15c959306290ae635781fd17662d5c5e682b882b74f440ad853522ad056e1df801d0f364ef42f380710bc24ed4015864d0556036ca2f815a80b3066402c42a395ca15fc1514059875a00740af8059064e147c68143278336065c27b8327184e121a193c083282a331c535411d8b66578a02cc1830336065c18583a5075a007427b815f27ea578c1938555176e016408e432796ba0c2c27b87290aa2014c0ff832700b3016400a4327997239647e88f871eaa3ee470c80ef08d251940a38be30f8901665ae85af00b23ebc7368e3f1ffe40e466e820f028e03bc12a846912da41ac3e2841b10620c9c2aa41fd83fa340a1eec271198e253c56842a784e214e40418cc7129e2b4c1538ad70e0212b21e9c243247d0f460b1858082d3110c0b48052879f00743bd40e1a0d20382096d06902590f368348b6082b741a40ad411da0d204721e4d06908c10f1e8348b22878b41a442143c1a0d213ea1ddd0692ca10ed68348b7a857f41a415f43a9a0d258f21bfd0690f0d0df683496cc86ef41a45644351a0d20d421b0d06908250d6e83485da86b341a44be4355a0d22b121a1d0692cc50cfe83491a8865341a45bf4323a0d224ca18ed069125d0c5683487a4861341a454442f7a0d229f217ad06914710ba68348a9285c741a452f42e1a0d22a6a164d06915410aee8348a4c857341a45ac42b7a0d229ba153d06915a90a968348a22854741a457640d9a0d20362150d06909f62c3a04dc42d085e026a14fcc550ad22c3a14ec21b01b90a6e6b58e3e82f705ec5a84299949e0db45124297889a498446c88d12cf22062051c58501450a562bf95b711b2218443886610b2e12c486786450dd627c2050ccdd053a34da039c84b10c22274334822f0f661d24341870b0c1a1444a5488dd1a8a54dc396929f05760af41e980a12bb210840aa844f00e50a4e8348aa8852314ec386887911963174287428b85c60b841bb427f8e8245240234269882a107c7ba85b91eed094e32d865308b2115cab984e304ce139437f41eb82ba07aa11fcfe71fda16fc75d423b89561a442d34231871e01963a9833d0e360192072c58501c90196938874100ca2bda112c587116a0ba4173860e822341748e98111139617da111d345066902ee82e83ef0175086e39390d4841340e481584631ffd07ae38d944c838f1a146af86a88383239c332936881c32a4c6ab8aa88147114c08d405d81c2297402e9587152101760708a5d20d22a943d0866101461d84468911b00ba2a9c2cc90f702da5612070c05d154e41a455287a10cc2028c3b088d1209623644308941150e1a14525848d146e0e3406b8a992c9a4502051c05d20d22a94352857f0b06071c5488a6d14ba136c9238a4b02da0da4051837b023901768348aa50d4a070452e805d0afe160c5488a6d09b6491c0b681b3014501760e08a5d0d4a41a455287a10cc2249c495876111b2234446d886910e2218488d87b103d61c7c53d84b10a1257ec0fa8211152216a4270924f2b1a565451b80e1046229b42608a212b5a11ac83b8b9d06f6174c00d84290412017430b41eba0d22a943d0892712562a1c53d81e78cc21d8446d87b111b22184258859b0a1257ec46985cf042210bc29e95d2838341a455287a10cc2071c0e08760838f15ec2bf8329152107061c59069154a249c49588d911a2236c438886122361ec453d81c102fe2a442bf81f483830dd48399125046228820dfd069154906ce1bd8260826f098c8df410d843a) (ReplayFast.packedGroup 6 0xa4184859b02f900a61c78587293d001600282e32b0e0014171802906b60bb41c5837505d62c42014c2e9000a0b8c4438159059205bc17a8689063a0c8c01482b7232245d426a84d302da027c69d838b20e60f22014c2e9000a0b8c443816f05ea0bb42c682a5045a018c0be400581920ba40028309099e0564164808304561d3c0b782f50d12163415d82df0052021c0b680f1054a199435688b1164a06fc38188dd02f5021e0b782f505be133c3a7888702b20b2434493630c72190459286ad037e22c4381915c805305bc0ac82c90b1a020c1a282b307920dec078806f039600a40978674800b08ac122800480c711340b78159059245fc2b186eb02da03c41d482a50cca162a002c71f045622440b7815905921364043857b000a06dc0de801d0ba214e4296909502460ea41344005ac52056416484d90e3e0014296877300c61a74b2f8498810f136438f88910b9614e429685cf02a608ac0b782f502b20b2418e83230b1a40e48118b37086634c43cc80e7037e06e42a087fd226e03fc3098063010e3dec81b869d07f908ae06482e902de0bd41198891110e05641648689056e0d6c331886522ea34ec2e585cf01da0ad4b61815322f9032644881590192172c11581bf2b960c242d491e10b0e131a115c53916490326064820182b20b241008b2482f70a4417040c9837e15ec465883d02de0bd415d82df0e0603242d4949f2bc60e049ac40c9837e05641648309010603248b0922d0c1631d20b7c15905921a840bd82b70e42545c1cc85930966090c171874f210e06fc0b78309010609e4174817d089217cc11582e1112253bc82195cb07ae15ec916416fa10e06fc12182e30e9e0564164817b056e12cca8b85930e421a8413e831d064655dc0be82e906b605bc12685e50ba60b820b7c68708921d3c2598663110e22448c891750b9e172c375816f0a82150c5a5839b10da21ac43388a7115a08bc284826b2c4908ae22486630bca08ac170417b82f60c24122951684870564005417b82f60ba42829087244905ee28286a10ea605ec390839704862b0433b865c82f705ec1714203aa920b820bdc2bb099e1d342ab850502b20b248438391037e0f4c12f88b305c10566352834281ab05f435285b3096203541848a8b0e9219845b1910b1502478453284c10b063134126846e81ab05f435280d50dba1b7c0ac91e1098205ec3828a4f09620fec51f417b8b3612c434386a505ed056606a817d0962056414982e9089a485c9c0835b05c20aec381923b037d056606a86db02fa1c140ac8a45149e232451f41598cc2056487a8a950296474c4578c5682b3239c430817a81ab1a940be8203051635ec54a89412c460d6c47187af02b2291417680d485170ca42cd84b10d0e1a94191831d05260ba4b118711099e113490b88e711c64e042b3835b10e20b84250849d013a100415d833918c622e416f828a867348ec18a420382fa166c25886870d4a47842608c4f189a080c17bc293056e588c33184492d26239c815864705c221c443083150c8a127435482f507f21c5a101d1e10d0e080c4a0893b126e079a101c6610b0629c4ac38987147e0da41ac417d85ee05f4101832714e60cec53f83390b6625048f0858314c50cee10186a5001601ca19cc20302fa0bdc53a857f2b6e2344825807314fe31e458089e70efa05b453d83810cd5080e1018327ad4201ca101ca7914e605f403982f704c229fc9d2820282fb05f417b4203ab0e29d2039c2f700e605f63828a4080e705f4abc8a79071e0bdc0ac88d711b6212c3d8807314e6020c5928a7b22c2182c30691d314ee298c31492430b0657b2039c8db0f62294c0398a2d04660bdc0be957914f219841c78911121a290436a816d272629d42bf820314ee48f434e924312e229ec39a8a63048b163435e420382fa29044688a5300e628b4119838f05ee55e453c86610daa05b49c98a7511b21d2434794a914c6111c0e6c58d023501ce17b817d2af229e43308a531222243413e908714f61c040ac88d911ae2344430884b039a4584539957714ea29042bf82df06d2091453b86832c86144460180730d5215042a18203097247fa0e6c17d210e29ecabc8a790c16183419c417d85ee29fc5208705064e28b41c6817d14e616cc9d28a7509b6161cac681cc82fb0c9c516817d048a29da193ca5305ee29fc520836905be2634378859318f2199c8f08a62848b136434f81fb2612410c21b840f0a661964122854482fb29fc52982f714820da416f87050e1e1a2c4a6922b145a0e040be9141273a238c33086690cce0c9c53c8a1914c6426453a417d8b2631e4af1858702f90ce69848a76860728d452d95a51491052e2bf91030f5e586425a40518b5a01442d840f59dc2408407a8b53032a069c0d487c91b7e335c0a58abd244e3fe2172c02305ca3b6c6ba8c9d19fe52443eb87dd0f9a1f1ca2984ab29090b960118ab31822512c6d542ad82024a7206fd5c301be57ea137c9eb23ad071e330860d0e0609bc0e385c3095909261a488e306d218fc8a7834c848f1bac37390d082ef254cac28249048e05dc15642618e42522a106cbdf143d05ee9bb8c6682b319848eb966f2b6e0d942bf83c1078a09845289361147d034e2c680f081930d74164837f06120b8417b84b12d3a14ec15b886f244a0ba2056c53b0e02))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0d3802a808706341ce83af063e0edc00e801500820dec0ca8be100862d749da8bd70535010e08591e1282901060ca8b2a807300dcaf44035802a01d401e86af00e100ae595858117c1005601583b7075e0e7400e80350072010400a8fed0086151c04d83751291010e2a58039806a0edc00e8389010a00d41d783b7003a0e240858039059601fc0b2802b00ee0d7201cc3b7003a0e7411f8389165600d401583af007205943a38375032a25240af90ed06b900e657c8035876e0ebc1ce801d006a2cac1c481a7199e01d409d81d4806b0b5c16c82cf005614141db801d006a057489f8c791c7e3bac69b80e7159900d62c0917b227e17a4193402dac7e2f82015c39d005613841d780350af200b422c8c72806b00d416783b7003a06440ca8c9117c100d601a818d034e42e201ac039003a0edc015803500f6478403a8b3f170500d62a3803480730ebc00e802b19b500d6666852e8057578c393813b027a0edc1ce8191003a116422b856b006a2cac5f081ef0b0100563c68aa2800300e400083b9030e04742d98b5d18ca059c0418001262606f41dc801503d62ec2000c0390b66059c0418043262600ac00a80810f4606f4a0a858d00a607fc3948039008e007409f8b5d011e07ac0008d9f1f0e38644cf82232921000601c804701064c4c0b381bd00a6010c3d194150b1a04fc5ae845d03fe1ca400e802b000236546c58d4f01ee0cd4416882f0fc645e40778c7b030a08e46ac40018072020c9898167037a014c02187a3282a163409f8b5d08ba1ce40ff8729002a007401583371f1638447a68fad29221f5c3ee87ef0f8e21540778cb3030a4f1c72a8f911b2210a400040ef81de2ea2047cc07176a30c46d78c1a808706f40b38083262600e4023801d005603ec02181890342067c2c3858d0b5a2d74047404382ce06f40418053023e282c08f8039008e020c9898167037a014c094813f16ba007407d81ff0e5200ac0a18043042a461c1dc815b0072011c041931302ce06f4029813f16ba07fc3948015003a00ac0b081851946048413882a282c305840b9938b066e3c2a0b9cda51b1633ac67241619f1634547a6866f1ca9056e5aa9535066e2d9a0a1c083262600ac00a831f005607ac37d92ca823f011c041931302ce06f40298015023e050c9d693d9175a2ec20a1c015010606f40b380532626047c0158ba4827f12bc8ef864d027d04a601c85b2824333647bd8fa91b8250d47e8408f8c52148a041c43b087e110c01c8015037a007401581670aa2023c18a8081034206740c385b3198e0a0408e8083057204a45ad408f837a059c01f4039807206f401581672626014c3cc871517f500e601580150876110c04785e7277a00e2036ca1f06d6296a01cc721173100560a18551002a050c38a81bd075a00ac0b38bfb00a500560a1872900da0e7c1d6801d002a00e409080470b6636bcaf18b5d1b91048603683ad005604820a1c06d073e0eb4023801d0056050c0cf8587071e16bc5ae85fe82870e3c0a19313086a10ec0b3943b00da0eb4023801d0b660054af1820f16ba372481582091ffe127c80b414380da0eb4015838f024316ccaf18b5d1f5d020e04181770b0e020c647817680db011c01581892da201b40909313087625744aa832482431ca403696d1030a0e7c1d681bd008e00740158aab002a00e40a180ef04aa04840ad8d511c2a2aec9e4415b85060b1400a803902862aac0ad8c1d1e562e4468b94e72415056e12a80ef179205846c08b9119ce0cd4905883304fa208a0a1cca918fa321c2c78cb482430eb41cf803902130e1c1e0406d871a06f40b380430632042402383ad0312059c9d696d1030a0e7c1c0801d262650ec0cd843b050201b400a894f07ba048418386a7054d04261d681bd04fd03ee3d181fc81ef051c0a18d94805700ac21f81090c6100ae1d28167036e0efc00e86d70402011c00a802b01f60ec40e082af26260ecc8bd841b02b63f847f789a91b4e3f6c07b821113c2387c186952527d23cca0adc16700720ecc157917b02b64c4c21d8047003a1b5c0b983c102ee136c2c383cf12aa2574644806d11a905de2d78b5d1765056e00e801500b24e14ac38177030a06242d78b5d02b505ce00e801512920d1402c93852b0e05dc0b98185031216bc0ad41c18682089a07dc33d04020efc0db9313087647e44a8402b87620efc10081b7007200ac989843b23fa4ef41e0402b877e00e400e83a504320aa415580fb0682081c01581c084330864113c1bd009d08062a381bd0c61070613983c080570aac65781d304ee0774015946a836f089c0de816882f70014149416f86d62f7a0acc1bf05260a9415d870906cd048e430850902f90326a6e80c881ff23040be40f1800a0a4c159803d05921a140e0962281930b2493b80a3800a035204fd1d3056d003e2c384fd191206340074087845e0a92031d37d056d00160028861113a21c40ac82c902de0bd4344838f040206fc0be84b100c65894afd8635056e18e404382e90b2e1284142953d05c2490c12285ac810f001443081590592018c0be962501460ada031c159059205f42588201071e0014430887102de0bd4344860b06fe556c34e924307f2164c24e93890c72113415b850905d20e9c1e4400582b20b240028029896205f2002c00500520ba42cb817c8053) (ReplayFast.packedGroup 6 0x8147768e8b0c3249b201cc57f148900b61e0801080130eac004839d02120042004c009058e44fa004c009002e00f40a882d305a2092c1ce83ab0022007401c803b1a0200b4073818b037242ec022403b83e6054401d82f104160cc4416882f106a04c43f1880300a6010c20d80130f6e039c6de8cf280870bc410581d08073002400b803d04960e741d580430021002618b8017007a0544125839d075600441a9800900720fa46bf4009802e0eac1a9803d05a60b44125839d0022055c029841b00122fd41858313043500260a8803b05e20cc4417880303a24ac400493fb01ce03b46858057195100f61258017073a0eac00883a3003a2fbc73f82f10416011c189831706363a2c01e96eb25623b84401815504b9011e00b83ab003a379c0a38e7f04160e7400882f104960cc4416882f0fc6200c0e880131b79011668096bf1949010e0a8804305e2082c198882d105e1f8c40181d100264d246de8d50808737cc6808d7f01ce2e8201cc2f1066220bc3ec8803007100f673f8e8b1aea11b46a692b080730744958801327ce3602016ce7f1be634041148e4e802f0e8c1d58039196a040c00e8ea7073a00441c7803d00ae345c07381b90fee1fe43f187ef0fb2005c70a804505aa098c066802d1e0a022c6cb818b034a395c5a985d9008642cc035404587460eac00b8e15003a3a9c01e8039196a015c68b80e703721fe43ec87f70fde1f8c3e680451f5e011c72b85d9257216843bf4047831652446cb404587460eac00b8e15003a3a9c01e8039196a015c68b80e703721fe43ec87f70fde1f8c1ce8011071e010c72b818b1b2e2b0c245850506a205fc2da40438bb258b43bf402d87460eac00b8e15003a3a9c01e8039196a015c68b80e703721fe43ec87f70f9a040c1ce801105a2098c782808b1b2e0f440c581631f42395c8bd941f1f2d005e1d183ab003a3a9c01e8039196a015c68b80e703721fe43ec8c1d073a004400b802d284a0e1c5f380451cad00b600b83a3075600747538039196a3ebc01685bb1f423eac374848105ae15b200bc3a3075600747538fa7002e16fc7d7401787460eac00e8ea7007a00e465a80571a2e039c0dc87f90fb21fdc3df885b073a010c1c38e571d4e004418b8f2b002e0694022cd97017a0f041318f04802f06bc5a9815702320c2c0b2948d0a0a3ec400b8f9680870eac1d18fa7003a3a9c01c8cb5032617147d5403987460eac00e8ea7007a03b41ce8011216e1fe48bc80390496042201ecc1d02a607245568be71f4d00e69ed80b91cae0254b5e8d16806b087409b4027a7b2009c3ab864b0cb21d545ca8c3b17d630c401a9633179e0d1c01c8c0704ee4cb201cc6fb0de6011419083bd18c900d63ab8c3127b22e5407686590c962f0499c83c1179e531c13b4027a48200d48fd93d91aca00f40138eb9193239246f18097068e462c3fa87c700724f6a01ed3d91aca06ac01e8dd3190a03b40d880430ff206e40a984f51c65010e8bc803927b900f69ec803d191632f44de834702261f9499c87f101c605c4020c09301b500f60a280ed216e1fdc3fc87e322f204d400680b90073092c1e04035a3f64f640d58157053a0c1489f83c2805b3ebc2e08ea6805729845278a250e0a05ba00ac02d007a0b5416780390082005451081bf296628da00ac0390e1201041ba802d059e0b5401580150b260d941bb889b05ea28441248669292e1a2c01a8d4880830dd401c802d002a0d942c9803d05aa0b3c5148693142a2974ac782e280730dd40158a61005a0b5401e817b00560f1c16c83af003a0acc01c8a2504b2073ca448627026204ec66d4039805a0b540bd82cf005600545128377147616bc08e86690db100d63928888805f03942d5402d805a0d741db802b002a0ebc8d685b2805b0054394837506f600ac2c982b3005a05ec15282e3059219940ac907905ea239c43090ff0406093a016c02b05660d94380802d15461984b37812311b100b61b282b3002a164c015837b005a1c043848821002a1ca41ba83b7075e0e7400e836506060b2c1668b052086149caa2909519e203d2016c701005a2a5c5518a1f0e161a2c9d0402d891219842889497153900ae00a83b7075e0e7400e82b306ca1dd48ac802f0e5205ecabc803500564744044913f277e452c0f98c530a36149c5a9939923ee019c0d48151065a00b2015c36505660edc1ce9159005e1dd40bd8729075e0decabc801d005614ec629927d22ae0df404493bf0b120dbc3149020806b29242888a46805f55e41ae83b7046100b64a2803923ed00561db9629002900ae5428511150500561db801d002a01040158b2b034e06a46cc932b1dd639b45078dc8805700741ce83af076e0054016932b005605749a6802f006900ae71f802b07b101060c681951656506c9958bb8805b00549958015005a0edc00e804328360102021c3b7061637241d78faf073a39b45b9837b1e3a4ed410e851910fe2e64965802f0e4a42d41ae934d011a452c876402d876e007400a802d26563baa016c39d075e0edc00e8043005600b4595838924e205ac0d4835d02ca0d5c2df90ec805b00741db802d003a0e741d783b7008600ac556831f042e00541bd81a900be4ed456781b90fee1f8c023810b282a0b6c22e94e104fa2d740504047a7a60ac44de85c11c7d00ae18f82170092)) (q (ReplayFast.packedGroup 6 0xafa004c3691491001e33095b70ec615fc1e24003802a0b3c16b8003001200343118011190600440048141001a001c26c83bd0e4e14c4660843708660144367945e8023001c16a8011077a4a6c016401180060204364801d275e003400380090026050416a82d9253600440d887730a4e111485f945f0b6100462c385b10541003600382d705b2000c00e8075001a01f40ab80810d9206ac0d7858d06e25222006c07505ae0b6400683bd00aa001c00182d5003a06ac0d7858d2a22029c008835f07810036004801d1b0d001e16782d92416007416c82d7001205040068007077a008c00b852716a6063c0c982e480471b2c36286bb0866597402a858d2c565a0200bc38916561b2c36286bb08661634b2e4007800600240a082d5003a4ebc003817f07820a7a003c003003a00340048141059e0b5c16c80070a4a149c00b8023026201d4311873e8047140c66d8430802f007400482d9031e336c0a440078006020436486b9003a0c049d7800d0012050416a82d70ee6001c2c6845b0cba5184a44400d801213640a08003003a004c00693af004a005c01140258a5e0c3c296402380060024009800d0d9a0b5401640138f36463a006c01d0012050416a82cf0006004c006818f158e31541da8354801b003400bd5870b61004e0068009028216c42b49254801b00240a084d90e4e14b2004c009029a0024006801309e6564a009c009001a0b5416c801d23a6425a006c2d705b2000c0b486c901010026abc80090b0e0b54001800d00ea04c400b82eb10fe2d742d782cf000600740138023077a1b3436480eb0025008e00182d90c62020200bc00d0012161c16c8003003a16bc00b8631275d005e00e82d50541004e58780250bea0bcc3e18d410581003604682d9007d002600e95790165000e1c7839d07560e0400e8011002e0024001838d070e003418583c101b20b4c16a826301ba06ac579808d02ba05b42bd801300460f145ae8892804715a42c484cb0711004e15d80c905c60bd418482ef1a8616743b8400d870e00241ce83ab0022003413183c0801b000c09d831b06260e1c1c68317002e0e741d58011071e0e0400e82b30782036416a807b08360034011801324ee0d72011c8ff06d22412009c7090026292447d8a3d144e19840f08bab148e182c206860680270da452d81c714b2103430e8606801b0c7415d832301920b8c0df82f505920cbc19687090d2643a4473881b051e0344494829d226e2fba001c0350012008c13182d5058e092c00e83ab002e33e410e839d00220e3c01d892900062fbc64e8cff006e025405c87c50fb61f9c5b781391aea14140068eed0026483c2fc946f07b656fa009c443019d003602582132a8633ec76d83d11dc1000e02582630496004494587f70ff21f8c3df87d916de00345cb8c7d159a36f40018013007a32a40e28311063201041098cdf19961bfc27591e280832e5c89b80c10a7e5bac66b403d8a0a08140f491370bd60ffc20d8417199100363fc91790fee1f8c05c800d1b7900ee004802304ca098c1d5803b007a03b44908b971ab500f61d580090046098c00e803b18d201a4b5e803504b60b4c163801719f208741ce801107462fbc7268edb016e044c6ba945701b60f44057827523ed00eeb5e80350012008c13182d3058e092c00b83ab003a00ec64e8e4d02264f6c8b68dbc807700ec99c8c8c80774a2c3fc9179008202e201ac0090046098c125801d0756005c67c8de7190e03b40dc87f922f202e49ee80951baa5af46794023875600d41c68023227e33ca011c3ab003a00d46f38023190e03b400b8cf903721fe48bc803b1bf2081402680372bd2106c04a8b0b290a1174254965b1c6100ee9da8008806b00249da8017007608141098069006a0e34011800907563d1465494b71e7a00f4685928b012a1fe48bc94670bba3cd201ec3ab002e00ec102838d04263d145ff8009043a03f416d86bf0d6a40fa01dc035071a00741d5801719f2002410e839d002200ec16d80e325161fec418803d066100ee01a838d004600741d5801719f200ec4949645073a0eac008803d870e0d4201dc2d900124fb443f4035871a008c00e83ab002e33e489f801d0756002400b8035040a4ed47454035803a0eac64e8037125200d476d8cff012a012c0048017073a004405b8d7500763bb401e842b084a3b8427b8ec8807b00dc3da917928ce1774764403b803a0eac76d8c9d19fe24a401b80170746182c2169543218e1f148fb948509ea2c9a01ac04b0012087400b839d075600441d1801d021652dc16d8eed042602dc6ba814d1dc247dc21790c680470e34004803527b20eac01d8017073a004401e8bc301f24e0c9368df9040a38c400e80230b8e053471d8d5103260bcc33e9348807b002401a803b002e0eac01e80a50316010ca5b81252b25010e00e8cf9270649b45ee804b17424a2c5668ce71b0236ec3fb87fd0a0a0814a3f93231b5a435c6d9403d806a00f407c8bdd2672010c5d0814d1ab9010e5ee9339003a1f2201ecba304522f4201dc01d0756005c67c80091bce0e3401a93d9008633fc01e818b1c9a044c00b8dbd0fd200241d583a3003a00eca2b91f70bba52dc7648c391db500f60048035002e0e741d58011003a00f2021c01d0756002400b839d002200d40a6803d9aea043c8b5803b8426) (ReplayFast.packedGroup 6 0xb7c1a8834e80a70dec28980ff056d00f6ae2817c803b05ec1e6800f11c6440c184958705d200560479362801f05ec18490f502f9002646a84e3016202aa000c17b011a0254000836500fa0dec15d82a505be08bc00483092c46238c82f800e80130254000837b054a08bc15d82df06ca0234004800f807a0d3a004c001011a03241d0833d002a0aec1b2809905ea1c6c0f282670322164c03e837b054a19940bd8685107a454c43088eb01ae45041704001857602541a2808d000a05ec04983bb00fa00041a88009044900060bd8095067a024c1a283bb07020234002801d0612014c1e1800109b6003a029c17b00fa1a144bc88e710c21c6c15982c72bde0a9408682b7290603c200ec093070205ec04a807d068a0eec002817d0b3e12c4048801d00d20acc16382a50cca007c38794a705c1007600e862b219500760bd8095067a024c0dd81bd003a01f40be84b1068a0eec1c0871b00e6014c7a981f114160c8404492d12a9e0a942fb8b1e812305ec04a833d012601f4258859f068a0eec1c085390a9a153c0cc809105c20f0c38787188127028404d807d011a161c1128549127a024c0c1947b158d026e04d86fd02f601f434280a1012a0234002830912f2238c82f937b054a161c0ed800e8143026c18982e7011a0e3417a80a106121c6c2c382250a92487c13683d71981028604a82df011a05ec388859d007a1dc204dc8b50119026604a82df02f6263404bc59f02f90256046958705c5023604682b700fa028c049c5490ed1023e226817c811b05ec19f807d05d20d8422582572c4e0c2404696a105c502360bd886126fa1a14af782110cc612cc434960508961d2c04682f5071a035c17085d32bae0262046c44b0e960e0c119824706f1022eafd817c81130aac0e99274801b1a940d940098d4a0032001c0030011021614680088107459400440818586002203fc6a5015901f6a6e800880f704ac00440799112002203bcae7001101d6ac9800880e71a9461e4071a92a0022036d603001101ae03c800880d31a9415f40678d4a0dfa032d48900110186b1b800880bf56ec0044059ab92002202bd57900110156268800880a349ec004404fa9e20022026c6190011012e34d800880931a5c00440478ce60022022c6a50d450106369800880170984005403f8b2e052c88c403b8b4a2212018c58d022100563938030802705b406940098026155c3b382c90026002400a804100762a8c45b817c80770b24009857f0eca234488d803b14b60e2c5248327089a158c0b69073143e0a5c8a18a3480770b24009857f0eca234488d88d9064e12d4375803f146a1a840098327089a234401a8a1f0076325c54b930903f6090430e8532807f004c1648d070cce00fa004c2c90082011c46880451546002c0048a5a808f0b248eb803e808b0d9416480130afe446c82590f70efa05b41a3838100b2296a020c0470591005600982c9150a0124542804114b60b240098045153e005452440458082296c16480130afe00448438381146a27d45244041950a011416480130082012655193a5008f1c1452440458592199c01d82ed14d5010616480130afe060454f87a102021d8201dc03b059100562bf83690559004e0098a8f0592292438295870b0e296c00b80731546087c53581b30029009e129945c802f0e3ca4f4013804e005c54f8b7505922d942be8012802f2c745ba82c9002e2df40218b4106d20104468904b103d010e1ba85fc80830b24b5a801380262d5a01fc01314d500f60b682248077004c93240378afa05f2013c2c9004e0e3c0088a9f0e022a14524817d2b0e15f452d8a6b05be0da482481b302da083201ac37b140d009e1648a8514922a8c38287112b0e047452d816d05be0da44a6816f004e28d2016c6912089009e0068a1e804705b40b74017871e004200ac2c905be1c14824816d02de287a009c0150026163482e81d9018e4d5a009d1d320ba08840ee801507ee004c0e684530b1a140c22184b7009e032c2438c3d2d0206b41ba81ca8027004c00a80170ca6073200bc3f7002e02ea00ac0150026008c912905d23a608842fb93b50266009c319802d0b560c546328725182a1bfc277811a805b1c7434e80ba804f41748e9822103ba0fdc16484430882163424381970316068c9a5806d18a9008e00980e50266008c00ac12f0029009646b925c802b41740ec801480470b240118a1f06da2922011ca1f14920b24334802320ba474c9da85f701ca48ec0938013039e1c14012832b03f20bfa012d3190c16009401685ab152e0b24382866910763d0c80b88d911a217c42f7889d20964e740138b78805b1d5c39096eb0e85009616487050cd21d5c3058733004a133444c88e3005a258c013402d85922d7c9bf8b74804f0b240138b710e262daa013c8cd21ea2e02012c705271d008e91d801323a6182c164806d004629645848b3b15962cc446687050dc9008e072923b024e004c8e9860b20ba073c1648749004619a4117802516322c745908b130ba61a34466844d211d0096334812720ba073c38282df0479008e1648abf15d62b6456f870505be0bf441488cc802f16344aa401389b2004a00ac0610399004e33b905d23a60fdc2c687690442110c2a580530196124432b845508a21512006c38d06f60b1c00681b480231e64032400d830a))) (q (q (ReplayFast.packedGroup 6 0x12600087050cd20da43b288db0f62236443087090e222a64541807d067a037c0be4013807600bc009817c8083010400040439a92496c534404197a60172009c0010e0a4e942bf8691116e4424883844d06a20da45288a5500f6297400989ae807700bc00087752b0e528c0be8c79008215fc0be8691007501063488001143619a41b6949700862a4201dc0012b0a05b48288b01223a1c2403e8669144100e63ba817d25b2569a017c03b005e561c522402f807600e45138693005e0d94000857f0b32528c94d8a1302da59fa01dc039144e00bc0008775147a0ddc05f803b078a15fc2cc8d0f0ac2004c51f403b800200bc01c8775017e0ddc51e8a2706ca010401d8583147e011e340875100c10106119869300021d2436d86df0dc61d74ab388e711c6191c82f84470666457a01dc00106ca00ec03e800314962da447187af23ae144c51f403b800256dc468904b2baa05f201cc02f0072291c01d9293078100f6144817c807700bc1b291fc807300bc00085d30d1605f42cf914111ce23a43d880390082451c8858a44807321c42cf827d000228f41e0925b147e160c4ff9075047646c411b8104805f00e4525803b294e291c387871b071a0cf40f280770d0a1dd4000803d1426238452280470af6160c2578a3f048a00ba023c03b294e291c387800100ee1a1401e8a13012e411201ec33d00760e3438d8c3f0cf21d14163837b04f60d2c93a403b8002289c03e86610de228f401d8a3f0966160c57894a3142500ee0008a2700fa19843788a3d294637344504039800200ec0018047144e00f43338669147e284c890837b147a144c01c805a808f00f4020c0010cce19a451f925b142500f638480010e02007a01dc70900021c04019c661003f245c0be401d816a28a4a998a50802b00045389569147500160288a30800305ec00081bf000a00264c2817c800b001417196a100110016471905f02f600040df8709068a001400f82e9007600cc00288e320be239c4308015057600748ec401582f6007c19f88e322060ba400292cd056e00cc472884b11ce21840048001037e1c241c0801500ce0aec381872d0a721da200ac01500124a4c06b8665054900ce00f82e9000a0d14471905f02f600040df8709006600ee17a83bb194e1bbc01d817c806700f4002834511c6417c039838d003e0ba400288e32206239c44e803302f500f600f82e9000a238c88188e7113a05ec119822f05ea0a941c68033a526016417081df117e182c19f92cd013d007e002834511c6417c004872702f60aec16f8ca705ea0e3400f8019054a08bc034401f91c6417c0bd800505760b7c65382f500020d144738861003a01a492d9293056e0b84033929e803b0e3400a8009000205ec31d822f01ae0a94033925b00c500663aa8253009d00164738015000205ec3a5801d0c16007c0be800500ce4c248e982f5056e08cc60c400582f61d2c00081bf0e12239400f82bb01d2239c00a801905d200142ae865f008e021c323401982fa05ec3a58001037e1c24472801f003a182c15d80e9022e0b7c0b688e710e2238c00a80090e4e1414191831d0aae412415b859f23624e2404e83f907aa01c426b82e1003217b411a81c3039e0192002c17b0e9600040df870911ca007c00e860b057603a400484d911ce2274438800505d203842ad855d000600cc32886530092012c17082f502b2358403580c30a8900ce00280e102fa0054004872702f600040df87090006010425385b1093a0fe49ca8114803f0aec0bd86370c82007430585d305c24c2417a8779068a0eec004817d23a60adc36f864311ca212c4738015000206fc3848323063a0d4433c933d039e00cc398832f0e12167c2558053003e418c30881ec80671bb436f88e5104e239c438872b05f6053c2cf803323610076472884b11ce21840bd8001037e1c2400e86df0e5a1cbc19585390ba60b8400484d90e4e05ec3b482b7007a1bfc9be80490006013403c808124c60c4413d403d8ba60b845c3804d2c4a05f200ec17b003a0b84473889d02da22fc0ef805f05ea00f44738861002a412415b817d2c4a56ac152838d00b1017e0bd88e7113a007417088a3117e05b443888e5002a00242828001037e1c243a58323063a078c0be8403007a155c82482b70576112425580e90b3e128408b809d2bc100f6473889d00121364472884b002a1c9c00081bf000a0aec38185b1272d007600e823302f60e0c0b688e7002a00240be803d00da412415b84490b3e017caed406d803a08cc0be803d02f60e0c00488e7002a001417480e1089a27c402fc65f00a721c440d805f009a0fe49028084807b002426c88e51096239c430817b000206fc3849625056e163415d87032bc900760b688e710c221c400a800505ea410c1fc817d003a589415b904905d2038422684b10939007602882f4802b05ec007c69102f900260bd830902fa43d4471910311ca21dc1e68001037e001400482e9099e45fc47e835b05c203540364009801205b4002811c80130c24002800f11c6440c00482e9025a0052004c2bb0612003c00e803d0e4a0b8c471905f11ca212c0bd8001037e1c2438182df194e0bd498481fb20861a7c30585871b0a1cb429c838d22b6002201ec8e7113a00040df82e1007a238c82f88e710e20b8c0018053054a08bc039c2bb00d3) (ReplayFast.packedGroup 6 0x14527800b01b2000400a925d11b2298416f80090ba6289401595ab02da004a00ac007000a293c0058a6105be0024000858314e241240b68179005a00aa007c005000e0034553800b01b2293c00086830c1a00a4062400d800e0014527800b01b2000403e87052cde2364430833d001d002eac38009800e001454a800b099e2a2cb508007000a00040048a710cce0032004c001000a001c54a857f149e002403e80d924ba002c2678a8b099a2a9c3829377002d0036004800d000200140038a950afe293c03e80d924ba235c42588d910d22984553870b0022005200bc8d71096236444e8727000e05f42d8868d272d0056003800514e2000454a857f002a182c03a950f02f90056002800700fa2a9c0008a4f0e0a1cbc1958003010209ea008c007000a0e041c68014801b00040028007152a293c004807d14c2002c3778aa70e161c1451280a902f9002e0028007001201f4553870b00022a542bf85d3149e1d240058a6101b203a4012400b800e001454a80012946289414c866926fe05f2004c007000a00045278a950afe25dc46d87b111a2446c49b88d910c224ec43880090002001c0028a4f0d06198438296430c1a14e429d826f15161da4538400780020e3c02b801100ba0034003860d0016290c370801d1489002e02b80070d060e3c008805d0c1a002c000817d0962324c010857b0afe005c1e24007801a0e3c003801d148e56bc521401d871e05f4006800100ae004402e857d006228fa003c17d0002015c1c7801100ba1c04005800711a2446c46c8871001a19842588687003a29142bf844d0b2e12842b188d3020e00fa00ec001052a2912006c00100ae0e3c008805d0e021984005817d001a008c00e800711b22184633860d14b22a34519836904a10076011800d00ae05f434384b1003e0e3c008805d00021984005801d004e296436a816d272601fc541402780ae05f434384b1003e0e3c008805d00160004649860d004e0da4010401d8016000400e8a3306d235f2011c035003d003602b817d0962007c1c7801100ba0004949924306f6008c2d4800d02ea51ec0198369005e3f0429d8a2e80670e3c92180230b5200440be801f0002015c02e8701001624144818a55004e079a017c4b10cc20da4a4c801b1f822344ad681d680470e3c9218593003e4a4c02b817d0d0e12c4000801100ba1c04330800b000e236443888610a12319c305955b07f2327c2518a3114ae0a1cb34401f82fa000402b838f00220174380866100160f043b188db0f62234483e88d910c20014258850918ce182c30986110c1a007c13e95172612164c52c891b123a287416f937b057a0e1442387b9065e150c17c82dd0ba1007e02b838f0022017400087010cc2002c1e0876311b22184633860d0c16142434384b110e2007c5088a15143a59a4921955b050e164c954401f80ae0e3c008805d000223644308c670c1a182c33085090d0e12c4468907d10e21c040058005056a0af45148a3305be05bc9bd92432ab60e142c983f9109235e42514013a09229c2007c00102fa035463385491aa500260fa817c800b00043ba802f0076004c007801f0012295c9638c7914624c24002861b0081002600f800f00760004017870500461d94468904b006600f403e8009258e28dc38480388013002452e403d805e00ec007801f00460144019c0010e0a1d9446c88610cc2479c0198a55258e28bc984860b011500ce00087050eca236c3d888d910c21c8c0be859f2b86319c02085390c164322011c03b000200bc382835106da0da401189cb14a1008e01e8000803f00ec0178001003e008c1a88369004d008e00f80010b06003c01d802f0046009c0199293145656942468a6d0cc201f2019c01f004615eca79402da496560c21c837b00de2b8c001402786f6011c1ac4023803e00ec011803106b1008e00f87550002160c2bd800f005e1c1416f8031142e1c94a59816f145605b41c68026803f00040078013007600bc3ba83c514ae0d6c16f872518f209244c68381146200b450d866910762364002886116221a140fb400f802600ec000802f0e0a003c3878023078200cc00f8a1a806700040178013001e1c3c011803b078201142c1804900860b7c3828033009605b40b78031142d012e000858300aa285c00fc669003d010e16f92cf008628c4aef8a2a80930004022803b00460f04007870f0d16004c0178705142a295c1ac86692cca4782022c03b00460f040078001005e1c143b288d12096025c8a0404380021c1416f92cf02de2842011c00f0e1e004c01d8001005e1c143ba8023078a295c16f92cf146200b43b288d1209631e48a0402da4b60d6a011c00f0e1e00ec000802f0e0a1dd4011858306f600b41b482df259e48ac1c08033010628ac3408060806700041b4870f0e0a00ca016c75514a2492cac1868124b611ec02280608047003c387803b000200bc38280972282250c47180030f5e475c92e836506d2144c528400f812e00bc01d8a5905be004c54680010e0a0924007858314d2136c021924700462872007c03b005e000452c82491a920e041b482df131a246c48e8013151a1c143b288d911a2236c430904b0f6200b450e800f0e0e0064330817d2b86319c2588509085e173c10880f32789003e0078776805b0004017803b14b20da4024802d02f9)) (q (ReplayFast.packedGroup 3 0x24015802d001b199c538400b801613843aa945f08b2115c2a2400b800a001c0018a9d149e2a2c0be85b32b0e298406c82df001628949498a3b04660034468907d069e05b430f8007000a000445a9049154e15f4538400d8002001c0028a4f0e0a475c0188a708017092c002800700062a7439280d500f100260038005149e0b7c1a28003153a000401586d5252628ea001c001000e00145278705001603640068aa7002a497446b884b00062a2c8b0860b23a600dc5384003801e000c0048727000e0014527800b01b2000400a925d11a229842e9817d00260dec2898a710022199cad680191475004e0be868d000e) (q (ReplayFast.packedGroup 2 0x293c0058a6101b24974468911b096a1bac007929306f628ec7e88d070b1a0032007c001000a001c0048a950afe234488d84b50dd6000c54e8725144a19a411784a500f1002e002800700122a542268003153a0004a51839306ea289414c8a3b00362062004c00b000e0014527958714c20b7c000816d02f2) (ReplayFast.packedGroup 1 0x4002800700122a542bf8c79149e1c140be844d0006221c46c85630eca05b41b2929b01b1000e00380090b6205f40008005152a15fc0018a9d18f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31808 : (runProg 6 (evenMask 217) (s31808,get4 s31808 0) p31808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h90 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7818,(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z4716,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1776,Z6453,Z1776,Z1776⟩,⟨(R Z2660 u113 113),Z7234,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z166 68),Z3730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R (R Z5021 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1965,Z6757,Z1965,Z1965⟩,⟨Z2806,Z7411,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4060 u15 15) u79 79) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1368 91),(R Z5263 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6958 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4302 u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5865,Z1553,Z1553⟩,⟨Z2356,(R Z7106 u64 64),Z2356,Z2356⟩,⟨Z3242,(R Z7687 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3547,(R Z7836 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z4918 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6537,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z7266,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z193 1),Z3797,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1167,(R (R Z5052 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2001,Z6800,Z2001,Z2001⟩,⟨(R u117 Z2847 117),Z7439,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4106 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R Z5408 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2228,(R Z7015 u64 64),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7574,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4500,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1636 96),Z6092,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2412,(R Z7136 u64 64),Z2412,Z2412⟩,⟨(R u96 Z3305 96),(R Z7722 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4941 u15 15) u79 79) u90 90) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z6628 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R Z7292 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3854,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1207 u32 32),(R Z5085 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6858,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2899,Z7463,Z2899,Z2899⟩⟩,⟨⟨Z546,(R Z4126 u90 90),Z546,Z546⟩,⟨(R u96 Z1438 96),Z5562,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u48 Z2259 48),Z7042,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3100 u122 122),(R Z7629 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4542 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1652 96),Z6224,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2463 48),Z7167,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3372,Z7754,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3651,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1113,(R (R Z4978 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1931,Z6704,Z1931,Z1931⟩,⟨(R u53 Z2755 53),(R Z7369 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3881,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1244 57),Z5163,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6886,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),(R Z7482 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4212 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5723 u103 103),Z1498,Z1498⟩,⟨Z2318,Z7070,Z2318,Z2318⟩,⟨(R Z3179 u64 64),Z7665,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4618,Z924,Z924⟩,⟨Z1712,Z6320,Z1712,Z1712⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7198,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3420,(R Z7786 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7822 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4724,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,(R Z6489 u64 64),Z1788,Z1788⟩,⟨(R Z2665 u113 113),Z7241,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z170 68),Z3739,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1143,(R (R Z5027 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1971,Z6764,Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z7421,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4074 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1373 91),(R Z5336 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,Z6968,Z2196,Z2196⟩,⟨(R u57 Z3000 57),Z7527,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4376,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1581 96),Z5960,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u78 Z2383 78),Z7114,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3247,(R Z7696 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,Z7840,(R u65 Z28 65)⟩,⟨Z1018,(R (R Z4923 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z6549,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2705 114),(R Z7277 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R (R Z5056 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2031,(R Z6817 u64 64),Z2031,Z2031⟩,⟨(R Z2880 u64 64),Z7447,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4110 u15 15) u79 79),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1393 91),Z5528,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2234,Z7024,Z2234,Z2234⟩,⟨Z3052,Z7586,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z698 78),Z4508,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1640 96),Z6132,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,Z7145,Z2439,Z2439⟩,⟨Z3319,Z7727,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3610,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6656,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z7304,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3861,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1212,Z5107,Z1212,Z1212⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6868 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2903,(R Z7467 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z555 4),(R Z4146 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z5583,Z1469,Z1469⟩,⟨(R u106 Z2271 106),Z7047,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7637,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4549 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1656 96),Z6256,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2472 48),(R Z7171 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3378,(R Z7758 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R (R Z4997 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1942,Z6719,Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z7392,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5171,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2164 106),Z6904,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2922 57),Z7486,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4238,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R Z5731 u103 103),Z1507,Z1507⟩,⟨Z2325,Z7075,Z2325,Z2325⟩,⟨Z3183,(R Z7672 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z941 u27 27),Z4636,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1738 u42 42) u50 50),Z6336,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7203,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3427,Z7791,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7828,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z4904 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1813 u103 103),Z6500,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2683,Z7245,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z174 68),Z3761,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R (R Z5033 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1975,Z6785,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z7428,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),(R Z5361 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2212,Z6979,Z2212,Z2212⟩,⟨(R u57 Z3011 57),(R Z7551 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4470 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1588 96),Z6012,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2394 78),Z7122,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3261,Z7709,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R Z7845 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R (R Z4929 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),Z6560,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,(R Z7282 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z218 65),Z3828,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5069,Z1181,Z1181⟩,⟨(R u48 Z2038 48),(R Z6828 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2885 u64 64),(R Z7452 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4114 u15 15) u79 79),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5538 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2238,Z7031,Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z7601,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4520 u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7155,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R Z4967 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z6664,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z7337,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨(R u96 Z1219 96),Z5134,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2099 57),(R Z6873 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2907,(R Z7473 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z563 4),Z4171,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z5658 u103 103),Z1473,Z1473⟩,⟨(R u106 Z2282 106),(R Z7052 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,Z4592,Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z6292 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7182,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3385,Z7763,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,(R (R Z5001 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1951,Z6733,Z1951,Z1951⟩,⟨(R u117 Z2782 117),Z7399,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3930 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5194 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2171 106),Z6915,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2929 57),Z7501,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4266 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5749 u103 103),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2342,Z7079,Z2342,Z2342⟩,⟨Z3208,Z7676,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z948 91),Z4646,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6361,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2633,Z7212,Z2633,Z2633⟩,⟨Z3443,Z7801,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z7832 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4910 u15 15) u79 79) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),Z6516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u114 Z2693 114),Z7254,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3786,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1162,(R (R Z5048 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1986,Z6790,Z1986,Z1986⟩,⟨(R u117 Z2834 117),(R Z7433 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4092 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1385 91),(R Z5386 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2221,Z6995,Z2221,Z2221⟩,⟨(R u121 Z3028 121),Z7561,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4484,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1597 91),Z6044,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2404 48),Z7131,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u96 Z3297 96),Z7718,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R Z7850 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4935 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z6577,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7288,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3835,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1192,(R (R Z5077 u90 90) u103 103),Z1192,Z1192⟩,⟨(R u48 Z2050 48),Z6845,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2894,Z7458,Z2894,Z2894⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4118 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5551,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2242,(R Z7036 u64 64),Z2242,Z2242⟩,⟨Z3095,Z7619,Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4534 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1648 96),Z6176,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7161,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3353,Z7745,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3641,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1098,(R (R Z4974 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z6672 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),Z7359,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z3877,Z304,Z304⟩,⟨(R u96 Z1228 96),(R Z5144 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6878,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2911,Z7477,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1490,Z5703,Z1490,Z1490⟩,⟨Z2299,Z7065,Z2299,Z2299⟩,⟨Z3158,Z7656,Z3158,Z3158⟩⟩,⟨⟨(R u114 Z897 114),Z4610,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2598 114),Z7191,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1127,Z1127⟩,⟨Z1961,Z6744,Z1961,Z1961⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7405,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4056 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,(R Z5205 u90 90),Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z6938,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2940 121),Z7510,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4282 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1536 78),Z5813,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2347,Z7084,Z2347,Z2347⟩,⟨(R Z3233 u64 64),(R Z7681 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),Z4700,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1765,Z6425,Z1765,Z1765⟩,⟨Z2645,(R Z7226 u64 64),Z2645,Z2645⟩,⟨Z3470,(R Z7811 u64 64),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7819,(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z4718,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1777,Z6469,Z1777,Z1777⟩,⟨(R Z2661 u113 113),Z7235,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z167 68),Z3733,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z5024 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1966,Z6758,Z1966,Z1966⟩,⟨(R u53 Z2807 53),Z7412,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4065 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1369 91),(R Z5266 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6964,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2950 57),Z7520,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4308 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,Z5872,Z1568,Z1568⟩,⟨(R u48 Z2362 48),Z7107,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3243,Z7691,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3548,Z7837,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4919 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z7269,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z3800,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R (R Z5053 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2002,Z6803,Z2002,Z2002⟩,⟨(R Z2857 u103 103),Z7441,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4107 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R Z5416 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,Z7018,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7576,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4502,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1637 96),(R Z6100 u64 64),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z7139,Z2413,Z2413⟩,⟨(R u96 Z3308 96),Z7723,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3603,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z6632,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z7296,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3858,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1208 u32 32),(R Z5086 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6859,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2900,Z7464,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1439 96),Z5563,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u48 Z2261 48),Z7043,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3101 u122 122),(R Z7631 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z833,(R Z4544 u103 103),Z833,Z833⟩,⟨(R u96 Z1653 96),(R Z6232 u64 64),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z7168,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3373,Z7755,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3670,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1114,Z1114⟩,⟨Z1935,(R Z6705 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z7385,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u57 Z1245 57),Z5164,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),Z7483,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4218,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z5724 u103 103),Z1499,Z1499⟩,⟨Z2319,Z7071,Z2319,Z2319⟩,⟨(R Z3180 u64 64),(R Z7666 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z930,Z4620,Z930,Z930⟩,⟨(R Z1734 u42 42),Z6324,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7199,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3422,Z7787,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7824,(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z4726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R Z6491 u64 64),Z1789,Z1789⟩,⟨Z2666,Z7242,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5028 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1972,Z6776,Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R Z7422 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4076 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1374 91),(R Z5339 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2198,(R Z6970 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z7528,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4380 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1583 96),Z5972,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2384 78),Z7115,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3258,Z7702,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R Z7841 u64 64),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4925 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z6553,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2706 114),Z7279,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3823,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,(R Z5057 u90 90),Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z6823,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2881 u64 64),Z7448,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4111 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,Z5530,Z1394,Z1394⟩,⟨Z2235,(R Z7026 u64 64),Z2235,Z2235⟩,⟨Z3072,(R Z7587 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z699 78),Z4510,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1641 96),Z6136,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7146,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3323,(R Z7729 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R (R Z4949 u15 15) u79 79) u90 90),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6660,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7305,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3862,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1213 96),Z5111,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2082 u112 112),Z6870,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2904,Z7468,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R Z4148 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z5586,Z1470,Z1470⟩,⟨(R u106 Z2272 106),Z7048,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7639,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4550 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1657 96),Z6272,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7172 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3380,Z7759,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3680,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R (R Z4998 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1945,Z6723,Z1945,Z1945⟩,⟨(R u53 Z2763 53),(R Z7394 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5183,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),Z6910,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),(R Z7487 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z595,Z4240,Z595,Z595⟩,⟨Z1509,(R Z5743 u103 103),Z1509,Z1509⟩,⟨Z2330,Z7076,Z2330,Z2330⟩,⟨(R Z3205 u122 122),Z7673,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z942 u27 27),Z4638,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1740 106),Z6340,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,Z7204,Z2613,Z2613⟩,⟨Z3428,(R Z7793 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R Z7829 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4905 u15 15) u79 79) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1814 u103 103),Z6508,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2684,Z7246,Z2684,Z2684⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1157,(R (R Z5034 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1976,Z6787,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7430,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),(R (R Z5369 u90 90) u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2216,(R Z6981 u64 64),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7555,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4472 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1590 91),Z6016,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,Z7124,Z2401,Z2401⟩,⟨Z3263,Z7713,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7846,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z4932 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z6561,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,Z7284,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z219 65),Z3829,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5070,Z1182,Z1182⟩,⟨(R u48 Z2044 48),Z6836,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,Z7455,Z2891,Z2891⟩⟩,⟨⟨Z493,(R (R Z4115 u15 15) u79 79),Z493,Z493⟩,⟨(R Z1418 u27 27),(R Z5539 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2239,(R Z7033 u64 64),Z2239,Z2239⟩,⟨Z3083,(R Z7604 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z703 78),(R Z4521 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1645 96),Z6152,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z7157 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3341,Z7735,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z6668,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R Z7342 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R u96 Z1222 96),Z5135,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),Z6874,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,Z7474,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),Z4174,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R Z5660 u103 103),Z1476,Z1476⟩,⟨(R u106 Z2284 106),Z7056,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7646,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z887 u50 50),Z4602,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u1 Z1672 1),Z6296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7185,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z7765 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1124,Z1124⟩,⟨Z1954,Z6734,Z1954,Z1954⟩,⟨(R u117 Z2783 117),Z7400,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3938,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5196 u90 90),Z1300,Z1300⟩,⟨(R u106 Z2173 106),(R Z6916 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),Z7502,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4268 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1528 96),(R Z5750 u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2344,Z7080,Z2344,Z2344⟩,⟨(R Z3209 u122 122),(R Z7677 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u91 Z952 91),Z4648,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u114 Z1750 114),Z6377,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2634,(R Z7214 u64 64),Z2634,Z2634⟩,⟨Z3445,Z7805,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7833,(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z4913 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z6524,Z1818,Z1818⟩,⟨(R u114 Z2694 114),(R Z7256 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3787,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1163,(R (R Z5049 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1995,Z6791,Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z7434,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4101 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),(R Z5389 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2222,(R Z7000 u64 64),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7563 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4496,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1633 96),Z6061,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2406 48),Z7132,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u96 Z3299 96),Z7719,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R Z7851 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4936 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z6592,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7289 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1195,(R Z5080 u90 90),Z1195,Z1195⟩,⟨Z2053,(R Z6847 u64 64),Z2053,Z2053⟩,⟨Z2895,(R Z7460 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4119 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5555,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u48 Z2248 48),Z7037,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3097,Z7620,Z3097,Z3097⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4536 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1649 96),Z6193,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),(R Z7162 u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3355,(R Z7747 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R (R Z4975 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1919 u103 103),Z6680,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2751 117),(R Z7361 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3878,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,(R Z5146 u103 103),Z1231,Z1231⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6880 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2914 57),(R Z7478 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5704,Z1495,Z1495⟩,⟨Z2302,Z7066,Z2302,Z2302⟩,⟨Z3175,(R Z7659 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u114 Z903 114),Z4612,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1698 65),Z6309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2599 114),Z7194,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3415,(R Z7781 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1128,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1128,Z1128⟩,⟨Z1962,Z6745,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z7408,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1312,(R Z5206 u90 90),Z1312,Z1312⟩,⟨(R (R u106 Z2183 106) u122 122),Z6940,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2941 121),(R Z7511 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4284 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5814,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2348,Z7089,Z2348,Z2348⟩,⟨(R Z3234 u64 64),Z7682,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4702,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1770,Z6428,Z1770,Z1770⟩,⟨Z2649,Z7227,Z2649,Z2649⟩,⟨Z3471,Z7812,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7820,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4720,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6472,Z1782,Z1782⟩,⟨(R Z2662 u113 113),(R Z7237 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z168 68),Z3735,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5025 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1969,Z6761,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z7417,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4067 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1370 91),(R Z5328 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6965,Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z7521 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4310 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5914,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u106 Z2379 106),Z7108,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3244,Z7693,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,Z7838,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z4920 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z6545,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2703 114),Z7272,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,(R (R Z5054 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2003,(R Z6805 u64 64),Z2003,Z2003⟩,⟨Z2859,Z7442,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4108 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R Z5417 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2232,(R Z7021 u64 64),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7577 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4504,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1638 96),Z6112,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2415,Z7142,Z2415,Z2415⟩,⟨(R Z3311 u112 112),Z7724,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3606,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,Z6644,Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z7299,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3859,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1209,(R Z5087 u90 90),Z1209,Z1209⟩,⟨(R Z2079 u103 103),Z6860,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2901,Z7465,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),Z4142,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R Z2266 u42 42),Z7044,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3102 u122 122),(R Z7632 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4546 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1654 96),Z6236,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),(R Z7169 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3375,Z7756,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3671,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1115,(R (R Z4993 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1937,(R Z6708 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R Z7387 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5168,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6898,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z7484,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4224,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5728 u103 103),Z1500,Z1500⟩,⟨Z2320,Z7072,Z2320,Z2320⟩,⟨(R Z3181 u64 64),Z7667,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4632,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6328,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7200,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3424,Z7788,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7825,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z4730,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,(R Z6492 u64 64),Z1799,Z1799⟩,⟨Z2671,Z7243,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5031 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1973,(R Z6778 u64 64),Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z7423,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R (R (R Z4077 u15 15) u79 79) u103 103),Z387,Z387⟩,⟨(R u91 Z1375 91),(R (R Z5352 u90 90) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,⟨(R u57 Z3002 57),(R Z7530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4386,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5989,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7116,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3259,(R Z7704 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R Z7842 u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4926 u15 15) u79 79) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6556,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2707 114),Z7280,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3826,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5061,Z1179,Z1179⟩,⟨Z2033,Z6826,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z7449,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4112 u15 15) u79 79),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1409,(R Z5533 u103 103),Z1409,Z1409⟩,⟨Z2236,Z7028,Z2236,Z2236⟩,⟨(R Z3073 u64 64),Z7591,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4512,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1642 96),Z6144,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z7151 u64 64),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3327,Z7730,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R (R (R Z4950 u15 15) u79 79) u90 90),Z1079,Z1079⟩,⟨(R u53 Z1885 53),Z6661,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z7306 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3866,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1216 96),Z5114,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,Z6871,Z2083,Z2083⟩,⟨Z2905,Z7471,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z560 4),Z4154,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R Z5654 u103 103),Z1471,Z1471⟩,⟨Z2276,Z7049,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7640,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4552 u103 103),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1658 96),Z6276,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7176,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3382,Z7760,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3682,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,(R (R Z4999 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1947,Z6725,Z1947,Z1947⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7396 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3898 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5188,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),Z6911,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2927 57),(R Z7488 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1518,(R Z5745 u103 103),Z1518,Z1518⟩,⟨Z2334,Z7077,Z2334,Z2334⟩,⟨(R Z3206 u122 122),Z7674,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z943 u27 27),Z4640,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z1743 106),Z6344,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z7205,Z2623,Z2623⟩,⟨Z3430,(R Z7795 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7830,(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4907 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6509,Z1815,Z1815⟩,⟨(R Z2689 u50 50),(R Z7247 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R Z5035 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1982,Z6788,Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z7431,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4088 u15 15) u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1381 91),(R (R Z5371 u90 90) u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2219,Z6989,Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R Z7556 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4478,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u91 Z1592 91),Z6020,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2402 48),Z7125,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u96 Z3294 96),Z7715,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,(R Z7847 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R (R Z4933 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R Z6565 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R Z7286 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3830,Z225,Z225⟩,⟨Z1186,Z5071,Z1186,Z1186⟩,⟨Z2046,(R Z6838 u64 64),Z2046,Z2046⟩,⟨Z2892,Z7456,Z2892,Z2892⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4116 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5540 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2240,Z7034,Z2240,Z2240⟩,⟨Z3084,(R Z7611 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z704 78),(R Z4522 u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1646 96),Z6160,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7159,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3351,(R Z7740 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z4970 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R Z6669 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z7350,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1223 96),Z5136,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2102 57),Z6875,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2909,Z7475,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z566 4),Z4175,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,(R Z5661 u103 103),Z1485,Z1485⟩,⟨(R Z2293 u112 112),Z7061,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7649,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z888 u50 50),Z4604,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u1 Z1674 1),Z6300,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,Z7766,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3706,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1125,Z1125⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7401,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4049 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5200 u90 90),Z1302,Z1302⟩,⟨(R u106 Z2175 106),(R Z6931 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),Z7506,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4272 u90 90) u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5792,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2345,(R Z7081 u64 64),Z2345,Z2345⟩,⟨Z3211,Z7678,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z954 91),Z4694,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z6400 u64 64),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2635,Z7220,Z2635,Z2635⟩,⟨Z3446,(R Z7807 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7834,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z4916 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z6532 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2695 114),Z7259,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1164,(R (R Z5050 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1998,(R Z6792 u64 64),Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z7436,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4103 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R Z5393 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,Z7005,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7565 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4498,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1634 96),Z6077,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2407 48),Z7133,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3301,Z7720,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R Z7852 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z6608,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z7290,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3839,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1198,(R Z5083 u90 90),Z1198,Z1198⟩,⟨Z2068,Z6853,Z2068,Z2068⟩,⟨Z2897,Z7461,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4120 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5556,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u48 Z2249 48),Z7038,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3098,(R Z7622 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4538 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1650 96),Z6196,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2459 48),Z7164,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3357,Z7748,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1105,(R (R Z4976 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1924,Z6692,Z1924,Z1924⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7363,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3879,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,Z5157,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6882 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2915 57),Z7479,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4187,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R Z5717 u103 103),Z1496,Z1496⟩,⟨Z2313,(R Z7067 u64 64),Z2313,Z2313⟩,⟨Z3176,Z7661,Z3176,Z3176⟩⟩,⟨⟨(R Z911 u90 90),Z4614,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1700 65),Z6312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2602 114),Z7196,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,(R (R (R Z5010 u15 15) u79 79) u103 103),Z1129,Z1129⟩,⟨Z1963,(R Z6747 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z7409,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4058 u15 15) u79 79) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,Z5233,Z1313,Z1313⟩,⟨(R (R u106 Z2185 106) u122 122),Z6943,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z2944 121),Z7512,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4294 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5834,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2350 48),Z7091,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3235 u64 64),(R Z7684 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z966,Z4704,Z966,Z966⟩,⟨Z1771,Z6440,Z1771,Z1771⟩,⟨Z2658,Z7231,Z2658,Z2658⟩,⟨Z3472,(R Z7814 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7821,(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4722,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6484,Z1787,Z1787⟩,⟨(R Z2663 u113 113),Z7238,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z169 68),Z3738,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z5026 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1970,(R Z6763 u64 64),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z7420,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4068 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1372 91),(R (R Z5329 u90 90) u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2194,Z6967,Z2194,Z2194⟩,⟨Z2999,Z7525,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z681 78),Z4374,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5946,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7112,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3245,Z7694,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7839 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6548,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2704 114),Z7275,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3803,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R (R Z5055 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2030,Z6812,Z2030,Z2030⟩,⟨Z2878,(R Z7443 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z440,(R (R Z4109 u15 15) u79 79),Z440,Z440⟩,⟨(R u91 Z1392 91),(R Z5521 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2233,Z7023,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7582,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4506,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1639 96),Z6129,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2418,(R Z7144 u64 64),Z2418,Z2418⟩,⟨Z3317,(R Z7726 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3609,Z88,Z88⟩,⟨(R u117 Z1067 117),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z6652 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z7301,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,Z3860,Z264,Z264⟩,⟨(R u96 Z1210 96),Z5103,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6862 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2902,Z7466,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z554 4),Z4143,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5582,Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z7046,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3104 u122 122),Z7633,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4548 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1655 96),Z6253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z7170,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3376,Z7757,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3672,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R (R Z4994 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1939,Z6716,Z1939,Z1939⟩,⟨(R u53 Z2761 53),(R Z7391 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5170,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2163 106),(R Z6900 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2921 57),(R Z7485 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4236,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,(R Z5730 u103 103),Z1505,Z1505⟩,⟨Z2321,Z7074,Z2321,Z2321⟩,⟨(R Z3182 u64 64),Z7670,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z940,Z4634,Z940,Z940⟩,⟨(R (R Z1737 u42 42) u50 50),Z6332,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7201 u64 64),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3425,(R Z7790 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7827,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4732,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z6493,Z1805,Z1805⟩,⟨Z2674,Z7244,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R Z5032 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1974,Z6781,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7426,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R Z5359 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2210,Z6978,Z2210,Z2210⟩,⟨(R u57 Z3010 57),Z7540,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4416,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6008,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7117 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3260,Z7705,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,Z7843,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z4928 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,Z7281,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z214 65),Z3827,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z2036,Z6827,Z2036,Z2036⟩,⟨(R Z2884 u64 64),Z7450,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4113 u15 15) u79 79),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1410,(R Z5534 u103 103),Z1410,Z1410⟩,⟨Z2237,(R Z7030 u64 64),Z2237,Z2237⟩,⟨(R Z3074 u64 64),(R Z7596 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4518 u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1643 96),Z6145,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7152,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3331,(R Z7731 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1082,Z1082⟩,⟨Z1893,Z6663,Z1893,Z1893⟩,⟨(R u117 Z2741 117),(R Z7319 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨(R u96 Z1217 96),Z5130,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),Z6872,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2906,Z7472,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z561 4),Z4170,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R Z5655 u103 103),Z1472,Z1472⟩,⟨Z2278,Z7050,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7641,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,Z4590,Z864,Z864⟩,⟨Z1659,Z6284,Z1659,Z1659⟩,⟨(R (R u48 Z2478 48) u64 64),Z7181,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3384,(R Z7762 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3683,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,(R (R Z5000 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1948,(R Z6730 u64 64),Z1948,Z1948⟩,⟨(R u117 Z2781 117),(R Z7397 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3910 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1289,Z5192,Z1289,Z1289⟩,⟨(R u106 Z2169 106),Z6914,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2928 57),(R Z7500 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,Z4250,Z619,Z619⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5748 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2336,Z7078,Z2336,Z2336⟩,⟨(R Z3207 u122 122),Z7675,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u91 Z945 91),Z4644,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u114 Z1744 114),(R Z6348 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2632,Z7209,Z2632,Z2632⟩,⟨Z3441,(R Z7796 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R Z7831 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R (R Z4909 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),Z6512,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2690 u50 50),Z7251,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R (R Z5047 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1984,Z6789,Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z7432,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4090 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1384 91),(R Z5382 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2220,(R Z6991 u64 64),Z2220,Z2220⟩,⟨(R u121 Z3027 121),(R Z7560 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4482,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1594,(R Z6028 u64 64),Z1594,Z1594⟩,⟨(R u48 Z2403 48),(R Z7127 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3295,(R Z7717 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3587,Z7849,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4934 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z6568 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z7287,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3831,Z228,Z228⟩,⟨Z1189,(R Z5076 u90 90),Z1189,Z1189⟩,⟨(R u48 Z2047 48),Z6842,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2893,Z7457,Z2893,Z2893⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4117 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1420 u32 32),(R Z5541 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2241,(R Z7035 u64 64),Z2241,Z2241⟩,⟨Z3086,(R Z7617 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z758,(R Z4524 u103 103),Z758,Z758⟩,⟨(R u96 Z1647 96),(R Z6168 u64 64),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2455 48),Z7160,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3352,Z7741,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3639,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z4971 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 Z1914 117),(R Z6671 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),(R Z7352 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),Z5137,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2105 u42 42),(R Z6877 u64 64),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2910,Z7476,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z574 68),Z4178,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5683,Z1487,Z1487⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u114 Z894 114),Z4608,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u65 Z1689 65),Z6304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7190,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1126,Z1126⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7403,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4053 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5203 u90 90),Z1305,Z1305⟩,⟨(R u106 Z2177 106),Z6934,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),Z7509,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4278 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1534 78),Z5795,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2346,Z7083,Z2346,Z2346⟩,⟨(R Z3232 u64 64),Z7679,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z956,Z4696,Z956,Z956⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6409,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2639,Z7224,Z2639,Z2639⟩,⟨Z3469,Z7809,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7835,(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4917 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6533,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2696 114),(R Z7264 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u1 Z192 1),Z3794,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1165,(R (R Z5051 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2000,Z6798,Z2000,Z2000⟩,⟨(R u117 Z2845 117),Z7438,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4104 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R Z5396 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,(R Z7008 u64 64),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7567,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4499,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1635 96),Z6080,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u48 Z2409 48),Z7134,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u96 Z3303 96),Z7721,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z6620,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z7291 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3840,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5084 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,(R Z6855 u64 64),Z2072,Z2072⟩,⟨Z2898,Z7462,Z2898,Z2898⟩⟩,⟨⟨(R Z541 u79 79),Z4122,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1429 91),Z5557,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2250,Z7041,Z2250,Z2250⟩,⟨(R Z3099 u122 122),Z7627,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z811,(R Z4540 u103 103),Z811,Z811⟩,⟨(R u96 Z1651 96),Z6212,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R Z7166 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3359,(R Z7753 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3649,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1108,(R (R Z4977 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1928,(R Z6700 u64 64),Z1928,Z1928⟩,⟨Z2753,Z7368,Z2753,Z2753⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3880,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5161,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6883 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2916 57),Z7480,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4210 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R Z5721 u103 103),Z1497,Z1497⟩,⟨Z2316,Z7068,Z2316,Z2316⟩,⟨Z3178,Z7664,Z3178,Z3178⟩⟩,⟨⟨Z917,Z4616,Z917,Z917⟩,⟨(R Z1706 u113 113),Z6316,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2605 114),Z7197,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3418,Z7783,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1130,Z1130⟩,⟨Z1964,Z6749,Z1964,Z1964⟩,⟨(R u117 Z2789 117),(R Z7410 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4059 u15 15) u79 79) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1314,(R Z5247 u103 103),Z1314,Z1314⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6945 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7516,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4298 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1546 78),Z5837,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2351 48),(R Z7094 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3237,(R Z7686 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z970,Z4714,Z970,Z970⟩,⟨Z1773,(R Z6448 u64 64),Z1773,Z1773⟩,⟨Z2659,Z7232,Z2659,Z2659⟩,⟨Z3479,(R Z7816 u64 64),Z3479,Z3479⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31808 ok31808)
