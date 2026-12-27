import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 12214501430) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325167) (lf 138554572144724) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 8560226081394077073430) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1646761) (lf 3277113) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 136355548954736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 738678306463055904) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605859799080) (lf 7010609514903689986084) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298487368) (lf 1130531064717836382) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194287) (lf 8191291221909447508030) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832378011) (lf 138550008184837) (lf 14832378011) (lf 14832378011)) (node (lf 11511308765289750265880) (lf 1135039059975864378) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348821) (lf 7305631310497920057364) (lf 53332287348821) (lf 53332287348821)) (lf 2039929))) (node (node (node (lf 1335435) (lf 3178773) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 139650460008506) (lf 3825541157) (lf 3825541157)) (node (lf 1450145) (lf 9150621008329054142554) (lf 1450145) (lf 1450145)) (node (lf 123710025212121) (lf 6493992592248802672672) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 1135019267826745388) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698504387) (lf 138003474546720) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 7969849215037097885734) (lf 893027) (lf 893027))) (node (node (lf 10256777027746147745798) (lf 3441009) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 1135026964945125428) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 7969714092754625363980) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 8560262142076933308496) (lf 16175177905) (lf 16175177905))) (node (node (lf 990895282853200020) (lf 139647037456462) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638710399003) (lf 138552155996236) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 7674692292762348781588) (lf 136904298930329) (lf 136904298930329)) (lf 136905641238745))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 16643981390) (lf 3154485291) (lf 3154485291)) (node (lf 13490495683) (lf 846754801915494414) (lf 13490495683) (lf 13490495683)) (node (lf 15906709701) (lf 7010591498306157215776) (lf 15906709701) (lf 15906709701))) (node (node (lf 79174434898054) (lf 3408207) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941189365801) (lf 1135039059036340268) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 972878681226281016) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 990910677089189936) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 3416479) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 1144014369366589494) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 1044956069225103372) (lf 48933972254741) (lf 48933972254741)) (lf 2056439)) (node (node (lf 2617548835) (lf 138553900974085) (lf 2617548835) (lf 2617548835)) (node (lf 1423171021246464044) (lf 16912121934) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350171) (lf 8191075027137100775446) (lf 122610379350171) (lf 122610379350171)) (lf 16980353213))) (node (node (node (lf 335889) (lf 3326247) (lf 335889) (lf 335889)) (node (lf 26941055131661) (lf 16913186902) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035937878814244998) (lf 846759199962005526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 8191210140623480274976) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3277145) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 1144009971320127534) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 972881979761164350) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 1044956072177893432) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707979) (lf 15033171975) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802505322647) (lf 9372026953419035902006) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 8191327224318187470862) (lf 122610110881943) (lf 122610110881943)) (lf 8121147447)) (node (node (lf 11611185315) (lf 11677630510) (lf 11611185315) (lf 11611185315)) (node (lf 16980091053) (lf 1144046255204073550) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 990893083158052886) (lf 15101305037) (lf 15101305037)) (lf 2072801)))) (node (node (node (node (lf 155659) (lf 3178765) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 8855419057754612645974) (lf 140200551833775) (lf 140200551833775)) (node (lf 139653010940122) (lf 6493974574551758274586) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 1812062219) (lf 3391803) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 1130500274231050272) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 8191210142822503530532) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 1080962874132250676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 7674485122781442850828) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341934) (lf 1044956072580546622) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684845197) (lf 138550545121285) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297269) (lf 981896874993238092) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332377) (lf 8191075026037589147668) (lf 53332287332377) (lf 53332287332377)) (lf 1693419988264484920))) (node (node (node (lf 1597603) (lf 3293461) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 119860458373196) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 9372026973210245202010) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 8560027928508030550048) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887797121270329483268) (lf 3162439) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 1080958476085788716) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 1130525563267301412) (lf 44535388921869) (lf 44535388921869)) (node (lf 909411) (lf 999920074696146982) (lf 909411) (lf 909411))) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 9371954894725486215220) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 7674584201973245181964) (lf 5704933395) (lf 5704933395)) (node (lf 16174948529) (lf 1044957174105440350) (lf 16174948529) (lf 16174948529))) (node (node (lf 1318945) (lf 131950455947348) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 8855419052257054507084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 8560145015501272629268) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16711884985))) (node (node (node (lf 1368199) (lf 3326241) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 14630469716) (lf 3959775243) (lf 3959775243)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (node (lf 15637979301) (lf 8560118000500578123808) (lf 15637979301) (lf 15637979301))) (node (node (lf 1140973581) (lf 3375445) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 7896026214343152943150) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323533) (lf 855787289937690684) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 7969840217733447778360) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 3441023) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 1144014369366638646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 6493974567954688507918) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2056371)) (node (node (lf 12013838499) (lf 1144046255673950320) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 138552827101262) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 8191093041535610290198) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544902529086))) (node (node (node (lf 598057) (lf 3457327) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 131956025983066) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 1130525562327777302) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 8560181050895361425440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 3391835) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 9371927869829187059758) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 8191210156016643063868) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064576834265098) (lf 16107044871) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076653869361651925142) (lf 1116994970222968890) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 6789077440436839301140) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 12148121765) (lf 139649654702126) (lf 12148121765) (lf 12148121765)) (node (lf 16980091053) (lf 1080981565829988436) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 8191201127926667378710) (lf 1826911) (lf 1826911)) (lf 1144052860462170336)))) (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 12482887738) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819243169) (lf 8855446079352376918102) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 8191075029336124031002) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11476770955) (lf 3178813) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 1135006073687015468) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1130506871300915232) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 6789194543922755797030) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801122323) (lf 3359083) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286613) (lf 1080962874132299828) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 8191029985643268849676) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 8560226106682844512324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832378005) (lf 112159246417996) (lf 14832378005) (lf 14832378005)) (node (lf 136901614297257) (lf 138552155947084) (lf 136901614297257) (lf 136901614297257)) (node (lf 103971162662587912732344344) (lf 8560036929110215540756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16712130793))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 16913104972) (lf 15637749927) (lf 15637749927)) (node (lf 14161600707) (lf 9372063008604333998182) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 8560036935707285307424) (lf 15101304993) (lf 15101304993))) (node (node (lf 13758505101) (lf 3293511) (lf 13758505101) (lf 13758505101)) (node (lf 131403384938639) (lf 8043744281021662281772) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531386380) (lf 1130517867491098672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 8560118009296671146032) (lf 811083) (lf 811083))) (node (node (lf 963870386017198214) (lf 3375481) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6936804533563976614036) (lf 7896125297933001785398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 8191147079233580695564) (lf 14698602707) (lf 14698602707)) (lf 811091)) (node (node (lf 158336117121040) (lf 16912539732) (lf 158336117121040) (lf 158336117121040)) (node (lf 105015911211163) (lf 9371954907919625748556) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1044956069761974292) (lf 50033349713947) (lf 50033349713947)) (lf 1007707))) (node (node (node (lf 204807) (lf 3227941) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 16643981396) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 1130512368053829652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156258181284) (lf 7969840204539308245024) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 2214731789) (lf 3490133) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 9150503890549486485550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707800064226900869260) (lf 936852083230507068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 990896383974686776) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 16912539653) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957911) (lf 8265123229802647207990) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 990883187016384526) (lf 52232641372183) (lf 52232641372183)) (lf 2040053)) (node (node (lf 801734203301724323) (lf 136350985551916) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12685107381) (lf 1117012562409111630) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 8191102048734865047574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17114587327))) (node (node (node (lf 1384583) (lf 3260721) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 131956428636256) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 846761398985261082) (lf 5436416069) (lf 5436416069)) (node (lf 1108013067185733798) (lf 8191327234213792120864) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 9372062977818008420398) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 1130522267685158992) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 8191291220809935880252) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111115) (lf 2064391) (lf 14698111115) (lf 14698111115)) (node (lf 1515577) (lf 1116994970223018042) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7674539170375017906196) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 30239724199971) (lf 12080283700) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216705583) (lf 1035947767908483156) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001999) (lf 8191210135125922136086) (lf 53332690001999) (lf 53332690001999)) (lf 3260675)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (node (lf 1548465) (lf 1144052858179534934) (lf 1548465) (lf 1548465)) (node (lf 1585320401457315872) (lf 7010609509406131847194) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 13624270987) (lf 3309887) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 918828887218683948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107553867) (lf 1130512368859136032) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 990893084231794726) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12147925139) (lf 3506539) (lf 12147925139) (lf 12147925139)) (node (lf 11363464596172608782356) (lf 8855401024664405458996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1080978823225868432) (lf 6936696424625011425292) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074449) (lf 8191327255104513048646) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832607381) (lf 138552155930631) (lf 14832607381) (lf 14832607381)) (node (lf 16711622825) (lf 1008918473160163404) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509721) (lf 7674674278363839266836) (lf 123709622509721) (lf 123709622509721)) (lf 136905775456441))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 14630469710) (lf 12416589993) (lf 12416589993)) (node (lf 46734412161093) (lf 846753702403866636) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 7969786161343779700768) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43433863553039) (lf 3440973) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1135026964408254508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 1130507972423172152) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 990896383437815856) (lf 1958125) (lf 1958125))) (node (node (lf 2214797335) (lf 3473785) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 8560136003903971360780) (lf 14698569875) (lf 14698569875)) (lf 2023669)) (node (node (lf 15100813465) (lf 138553095921754) (lf 15100813465) (lf 15100813465)) (node (lf 9224218816401005428890) (lf 1135039061183823948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 6789122477532624715798) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2056411))) (node (node (node (lf 204805) (lf 3211559) (lf 204805) (lf 204805)) (node (lf 12550758563) (lf 123159664394326) (lf 12550758563) (lf 12550758563)) (node (lf 127007083520195) (lf 1130525562193559572) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 7305766425083811184672) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 1144009971320078382) (lf 11879702697) (lf 11879702697)) (node (lf 52232238784583) (lf 138003474776124) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177901) (lf 8191291218610912624696) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942553) (lf 12483354682) (lf 14563942553) (lf 14563942553)) (node (lf 105015642841255) (lf 9371954895824997842998) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 7010609502809062080526) (lf 119311441748167) (lf 119311441748167)) (lf 2023543)) (node (node (lf 10773132748219717271556) (lf 100067235512366) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12685058221) (lf 1144037459110920270) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 8191147084731138834454) (lf 15101305051) (lf 15101305051)) (lf 2089201))) (node (node (node (lf 1384593) (lf 3359031) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 131956831289446) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047094345) (lf 972862188551864346) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 8191147092427720228900) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 120960775381080) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 999920076172542012) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983751221386) (lf 918828887084204039) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136281) (lf 8855419042361449857082) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076770979996205891734) (lf 6493974571253223391252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783927)) (node (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 138553498271828) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 8191246163922941165590) (lf 69825364451415) (lf 69825364451415)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 90119) (lf 90119)) (node (lf 100617059360931) (lf 117659958689846) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 1144046255204073556) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621479638) (lf 999920073622405142) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 7379454317793767374980) (lf 3309881) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 16913399920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 1130493677161185312) (lf 15638012103) (lf 15638012103)) (node (lf 16175145191) (lf 7674692301558441803812) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 8855355988668131672116) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 5903597691702104670220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 990910678028714046) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094669) (lf 138550008184839) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 9372026955618059157562) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 7674566191972782178324) (lf 66526426882133) (lf 66526426882133)) (lf 66528440295481))) (node (node (node (lf 1597579) (lf 3195157) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 13690847308) (lf 7046766629) (lf 7046766629)) (node (lf 855787295642878112) (lf 1135033564565127258) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179345) (lf 7010501426313609642016) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887652990688889487364) (lf 3227973) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 1116987273641574444) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504331) (lf 1130525562998865952) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 990896382766727206) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546404981246148614) (lf 3457393) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 9371927873127721943092) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 990879888347234316) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 999920077514719312) (lf 16175145169) (lf 16175145169))) (node (node (lf 990895282853200012) (lf 117656804573268) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550665770) (lf 1144026463994544204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570696) (lf 990895282047123476) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641238713))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 2064462) (lf 3959791659) (lf 3959791659)) (node (lf 13758931139) (lf 1130517865209397262) (lf 13758931139) (lf 13758931139)) (node (lf 15906709669) (lf 7674674284960909033504) (lf 15906709669) (lf 15906709669))) (node (node (lf 95667176464518) (lf 3457359) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695688749) (lf 9372062976718496792620) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 1130522266074546232) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 8191327243009885143088) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 3359103) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 981884780365381686) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522516036) (lf 6936651389728249266190) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023635)) (node (node (lf 87650737709102135901454371) (lf 138553901228134) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 173726931304500) (lf 139646433132622) (lf 173726931304500) (lf 173726931304500)) (node (lf 121510733439131) (lf 8560009908611962896406) (lf 121510733439131) (lf 121510733439131)) (lf 9335178535360133824700))) (node (node (node (lf 598033) (lf 3440941) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 139652339056726) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466154191170060422) (lf 1130506870629826582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 8560145022098342395936) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 3293529) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 8855419035764380090414) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465414) (lf 138003474792510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 8560289150480558047288) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270046982567772170) (lf 15033491552) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 135801968320663) (lf 9372062982216054931510) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 999920073085534222) (lf 135804250415303) (lf 135804250415303)) (lf 8523800679)) (node (node (lf 12148056227) (lf 131953073193006) (lf 12148056227) (lf 12148056227)) (node (lf 2072765) (lf 138555109081166) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 8191183113528157863958) (lf 16980386013) (lf 16980386013)) (lf 2040049)))) (node (node (node (node (lf 286731) (lf 3195149) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 16912924726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 9150566962934502342742) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139653010940118) (lf 7010483408616565243930) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 2885804043) (lf 3440955) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 17047715966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564335817) (lf 828750299010629664) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 990906278237306916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3260777) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 138550545334324) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 5903624713299868942348) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8560289153779092930622) (lf 1974385) (lf 1974385))) (node (node (lf 14832328845) (lf 138550947823621) (lf 14832328845) (lf 14832328845)) (node (lf 12416639145) (lf 1008918473160114252) (lf 12416639145) (lf 12416639145)) (node (lf 66526426865689) (lf 8560009907512451268628) (lf 66526426865689) (lf 66526426865689)) (lf 1693419988264353848))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 123158993305676) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 9372063002007264231514) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 7010510433512864399392) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13758472331) (lf 3211591) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 1116987273641623596) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 846767996055027750) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 7674674293757002055728) (lf 1007727) (lf 1007727))) (node (node (lf 819738705199775878) (lf 3424627) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025301) (lf 1135039059573211188) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 8191093036038052151308) (lf 6107619411) (lf 6107619411)) (lf 8892402629997261095088)) (node (node (lf 158331889188880) (lf 136348502523988) (lf 158331889188880) (lf 158331889188880)) (node (lf 94905178124557991190806554) (lf 9150566957436944203852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 990906277163565076) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3391779) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 15033172052) (lf 11745468587) (lf 11745468587)) (node (lf 47834058006599) (lf 846758100450377748) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906414757) (lf 7010609512704666730528) (lf 15906414757) (lf 15906414757))) (node (node (lf 2214731791) (lf 3391829) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 9371765740242601426990) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793800333) (lf 882808887701962812) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 990895284463042616) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 8486466144289054965814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522401300) (lf 7010483402019495477262) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1728691)) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 1548475) (lf 1144031961552699470) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 7305658333195195957270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093884496544902398014))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 136354072559706) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 1130531059885998102) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365787996358) (lf 990906277968871456) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11879587985) (lf 3440987) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8855473078959908634670) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1130525565549002822) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523751535) (lf 8191237177614407335996) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627475) (lf 16644104312) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 1144016568389845050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 7674521155976508391444) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647)) (node (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 138552827101268) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 7674701301061115166742) (lf 53332690034775) (lf 53332690034775)) (lf 3162371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 12482936890) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564849) (lf 9371954913417183887446) (lf 1564849) (lf 1564849)) (node (lf 53332689952801) (lf 8560009910810986151962) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624254603) (lf 3195197) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 7896026213243641315372) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 855771896774901792) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 990888686185218086) (lf 16175145161) (lf 16175145161))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 138550545383476) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 7674539165976971395084) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 8560262135479863541828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832377997) (lf 1080976068271767557) (lf 14832377997) (lf 14832377997)) (node (lf 12416622761) (lf 1144026463994495052) (lf 12416622761) (lf 12416622761)) (node (lf 103972048106303450790821912) (lf 6789194534027151147028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16712130777))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 139651667968076) (lf 11879653541) (lf 11879653541)) (node (lf 14161633475) (lf 9372063014101892137072) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 6789194540624220913696) (lf 15101272273) (lf 15101272273))) (node (node (lf 13758734477) (lf 3342663) (lf 13758734477) (lf 13758734477)) (node (lf 7010555477762724118670) (lf 9371909854331165917228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124497688531337228) (lf 972874283179769904) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811051) (lf 7674692308155511570480) (lf 811051) (lf 811051))) (node (node (lf 963870385950048390) (lf 3408249) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 8043699250522946633782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 7010609501709550452748) (lf 14430134467) (lf 14430134467)) (lf 811059)) (node (node (lf 1297089471455625232) (lf 1117010364392734806) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029098) (lf 9150621000632472748108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002698) (lf 7674539171474529533974) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1007675))) (node (node (node (lf 335879) (lf 3260709) (lf 335879) (lf 335879)) (node (lf 11745452195) (lf 2064468) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821732469624815622) (lf 1130517865612050452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134155989450916) (lf 990895282852429856) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1135019267960963118) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 1130517868296405052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7674737348549831868472) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 11677319173) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 8855419040162426601526) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 7674638246268285353998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072821)) (node (node (lf 1351717) (lf 16912842796) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 138553095569486) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956382669815962) (lf 6789194535126662774806) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9408965512754617893054))) (node (node (node (lf 1646727) (lf 3309873) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 1130506870898262042) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720617126) (lf 999920074293493792) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 9371765743541136310324) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192783) (lf 138003474939984) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 8560226102284798001212) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698373275) (lf 2064519) (lf 14698373275) (lf 14698373275)) (node (lf 31339772813353) (lf 1144016568389894202) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 990876590349172756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130743)) (node (node (lf 56628540137507) (lf 131953475846196) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216672815) (lf 1080983764853276756) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 8191237156723686408214) (lf 69825498701911) (lf 69825498701911)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 1548449) (lf 8855446081551400173658) (lf 1548449) (lf 1548449)) (node (lf 1585320401457250336) (lf 990906277566218266) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 918828887621337132) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980291) (lf 1130517866417356832) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 8560118003799113007142) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147957909) (lf 3285391) (lf 12147957909) (lf 12147957909)) (node (lf 11363446580124630417428) (lf 9371909858729212428340) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1080987069898653840) (lf 7010483400919983849484) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194321) (lf 999920076843630662) (lf 16175194321) (lf 16175194321))) (node (node (lf 14832607373) (lf 138552156414028) (lf 14832607373) (lf 14832607373)) (node (lf 16711622809) (lf 1035940071327039564) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 990893083023835156) (lf 136903762043081) (lf 136903762043081)) (lf 16712114409))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 15033172046) (lf 15637815465) (lf 15637815465)) (node (lf 11953832472922519257092) (lf 1130506869958737932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 990888685782564896) (lf 843875) (lf 843875))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 9371927868729675431980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 1130512370469748792) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 8191210149419573297200) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3506553) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 981884780365332534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 981902380672499858) (lf 990906276626694156) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056437)) (node (node (lf 1319057) (lf 138553095938138) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 9372026965513663807564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 7010483406417541988374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379))) (node (node (node (lf 335877) (lf 3227943) (lf 335877) (lf 335877)) (node (lf 12550758539) (lf 126458199326806) (lf 12550758539) (lf 12550758539)) (node (lf 127008023060679) (lf 1130531059751780372) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 7674701306558673305632) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3178841) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 981880382318870574) (lf 11879702673) (lf 11879702673)) (node (lf 44535523106831) (lf 999902478013808700) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 8560226100085774745656) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 1105998) (lf 14564139161) (lf 14564139161)) (node (lf 105015642841239) (lf 1135033562149208118) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 990896381156114446) (lf 119311441748119) (lf 119311441748119)) (lf 8523817079)) (node (node (lf 10773132750418740527108) (lf 102266258800686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548469) (lf 138553900974158) (lf 1548469) (lf 1548469)) (node (lf 139103053766861) (lf 8560081966206000955414) (lf 139103053766861) (lf 139103053766861)) (lf 2089185))) (node (node (node (lf 1646737) (lf 3424567) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047159881) (lf 1130522264061280282) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 6936804524210208047140) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 918833285265195060) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 138003475005528) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 8191246185913173721150) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805797013) (lf 1035922479140667399) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119897) (lf 9150566947541339553850) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061472918) (lf 6789122476433113088020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 88859811120682653817520134) (lf 102266795671606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325179) (lf 1144037459110920276) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 8560181045397803286550) (lf 69825364451407) (lf 69825364451407)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 126456051843126) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866551) (lf 1144050653250650196) (lf 140200551866551) (lf 140200551866551)) (node (lf 123160269373654) (lf 1044956069896192022) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 1006739467) (lf 3326265) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 139654083887216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 1130494776672829472) (lf 14027399365) (lf 14027399365)) (node (lf 16712016103) (lf 990895283120865316) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3457383) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1135019268363616308) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 6493893502061884063756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 8191327250706466537534) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684845205) (lf 1144008871808172039) (lf 12684845205) (lf 12684845205)) (node (lf 12416639157) (lf 1144052856300486714) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769431) (lf 7969714097152671875092) (lf 66526963769431) (lf 66526963769431)) (lf 66527500640313))) (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 13690896460) (lf 3825606697) (lf 3825606697)) (node (lf 1597507) (lf 9371981937213971415130) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 7674584212968361459744) (lf 15101321433) (lf 15101321433))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 138550008463404) (lf 105015240155303) (lf 105015240155303)) (node (lf 981896882577490058) (lf 1130531060557086752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893003) (lf 7969930279830390702118) (lf 893003) (lf 893003))) (node (node (lf 10256777044238889312262) (lf 3482023) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447589) (lf 8855446060660679245876) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 8191075021639542636556) (lf 6107603027) (lf 6107603027)) (node (lf 16175145137) (lf 1044956073788506192) (lf 16175145137) (lf 16175145137))) (node (node (lf 990895282450497676) (lf 131948912214021) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94905178124558541550665754) (lf 9371909871923351961676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 8191201126827155750932) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16712016089))) (node (node (node (lf 1171591) (lf 3244321) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 17046683726) (lf 3959808043) (lf 3959808043)) (node (lf 13758963909) (lf 1130488178797658132) (lf 13758963909) (lf 13758963909)) (node (lf 16443580613) (lf 990893083829141536) (lf 16443580613) (lf 16443580613))) (node (node (lf 95667109314694) (lf 3244369) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695688745) (lf 1144052855360962604) (lf 62125695688745) (lf 62125695688745)) (node (lf 130306960662733) (lf 138003474743352) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 999920075367235632) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3383707) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 1008906378532257846) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522515988) (lf 7305586271203111387150) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023603)) (node (node (lf 11208532131) (lf 138554572144645) (lf 11208532131) (lf 11208532131)) (node (lf 173726931255340) (lf 981902372551442510) (lf 173726931255340) (lf 173726931255340)) (node (lf 121510733373595) (lf 6789140491931134230550) (lf 121510733373595) (lf 121510733373595)) (lf 2089087))) (node (node (node (lf 335897) (lf 3457325) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 1130517865746268182) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805324288199) (lf 990899680899006496) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715085) (lf 3342681) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 9150566940944269787182) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 1130525565012131902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 7674701321951836094524) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270064574753816586) (lf 15435874309) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7010591510958326464662) (lf 8855355991966666555450) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1044956069359321102) (lf 119311441649815) (lf 119311441649815)) (lf 8523800663)) (node (node (lf 11611218085) (lf 136351119769646) (lf 11611218085) (lf 11611218085)) (node (lf 12685058221) (lf 1144050653250650190) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 8560117995003019984918) (lf 16980353229) (lf 16980353229)) (lf 2040033)))) (node (node (node (node (lf 548875) (lf 3244301) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 139650191573046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564861) (lf 1135026967226826838) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 7674566195271317061658) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1135002775152082988) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 1130504672277626912) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 999920074561929252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 981883680853753908) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 6051198665889813790732) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 990900782826569796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832607387) (lf 112155823800325) (lf 14832607387) (lf 14832607387)) (node (lf 12416639129) (lf 1080976068271784012) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769417) (lf 7010501419716539875348) (lf 66526963769417) (lf 66526963769417)) (lf 13872496543862660726840))) (node (node (node (lf 106501) (lf 3162391) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 131955086458956) (lf 11879653543) (lf 11879653543)) (node (lf 14161584323) (lf 1144052858447970394) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 7305658338692754096160) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552835723) (lf 3227975) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 138550008512556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124497688531386436) (lf 1130525563401519142) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 990893084902883376) (lf 909387) (lf 909387))) (node (node (lf 963853893275631750) (lf 3539315) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 1144052855897833524) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 7674638245168773726220) (lf 6107586627) (lf 6107586627)) (lf 974947)) (node (node (lf 1297089471455625232) (lf 16912121861) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648923) (lf 1135026966555738188) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454455960) (lf 8560226080294565445652) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 9187586568371679461560))) (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 11611234467) (lf 15435874388) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 1130506870495608852) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443285669) (lf 7231970441589584003104) (lf 16443285669) (lf 16443285669))) (node (node (lf 3288473615) (lf 3424597) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 918829987132964910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 1130511271226540092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126030764565676202) (lf 7674701319752812838968) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 9150548930943806783542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 7674566188674247294990) (lf 1761367) (lf 1761367)) (lf 1126035163149123762)) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 16980091067) (lf 1008926169741606990) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 7674593214670058078230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544365527102))) (node (node (node (lf 1187975) (lf 3211569) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 16913219674) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286983) (lf 1130491477735243802) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365787996326) (lf 8560226086891635212320) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14027071633) (lf 3473755) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 1135033561612337198) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 972891875365814352) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 8560172059089269456956) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698111123) (lf 2064389) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 1008908577555513402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 8191029990041315360788) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 1144031961552699476) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 7969849206241004863510) (lf 53332690034767) (lf 53332690034767)) (lf 3195139)))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 1564833) (lf 1135039061854912598) (lf 1564833) (lf 1564833)) (node (lf 53332287299617) (lf 990888685379911706) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3244349) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 9371765739143089799212) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 1130507970812559392) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 8560081975002093977638) (lf 16712016073) (lf 16712016073))) (node (node (lf 10182981044251920580612) (lf 3441003) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 8043744285419708792884) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898653896) (lf 6051252709085342334988) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488242360368) (lf 999920076709412932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14832607393) (lf 1080976068271767559) (lf 14832607393) (lf 14832607393)) (node (lf 12416622745) (lf 963882476215369804) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584074776) (lf 990888684977258516) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16712130745))) (node (node (node (lf 1155205) (lf 3293463) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 688206) (lf 12416524453) (lf 12416524453)) (node (lf 945866985711370435) (lf 138001326563388) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709622460577) (lf 7010555469509138186272) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8855419034664868462636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 1130525564072607792) (lf 114912724082885) (lf 114912724082885)) (node (lf 614443) (lf 8191201142220318539824) (lf 614443) (lf 614443))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8855355989767643299894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 7674692288364302270476) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 1297089471455625232) (lf 1080983764853276677) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029082) (lf 1135033563625603148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002650) (lf 8191048005539336503318) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2072827))) (node (node (node (lf 598023) (lf 3309861) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 17046683732) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768226848774) (lf 1130522263658627092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134156257886372) (lf 8191201133424225517600) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 5435957261) (lf 3408215) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 95663149400110) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854107422429315212) (lf 972880880249536572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974509) (lf 8560181064089500958776) (lf 1974509) (lf 1974509))) (node (node (lf 14563877013) (lf 12080701492) (lf 14563877013) (lf 14563877013)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 990888684574605326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980549813)) (node (node (lf 88253503491431971867082756) (lf 139649520484396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 1144034160575987790) (lf 12685107373) (lf 12685107373)) (node (lf 123709890977997) (lf 7674638250666331865110) (lf 123709890977997) (lf 123709890977997)) (lf 2089213))) (node (node (node (lf 1253509) (lf 3326257) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 16913268832) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 1130512368456482842) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1044956070567280672) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 7527109350565335220276) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434513) (lf 1130525566220091472) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 990910677894496316) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 8855401027962940342330) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 6051252713483388846100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (node (lf 1432179320012849198) (lf 138553095569492) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825498701903) (lf 7674737329858134196246) (lf 69825498701903) (lf 69825498701903)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 136351925076026) (lf 7046766631) (lf 7046766631)) (node (lf 1515697) (lf 1135030266030194778) (lf 1515697) (lf 1515697)) (node (lf 12986944728738332016672) (lf 999920073890840602) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 13624369291) (lf 3547567) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8043699245025388494892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698520779) (lf 972865487086747680) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579047833768) (lf 8560136018197622521894) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 810731505810817156) (lf 3375473) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363464594523139899412) (lf 8265123228703135580212) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1080987069898621072) (lf 7231844329804901122060) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194289) (lf 990910679236673616) (lf 16175194289) (lf 16175194289))) (node (node (lf 846764701211852940) (lf 119852807864325) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9150418326558640242840) (lf 1080976068271833164) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136903762043033) (lf 8560117993903508357140) (lf 136903762043033) (lf 136903762043033)) (lf 16712114393))) (node (node (node (lf 122887) (lf 3244315) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 15435874382) (lf 15637881001) (lf 15637881001)) (node (lf 11953868501719538221060) (lf 1130517865075179532) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811075) (lf 8191147090228696973344) (lf 811075) (lf 811075))) (node (node (lf 9961593089371192508422) (lf 3490125) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 1135030262943186988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849485) (lf 936849884207251512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 8560181059691454447664) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3187075) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 1008906378532208694) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 990910674673270796) (lf 48933972369429) (lf 48933972369429)) (lf 2007251)) (node (node (lf 1843361) (lf 1144034161180262490) (lf 1843361) (lf 1843361)) (node (lf 1548349) (lf 9372062994310682837068) (lf 1548349) (lf 1548349)) (node (lf 122610379350227) (lf 7674566193072293806102) (lf 122610379350227) (lf 122610379350227)) (lf 16980549853))) (node (node (node (lf 598021) (lf 3260711) (lf 598021) (lf 598021)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 1130491477466808342) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 7969849211738563002400) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3211609) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1080959575597416494) (lf 16174686383) (lf 16174686383)) (node (lf 52232238784527) (lf 1130525564877914172) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941709) (lf 990910677626060856) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 9371981917422762115126) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 8191210130727875624974) (lf 122610110881991) (lf 122610110881991)) (lf 8121147495)) (node (node (lf 10773132750418941878276) (lf 112161863598126) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091061) (lf 1144040757645852750) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 7305739397988488773654) (lf 14832853197) (lf 14832853197)) (lf 2072825))) (node (node (node (lf 1384601) (lf 3211577) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 16913317990) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 138003474497562) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960348811304) (lf 7010591500505180471332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 918833285667848244) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130525566756962392) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 7969930293024530235454) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805797005) (lf 1080958476085460999) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 9371927876426256826426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 7010483405318030360596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 138553900974164) (lf 12819292335) (lf 12819292335)) (node (lf 69825364418639) (lf 990906277297782806) (lf 69825364418639) (lf 69825364418639)) (lf 3178761))))) (node (node (node (node (node (lf 286727) (lf 3326217) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 131953610063926) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866543) (lf 8265123247394833252438) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479638) (lf 8560289131788860375062) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1812045835) (lf 3359035) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 16913465464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270277) (lf 792721501991600160) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 8191201135623248773156) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1008905279020580916) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 6936615359831718608908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114718383) (lf 999920076306759742) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832328853) (lf 138550143131694) (lf 14832328853) (lf 14832328853)) (node (lf 101717107974297) (lf 112155823816780) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769429) (lf 990879888884105236) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264484952))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 117661435084876) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 1135039062123348058) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 990882088712699936) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 981879282807242796) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 846766896543399972) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 990906278371524646) (lf 892971) (lf 892971))) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 1135030263480057908) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 7231862344203410636812) (lf 5704933443) (lf 5704933443)) (node (lf 132506789224625) (lf 999920078051590232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990895282853150860) (lf 131948912214023) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124558541550600218) (lf 8486484170782192386124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570648) (lf 8191210134026410508308) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16712016057))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 14362001492) (lf 3959775267) (lf 3959775267)) (node (lf 918844288368394372) (lf 1130491477332590612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580581) (lf 8191183119025716002848) (lf 16443580581) (lf 16443580581))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 7896017207143898185774) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510062301325) (lf 1130525564609478712) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 7010609525898806263864) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3408255) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 1116992771199762486) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544182333624451366932) (lf 8191029986742780477454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2056403)) (node (node (lf 11476967587) (lf 138554572316784) (lf 11476967587) (lf 11476967587)) (node (lf 12685107381) (lf 1008923970718318670) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 7674584207470803320854) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529118))) (node (node (node (lf 598041) (lf 3408175) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 126458467762266) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 138003474464790) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7674737335355692335136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3359067) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1135026964542472238) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644899552838074382) (lf 1130525565414785092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7969849227131725791292) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834265106) (lf 15436144742) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653869361651925158) (lf 981886979388588090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 5903633724897170210836) (lf 135804250415255) (lf 135804250415255)) (lf 8523800631)) (node (node (lf 12148088997) (lf 16912859182) (lf 12148088997) (lf 12148088997)) (node (lf 16980091061) (lf 139654889193550) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232520908) (lf 7010609507207108591638) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1974497)))) (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 112162668904506) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564857) (lf 9371927891819419615318) (lf 1564857) (lf 1564857)) (node (lf 53332690018385) (lf 7969714100451206758426) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403029131) (lf 3522875) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 7896017206044386557996) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638143177) (lf 846764697520144416) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 1044956070835716132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 1008905279020630068) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 7674521151578461880332) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 7969930296323065118788) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805747853) (lf 112155823800327) (lf 10805747853) (lf 10805747853)) (node (lf 16711622839) (lf 1117004865827618892) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 990882087907393556) (lf 66526963769369) (lf 66526963769369)) (lf 1693419987324829752))) (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 136353133035596) (lf 12416524455) (lf 12416524455)) (node (lf 13624729795) (lf 1135039062928654438) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 8191102054232423186464) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11611021453) (lf 3260743) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 1144008871808499756) (lf 105015105872015) (lf 105015105872015)) (node (lf 12248998395249496195084) (lf 846773493613166640) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 8191183127821809025072) (lf 909355) (lf 909355))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 918834385179476022) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586579) (lf 990888684440387596) (lf 6107586579) (lf 6107586579)) (lf 974931)) (node (node (lf 158336117121048) (lf 16912523348) (lf 158336117121048) (lf 158336117121048)) (node (lf 105015911276699) (lf 9371927886321861476428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 999920073488187412) (lf 1794139) (lf 1794139)) (lf 1040507))) (node (node (node (lf 139271) (lf 3195173) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 16107044948) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 1130507970007253012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134156258181316) (lf 7674692299359418548256) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 5435957263) (lf 3473749) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 8043699246124900122670) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 891816086956720188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 7969849224932702535736) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 9371909859828724056118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 7305658328797149446158) (lf 48934106488855) (lf 48934106488855)) (lf 16980582645)) (node (node (lf 12013887651) (lf 11543412780) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665325) (lf 1080983764853276750) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029609626) (lf 990883187553255446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457101795695841518534718))) (node (node (node (lf 1253511) (lf 3244337) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 139652607492186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 1130504671874973722) (lf 7047028807) (lf 7047028807)) (node (lf 1071984270166769830) (lf 990910676015448096) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14027202705) (lf 3490139) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1135039059170557998) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 972891876976427088) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 7969930291925018607676) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550627467) (lf 2064517) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 1080966172667183162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 8559964871516177481748) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791)) (node (node (lf 30239724216359) (lf 112162266251316) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 1008926169741606996) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 990896381692985366) (lf 69825498701915) (lf 69825498701915)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 123157785346106) (lf 2751782949) (lf 2751782949)) (node (lf 1548473) (lf 9372026971011221946454) (lf 1548473) (lf 1548473)) (node (lf 1585320401457315920) (lf 990893083426488346) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3309885) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 9371783753541599313964) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 1130511269347491872) (lf 5167996939) (lf 5167996939)) (node (lf 16712016041) (lf 7674674288259443916838) (lf 16712016041) (lf 16712016041))) (node (node (lf 10182981059645284720644) (lf 3457387) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11363464596172608782372) (lf 8265105214304626065460) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1008921229187940496) (lf 6493974566855176880140) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312604388730732592) (lf 8560226107782356140102) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832279693) (lf 138552156397644) (lf 14832279693) (lf 14832279693)) (node (lf 16711622837) (lf 981896874993287244) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 7010591491709087449108) (lf 136904298930391) (lf 136904298930391)) (lf 136905775456473))) (node (node (node (lf 1220741) (lf 3326231) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 14362001486) (lf 15637749925) (lf 15637749925)) (node (lf 1613893) (lf 1130491476795719692) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 7674638256163890004000) (lf 15101272225) (lf 15101272225))) (node (node (lf 1171471) (lf 3391821) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9150566939844758159404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 846777891659677752) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 7674701315354766327856) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 9150503894947532996662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 8191201122429109239820) (lf 14698569923) (lf 14698569923)) (lf 13651140118577370775602)) (node (node (lf 1319065) (lf 1080983764853276679) (lf 1319065) (lf 1319065)) (node (lf 9224227824150619963546) (lf 9371981929517390020684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844702937114) (lf 6493974572352735019030) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2089211))) (node (node (node (lf 139269) (lf 3162407) (lf 139269) (lf 139269)) (node (lf 11745452171) (lf 119861129461846) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 138003474448404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7231979448788838760480) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3424599) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 138550142681134) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 120958896332860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 990906279579484216) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416458905) (lf 12214919222) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669463) (lf 9371927874227233570870) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 8191147080333092323342) (lf 122610110882003) (lf 122610110882003)) (lf 2007221)) (node (node (lf 10773096719422698307588) (lf 98967723868206) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16980091067) (lf 138553498271822) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218715) (lf 990888685111476246) (lf 139103322218715) (lf 139103322218715)) (lf 2089209))) (node (node (node (lf 1253521) (lf 3424565) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 1130517866014703642) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 7674638258362913259556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 837768492375031860) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130531063778312272) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735119) (lf 8191327249606954909756) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073868939) (lf 17046757502) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136297) (lf 9371909862027747311674) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 6125039689778361270292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 88858040197222780681601030) (lf 16912908340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325111) (lf 1080987063388209236) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 990900779739562006) (lf 52232909938767) (lf 52232909938767)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 16912957498) (lf 3288670245) (lf 3288670245)) (node (lf 1515681) (lf 9371954915616207143002) (lf 1515681) (lf 1515681)) (node (lf 1585320401054597152) (lf 1044956070164627482) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 9150503889449974857772) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 1130522264463933472) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 7674701309857208188966) (lf 909421) (lf 909421))) (node (node (lf 10256632912558071889926) (lf 3408241) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 8855419039062914973748) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 7674566187574735667212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 8191327260602071187536) (lf 16175177937) (lf 16175177937))) (node (node (lf 990879889287708812) (lf 139646433083397) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1531963) (lf 1117004865827668044) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 7010609506107596963860) (lf 136904298930377) (lf 136904298930377)) (lf 16712114361))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 16107044942) (lf 1400875) (lf 1400875)) (node (lf 11953868503918561476612) (lf 1130525561656688652) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 811043) (lf 8560081971703559094304) (lf 811043) (lf 811043))) (node (node (lf 783705509597364358) (lf 3359055) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 1135033561478119468) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 1130517868027969592) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 990906279042613296) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 3219847) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930803) (lf 138550679552054) (lf 34638441930803) (lf 34638441930803)) (node (lf 46734814781461) (lf 999920072951316492) (lf 46734814781461) (lf 46734814781461)) (lf 2007219)) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 131948912214094) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350219) (lf 990879889018322966) (lf 122610379350219) (lf 122610379350219)) (lf 16980484317))) (node (node (node (lf 204817) (lf 3309863) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 1130500273559961622) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563297027211302) (lf 990896382364074016) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3227993) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 138550142730286) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 1044938474623098940) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941677) (lf 999920075904106552) (lf 1941677) (lf 1941677))) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 1135039059707428918) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 990906276760911886) (lf 135804653084887) (lf 135804653084887)) (lf 8121147479)) (node (node (lf 99517413499043) (lf 11677581358) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548461) (lf 138554572144718) (lf 1548461) (lf 1548461)) (node (lf 16980353243) (lf 7674674279463350894614) (lf 16980353243) (lf 16980353243)) (lf 2072817))) (node (node (node (lf 1646745) (lf 3227961) (lf 1646745) (lf 1646745)) (node (lf 130304812884109) (lf 139653412798566) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399367) (lf 1130525562596212762) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757367775272) (lf 990893084097576996) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 7896125296833490157620) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192721) (lf 138003609256030) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 990906279982137406) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684894363) (lf 1116987273641295879) (lf 12684894363) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 1135030263882711098) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 7231844334202947633172) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 100617059377319) (lf 12214452278) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 1144040757645852756) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 8191291199919214952470) (lf 123710025195735) (lf 123710025195735)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p26005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x412602290488fd71fac0095057817e025c82ac0990d99414e035811310461ffa218c46308621d32828c25b04b21d34827c5330a6a00aa252c433094a007c29d504d834e068404780b4a0971bc432e504981c6411a217c42f08c1411e04c80c085430a8414f8366a08b011402482b6a06f082481b5043948617f45304efb892613b42724bd797ae30762fa85ef17a52f5e5eb85fb1839168624084870869167e2cf85a09abb357478084db1df5410631d86f50ed607d432e4fa982823ea2432c92510c940fe24c8f36a06f1a2c3b7903691872494461503d8bf21f1a81dc3090e99301e603806aa07301ac60380a8a06f1bf433648e791ce25144798616a06b0bfc1b35033908e06ca400c92f100201aa80fd01f00d540c60a7808291b7236c416c93d105916862d080829253250449487369007200c0354c19835a304e60c8830904724fc4114c07a0561ffa5ecc84503692f2e07a8120978f1edc60385f78bee17ac2f685ef179517de5e38bd90bee304a5e3c5f90bf62f1a603c7b90f6e40c460f8bcd979a17f460350318f721edc5e2902f981e17c45ea4bc58be617d45e2502d82a204aa7d1c1ab10173e8c405487b926e21ea495c93712561cda46fc92f11bd406e4208815927a2052616c1ad11be3066497884497cf406c6168be70bee3062815c93f1015406e81585f9203540ae60685fd17a540a60ac80eb0105409e0768082a04b202c49f882ea04710dc2a1502191921512401c803022a246c413501f900224bc4624851925e214280ec15b0105406e2fd8bc8a0330b9c172808285af0b5c80bc7010571405609d81490aa9404e298843108bd404610f81d4a01f174436685390a6e0944806c24d005505fe0bf818d1cbd402e18383051fa540263d983ef11f53d6e7ad88e691af24dc46b489d81de020a447c89d111d241649289049f831ecc1f78fc0a00f1c4415f82b4a00b14ac2f585b2a0070f2c0b98fec917f251445f4fc98c763f22800c3cb1fd93ffe3b186f10f8d196e226865a9ffb03840604ffb8912020a79ac7bb1e660ee479a8305060e3f5a7fcc163108220e649e88389fef211c7d3cfa700d53cce3dd86cb04b2096c7994ff5908a21fe497887e9f8b0bfc7e2488391e2220a7f9c52b0aa93fc637587c6922f245c35b4fd58f761d2c18283071faa174a7f7c7bb0bb205cc2e785cd0d961d2c1dd4fed8f7609541fc83b69fd73f4c3664fe78dca3f9a7f4c24f07aa3f9e05982869fcb251447347cd8f5e1f327f1c6f70f9923ee3b387ca8ff31fe447d4fe1820604ca3fdc6eb0ece1f1a2d3c5810aa9168e2d1807f0b4d15ee47387fb123a1c4a2bac57b0e8615d23e4c6f90f5e1d9c1f987c89fbf1ebc3b186f10f91197e31d865e9fbb08c411586509fb73ce43e349118ff6244435b48ef8ff223ba7ecc94111d13f5e2518fd5894200aa7e9c49f093600aa7e8c7c70a37146c4744fcf813a10cc085802a9207240c4a44fcd8eca17f43e348bb924a22ea7c1c943123924063728f8291131bac433c7af0f911fde3a986db0ca11fd636f8f8289bf18ec444888d0fea1fdc4338901122e0a7426f865e9f970da43a5857c89bf137c35b4903926e240a14cc24105860a62489c9130d6d3f26226865e9f671f3c7d982989f8f1adc4768925122d3f1636286c107ee0eca7e1c0b305113f0617883a29f7f1a9c35a8713051e13927dec24505e20eaa7ddc5230aa53ee635c8fb68f8f1ebc3e34fb78ea619427dac5b30962239c4a288b490d324944344fb390d224944a54fb184161c141074faf81f604727d6c04904161c147b44fab8ee60e3c3d64fa9870201ac4408fa79236200a7d2c3030e9a041c1b4433b88521182154c0490cc60aa4106433186621cfc19d4fa3927e210a0b4c5310b99059e0b4800902cd3e8606881aa81ff040407f874c9f3f0be41d94f9d82561dfc0964f9b85ee0da2797c77d1e5d3e6623f85189f2f1d143a585729f2b155c2af874c9f273e4c71982291c7d3e4e11282271c913e4601b815301053dd633384831ee93e3e33486cc9f1b07140f58f8b8eae0cd27c2c04b1f093e2672c846f1cc53e1e7c186cd0f7205e27c2c42f08bd3e0e3dd824f0d993e060ad848f1efd3dbe1258f6e9eeb01247ba4f7f809208bc0414f7d844a0df27bdc5c90d993de612586e51eef12743664f75841e00a42314f7388fe14727b8c6250e46147a7b7c705056d3db6025848301053dae3e88d88909f24fc4274f69845601240e2820e854b0a940064d73832605f40c78d72801b0124116821080030034001800100d6113c3fe88a9927a22a2284c50901053d9e1cc839b01053d962468082923322f435b87f912313d8e29185810aa5221e4a288869ec31ebc178876707563d143e44f5f8a9e138a7aecf490c2d3d6e4a288f28a371fd44a345158a2a01ec28d4f5989da3d5e24984b09e633cc42e94f5589da186a7a9c7bb049e0f241db43e18dc60f841434f51906224bc40c4f4f8efe1d327a6c7b9093a17427a5c7af0dee12643e3872f0b653d264a188f29e8f110c0154f45928e3d0e4a088889e8313b430b4f3f89121a7279ec3750f153cee3d786f904821f2479cc6b7128e244e4a089129e6f1ec429285b2928725144a14f358ba21d2c1dc4f338ba23cc629b853900553cbe38282090ce53cb63bc87d29e5717c4249844d09c5) (q (ReplayFast.packedGroup 6 0x38da88ac0890179141e06c80cf1a91140628080630a0d3d2e23e8f4aa22723344a451118f9a3d2430d4f4f8f760bfc7a750ff85fe43fa887c14d02614436089910b904620ba884c6f90f9d441e17f8368a20b088c7d35103879a440617f83f7076943fe20182550775164e7d38592a1fb1d6c3e5459391c2164a87dd051076543e6104836ea1ef040c09650f585fe1d324a0c6f9128143ce17f83f7076543c6176892aa1df0e14851c2f71f150f261e490a28fe70f1444987f2a1db1d7449550eb86020832874c24b050d439e12582b8a1cb1d5c3a650e384961b32870c0d10151437e29285b4a18f1c1c20387d2961307a419c4b03960613b458443d187a2431a86ec2f920a23e7a1d6c3ad0e99436e01c80370661436682883b8a1af1dec3a650d58dba1d5c32750d38d6216ca857c707215d2bae37c8aeaa1870fe486150d18ef619ca5c6cb8d0b6d30ce3b38761186515562c18554a19f052c09550cd83d21942820c9032081432e3bd866ca19318ec3b5892aa18f0be41da50c584b60eda861c2552125430605986e504960b4c14350bf82663f8408283b49fef3fdc0d545a78a46169a5c6c499092a2e3285ec6cb050d42ee0a88130a17308bc10850b78d521f1a85ac0770a3d42ce17c8334a0cf0f5483350b1829a04aa857c4010fa541de2919076a15b07a436f8654a15701dc2d650a9893a4232853c1732141429637183e90f85428e12783b2a14312742ee85d0a13f0be43a6509d914e23344958545061a1e2a84dc4790452407e80f8504a13317943e15097812e031284ac1df0505403e24e900ea1270f1c7cf5091885a111a847c3f920c5423637280b309a5422e4a185b30d5a1f1a844c675089219aa843c8ef0b69420633586710d721c147ee9081041542160e481eaa10705cc1e58f34a1030714328507f8852117a83ec231041541ee0818f9ca0f33f642d950778b06154a83ac65b0f0e41ce47f8930a0e31b74222864ea0df24a44a3505b8db6416a836c095017d41ae081814f025541a60ad85aca0cf093c1dc506590e61ffa831c2550765418604a80c49f873f0c37d505f928e3f6437d505d8fda205a82dc7530c9d416604a80c085b70b6c16c8082a0af125448b504b85de0eaa492c4ed124940e62c38616a02312542d9500f8baa172a802c4990b650b7e17082df01053f0e2a18fbf914e23aa7dec10302553ed62c387869f6712542db4f8d8bfe14c42e54f71848a0eaa7b0c0e101853d2e21484629e6f1fac3f84f318b061e1a37dc4951e6d137e37d84de9e5700b481c4bcb8f72403a4a2c6fb1f7d25063d78fb2927f1ec47da493d808a415a49bc7b91e6124d601c8f8c8cb71da432d492f89163dc2496c5fb1e95249e1f78f60924b1bcc79549238c76412a48dc03f1795245e3d89004922b00c480842998dde0a62487c6e51f85242e1f68fbc91f71ebc47d43a78f660e9a089c02f0225076e01881da83af00c40eb41d9806207620eac03103a910fe019843e887700cc21d443d806610f2053c02d014d028e01680a2814b00b405240a9805a02a2091c03f0245048601f8120824b00fc092411f807e047a05dc03d017502f601e80bc83f301040fc41fb808207ea0fbc04103ed07f602081fc822f00bc08b41dd8062077208ac02f02291146021845088a7010c229444f8086113a22bc04308ad115602184548f971ebc3e5465d8c7619720e1c941038522de4a088b6919725044654805928a201247fc94511fd234e4a288d290f3251443c40139236004a42ec91b10b9214e48d8852901f246c40748fd9236242a438c91b10e1206e48d881a915f246c45747ef925e1fba451c92f1145216e497885a906324bc4184825925e2092456c92f1159236647e88d891a323f446848bd91fa22f2486c925122d23c64928922919b24dc49a4877926e21da453c9371199226e44d88a691cb226c48748c791362392459c89b118d228644d88b2913323c4486489791e22262449c8f1112d21ce478887290bf23c442f485591e221523f6c93f0fd9215e49f88a0909724fc449483b927e20ea3f5c93d0fd5201e49e88568e6f24b439b4805924e1cda35bc9150d6d070e42581c280d7201c03547ff900a01aa3fec7ff00d51fc63fe806a80271fc400947f38fe6004a3f7c7ef00251fb63f6801291d3251c4a088e90b753f8e3d78fe287471ecc1d143ab8f660eaa1d2c7b307490ea63d983a88f9f1ebc3e745b78f6216da2ddc7b10b7516ce3d885b28b6b1ec42da45b98f6216e2217c04b085d411e0229046a05b011c8164ffd808a3ff27f4c6e51fd1404e025901285af092c16b4f9d808e3e72154c22d05513eb61158fac9f6301247d84faf806e3eba19dc04b06753f860238fe09f9b1bdc7e641698f7205a27cfc7bb1f3d3dd61188f7484170124105420d80920832107c049041d084e024821288c7012c23144618096118222fc04b08bd119602584648fa71edc3e94f2d8f6e3cb2108c0490421173e3dc85ce8b9b1ee42e643bb8f760eea2e9c7b90ba5172e3dc85ca8ba31ee42e840c5808a0312096c047025904be023812e8267011c0994131808e04c2061c045018502fe02280be8183011406040b5806a02d208ec037023904ae023812a83d700e40f544478076111a1d9c7bb07650ed63dd83b4876f1eec1db43b98f760ee23e1c7b50f85) (ReplayFast.packedGroup 6 0x195c72e87a50cae397403a84670cca16b2084c1090e99006e00f801b01c602fc041907f06761c1410085630cd90cbe07a811483bb14040088e230142195c72e807508ce32540ee8e5708ea11a42388e631cb2396c2898873023a0cbc191832d0e9a068c2ac89158c561692439c64701fd144e3cb85630b5107760088e230cae397403a8467192a0774725832d023a19243268f8901fe158c83f41dd8a02004471180a100ea119c1de81dd1c820c9c08e81a3004e111c32484bf1cc611e472d41dd8a02382c043806304ce028c4088873101a21fc0088e2300ea019c034913305a20a340ee838307020c2c19e8faf023a36ec01283471c5608ac10545018022388c15f807501fa04740c283270845077633c86491cc500462898d7d04ca018c48a81dd04ca00442898d7d0a0208c471581c100d2203442881d6922b028c0438e0b030e397a280c03700ea119c04180491c560704280451383ba004413286571cba01d4033806308ce144c005800f0382028c715880d009208c44128ffb0226395c18986651c821eac2d6451383ba004413286571cba01d423385130626390411e87ab0b5a199472b85011ff5199632b8e5d08e2451c72d451380ce018c03481d510aa20a440881130012028a280c06300d201146a580852299118e2b2812c83bb3e2473184751cae10a423c8e5b03a6195c72e807508ce111c36e81bf8ca21d44054c6330b5900460e986571cba01d423380111cc63e2423c84751cb6395c21484470dba143c32887510b5900460548e5708e2396c0718d4b010a453c0088d7d0152395c2388e5b01c6352c2348e5900f2099432b8e5d00ea01a423381c11c56199c0df81dd062639043d585ad0a261a720dfc08500c6452a008c0a91cae11c472d80e31a9602141328063229601e40548e5708e2396c0718d4b0022003c079826500ea2454185811c802302142348e5904ca018c03480a3101a202442881d703ba06fc00881c1061638ac333807508ce04747d780271b76118c2a6866481530994031806908ce140400580851a96038c72d846b1cb210a422384a703ae214440680a8a25f0d5c1a8874c8a0301e413286571cba018c03484672292129c053880d1026214445981d7038238ac8a1860d0a1e396c23584eb0a0239643858667225d45262338447085239648a4846b1a96038c72d515186ba1d328a7c26500c601a48a6c1d72297214440680a2a2930afc05080b701e2195c72e9143228f18ac72f51438cae397403a8467227b1e942d6465788e6395c2368e59085211dc72d847b1cc6119c72f84bf0cae352c071913c8caf11cc72b84771cb6397c25f847b1cc611cc72b846d1cb210a423386491c4611dc72d806908c244f432b866701d203bc7158d1b1c6a07041499142a28b03dc08a514384ca07e488581d6a28315b422f513f905e208c08a513d88c21a0c28c407580ea39742398e5708da39642148467088e01d472e84731cae11dc72d84bf1cbd44ee0ec913983f6442e403884c9e972154414468b868e07040fd466580ce017402a882d0fd6048c0e0833d041e38aa2ccc6851e951436815881680eb01d423385991cb6199472b847508d2398c72c8465221601dc28686330a391436286868b0b45442e03b910a8ccb01d42cc8e5b00ee119c332910b8c66145a332c4430cc92736089910b02411996233807520fe3e242cc8e5b02a236ec0aa8d7d01ea056c720806700c601a422384a70986346c3248e230626044c413880f10a6029400581d88b33119c23584711cb241fc72b407580ee119c2cc80750a2e396c23584711cb2395c25ac429088d01d689c8e570a9a05446dd81551afa03d40ad8e4100ce01a423380751cb611ac23c8e591cc60cec33386491c56388c1a381c10626048c0ec8855106901d689c8e570b3205546be815b02a201dc03e8467096a1304261851d1a361c8c7c485590ac610a419d86650dfa19b40e5807506d22734105829f1c6901d60e5806f00ea01f439f86512276082c18182f7005609440f5513b80de01d403e824b04ae07ac17e802a939b072c7208c9506d21d34105864d0eae092c711831304ca273289cc59900ee119c23a84711cc6396c89ac7230a3944ce031806904ce0b32898c08500c602f48988816a25f1e9434e483d81f205940908831107919962338c950a3a145c36b86cd0e321bf42308f8889d7019c0318467192a11ac275847708f2396472e8e6300960cec214845f0cca15342ac85650aba36ec73084dd1a9619143a6912f226a44cc7055137a26220ba89ac03b00ce018c04a8109017e00ac03b80e101ba0bec0e48e351a36388c13280a7101a20c448d811d1af944be64a846b1cb211dc72e84670852117c2ac84791cc60cec33286450e9a15946dd854d0cc2199c025803b00ce01a414691351c160254084802b037e094c89782b510be038411d88350106246c0aa8d7ca26b11ac72c84771cba119c214845f0aca36ec2a6806700c644ce07c8121225a20bc68d9131a0560292897c46708d611e472c8e630676195c33381f91c5544b604680dd018144ae39687332253219c7a283a2a24f1dcc1b34ffb80763fea892c08d0169448e2988576a243150c4658932a23f23343c44e519dee3bbc3098e50a23b2014498511b99ba183c669511981f2047a73bc219042e39da88bc0cd0196))) (q (q (ReplayFast.packedGroup 6 0x113a60cc139183204828fec23d010547ee09d8229023e0e048e0c883106944fe09b913f238147e604280c9017947de715812c9feb06ac7fa8380a3eb208c42181aaa3e7154422751f181f604b24bac2371ed921f64bb89750105130602184c08653034c43e401983920c2200ac0150032020a18fc329063e1d3243ec141044a099c18883811bf221f400491a89b7736ec08b51ef807e3fda195c4cb088d0c8608e832106561d32049c13f2289024604880930d9947b62b0883e89bb137405e5189845646228f5c845035547a626d80bca3cf01e404080b50046111a401c02f1005479604284ab014d20fe0a890f6901f00d40728082855720fc40780a485470a8c15586cca3c7153c09044b981d212e404980b4a3c303dc1898112885f120c333842ea3bf05442b0812ca3bb220c1be51db827203e460c811ea3b315a4083812ca3af040c81651d5842e07040ec51d3847a08d432851d181ae45b283fc47d20fd3d960778f64a39f0a9c1068021017d473601984731f4d472e24284bf088d472604480baa38f177c0d151778a4a45da8e2c3110282044a8e1c137238303d408f51bf81ba46d28dec039006a0a228ddc0d12373021c05151b782aa16b28dac08d017d46ce8d4884291b7048446d85909a97352c42051b1827204828d7c5eb235b14ac2da51ab91321ffa8d4d02b0145167e074859ea0cb419416651a781d2145a8d2c5fd14752f363e285f71799468e2468727234303bc28e519f87d246763a987c2a33705c40b6802aa3331bac3ad88669cb31d5c72c51978ffe220c7be51958d721afc15c5193839a0c228c8c6df0c9d463e0a88565090216a28c6ce2b025515c62b585710e99462e0d988431046044a8a8cf9d22a204aa7d7c14b1f5d46260e281eaa30f0c1412c83b2a0fb19cc83e866a9d6b195411b864e9d0f1b74221865482ef05dc8624d379a6e3a1c1328eb4a30b1e543cf874ca3071ca42114f3582e6177479a45d5893a17542e74fd58e963f528c0c6cb04b2096c49b517f893a172a8bec81b107d45ee498878a8cb718ec32d5179829a04b2799c74b0b7a171c79983baa2ef239c80251759eb640e28b9c6010fa5456e8ad870ea0eb1bb431d867720e945c60a781309fab174c2518fd4a2df14c42b9503d8eca40f28b6c80117b145ae24984e2a2d313a433a870ea1eb1eec87a5167911e253c43351658eae07a41ec833282d317fc0b4486d8bfe403a167c0a310da0b3a8b1c0d3059a028c436d02b10d9458643386af0745457e43b88cd12560c6429e878aa2bb1e248adc8cd124145668898866a2af424422384290ae545561768804a2a71a143d6514f886e12b28a6c8f70c2d45263db877905ee1d328a3c6eb0d9e13e4387514384860e8a89bc675057e1c42899c1c5041544c60f486df0505447e88f8948a24b0bf408c8334a1bb046c16f50d185160a1c0ef8251005543363a187aca1531dcc1c48f9a9f073e0c3e34f898a62428272cc6df2199395e3dd90dc8f43041408387978f421e5c3a64e4b819606aa720c31303a938ae08381050e99207e450881e9c471c1415a446382a2118a26bc6b90d861342267c4d70d7a133a705c30504b20ee26fcc11306fa36ee44188289afb053c11783550739352e416811e9a37168c2d6807d21a21a72497c02d01aa1fc2439c6bf0d96134a426c32702391a5e3ab86548d13228441b4665808600fc6fc46618e061f4a100c2011099195e077851e8b3f131c28f459981d21472007c11f001e07da289c5130229158e2ee90a88ab31ae436184d28a27226c415450182b216aa275c08100f21472260c46f10010db617b912686cb1df438282090cd906fe35e86cb050501d63aa87c280370db43a283648023119c0088e35003603bc72d846b08e2396472b8429088e129c0088e35003603bc72d84711cae039c68d80e11a96021427591308037004471a84670036395c23a84711cc6396c393851d0036199472b401b802238d403a803b0036396c23584791cb2398c11d8f6c803700ec0088e3500ea119c00d823b1eda020c72c84670cae397403a913d008a352c3118e6109c2256a00dc03b002238d432b8e5d00ea119c7c4804b010608cc00d84c1037d006e23384b48023140472c846b1cb6004468d84691cae130c074801b0cae397449785130a0239642358e5b0022346c2348e57098603a400d80350cae397403a8467088e16942d4801d0d2e167a289c5011cb211ac72d80111a3611a472b80e90036195c72e807508ce144c0238ffb0d2e02a2289c4670cae39740088d1b0036140472c84691cae11ac72d84c30a2601d405445138f2e42442be45018a02119c2898e5b08e20cec72b451380ea195c72e84670152004468d801b0cae1e9472e45018022346c00d80350cae397403a84670a0216a42cc86911cae3db423880e91cb514060088d1b0036199c33080750cae397401a855d0a021a247b645019cc238ac15f80e901ba396c6a582bb052613744ef4201900e07e20eec0dd2249006e2338e631f1211e423a8e5b1cae130c25a40118cae397403a8467192a02840088e23007207746be82011cc63e2423c84750096396c72b8429088e193425384bf08be158c2ac874d039214046a5801b005602540cf450180c6021489b86571cba019c2a68565123636ea100c0111c4608043248e568403) (ReplayFast.packedGroup 6 0xd9242ec049009619ca0fbc1f710ba20ca97dc0810419457e3b082ed22bd4be697a8a7aa5ef2adc61092f583ea0a6232ec6e90cee1d7432e52f38bb205cc0b444fb89f6034438986ad09614bc6019802d0965406e80d81aca21b443408f52ef81ee044a8c5c0f7027e462a2a4c02f00661522462c8c5114610ea976c6770eba1e2296bc63b25ad40ee013802920754bae12b825300554ba6050819ca5cf128c25092530056077c19952e5821e1512439c0b310e63f9a971c01310654b8646686b6a5bf18ec379890ca5bb14c43a64303860600aa338c77d0ce14b6637692d8a5b708241b347558dc21d52798c75f1e61225e44b8834a5b313bc38752d78ed224aa96ac1ed06e20d9a969c6751cb14b462c18544a59f03f408e52cda25a3ebc0cf52cb890e111a964c6bd0d960a2201ac039006a0a02962c70708123cb2254c4a90e251a5e34b92c50ca110b621692c48aab1d7c2aa52b5a4a64ad2963d0ad1cb24b162448446a58704240bc4b098eae2c227bbc6d71eed43c63b090f0a583039c05a52bf83060a2295ec6d312194a660fa9298a30309541db4fd5a3023f541dc4f478eae3d1a95dca7d141607d44f352b98a4a12542dc52b78dde1c4295ac1e306654ace3b7866ca09b069c073904c9e8f1b743278f470ca14ac60f1802aa0c7100c83152afa29e193a956d2932536111a955c5d902d14aa6328865308fa10a436e8446a54f1d7c2c1878a821711e408552a582aa0472951c04b08ba00aa950c22f041923fe47f891ca53f416415950f982a204b2711c2091c4514ee3be90f8886710cc29d4ffd856a3ff415e529d9f2e40b42be4fb98d3a194275aceb50d3a193a331d1890cc63ee294dd2930102122494d4fdd9fba083294dc1eb0ca14a663ae86e90cee19748398788a52f1ec42928928a52b46047ea83ba9e8f078c7a352938caa3ad40f55079a07a14ac2fc9079128d42561269094a0271c1415a91370cd90746129820303a13e161b28f2f0906404c7c285d0968f1d6c3b38b46a52312742e74fd78e960bf47eb85d2a51f1764946d28b233617342e78539094600aa945c5370942172a944c49d01661b9426a450f85f2419a284c50f0a114a1e25084a3233600ac08c81a0a50b447c8cc50078e0a0d941048675200d4a0e12586d90d9921b6298886ca2bb45743885281961a125457e527d87e643ec8899198a2870bbc1df9142a1f70dd43b087889a37123c68d50d98f76436283ac7bb21f53ce63d78f38887304fc21c432182a60c826fcc1411bf141463b490749fbf1eec8284431809610c249fc495127d3a1e3b38fde87cb0f94743526388f6498a60cc0f91831392e0a28e4aa2571aa48954fc38a4a3f0a49ac22b126949ce3bb9272a04f011c81351e1828247828f4c0cf23d1137606784dc8cc708c433151e3827a478a8f2c0cf23c9473e07091cea4df04fc08a4e41844239020e1c63f0385493636e927ca42f0544937475587ce49321e9c3d30ea9027e24f809ea3e3052c8f85215847a485a8cfc23124290cae243832aa2cf1b6c8cf484d82a621321b6c38906d9196e379865aa28311fc8a05117819e445a283c0db0a0d43061ef90c092471d8c491491b826e246a485c7b3121544ce11591328cc31dd433050ad8eae42b27d6c1c51f590cee23e833a9fbf0fbc8b38fc09e7318ec79c8fdea4a70bf4929527f9fa6402c0b583b8a4fb17948cf500d816612745e584d50d9a05b40b8844320193a1e3ab81e9121e3a1c128824d00560bf408c8338a4f7177c7cf5279893a17742e752778b6e146c3e7516585ee0e148b25275891e16b2939c7030cc215b4339501d84724072938c23303d549be2b3812ea45f48bc223526d88ee036c3f8526b8ef619c2934c1c103ad499e3a88650a0ab095c1589054a4cb038c82c526384520524400526181c241b2405c80b1f41497e35c86c5050521c64388846a35703a48d54f6584763d9292ec09d01361b3292dc4a724114966077823b0e4e0ba292bc0ed0a3d49562619208a4a70bec01551cb8852472a928c0e30a2d493e36b86cca04f0534813509f8f76427a926c5e500e924f6070893c8577124c25642b385761b14159519d8d0a0d927cfc6db23391d567cf87550d7e1f0a78fc7731e3d492e4a787cca493173c2e885310c15491e17f83f70791418e17f90628c3b3fc47a4861ca48b037c82c52438a6218042e55241870a3e6a91fc73f06d13c7e1c78368813f02b4128809e9e3309144934d619ac23c7c26d8f18a27f03d489f523d88e2109c26c91f2865f04dc197523b9f3a47643a652398ada04b291bc14f06a604aa91ad02b240148ce36a8650a357130c05a410ba35619fa084c10b021148c604280c9014948be36e865084e709cc366522d884e47fa915c4d923fd48a601984711f4d489e2408082a3d302248f451ef827247ba912c4a72401488e450806aa443040c0ce521f81c6030290ec79d0f2638aa90dc08701aa301c901428b9052220c1c1428185021afc1454439810a018c8158823014a10e408a52198d12114a331c663041a1c0434e521782b61eac1ce52158cce083a909c66709061182908c47f08bd483e8c881eaa41b056c3d5848f0b51352e6a581aaa41747d408950e585ee4392904c42908fa111a903c4c30a2d481624385a4a407035425580a4a403021c05251ff88d6)) (q (ReplayFast.packedGroup 6 0x1c44387926d0f0d1a3607e92a488b71a343bd86fd08b619aa0efc1df14d9175643386f7179d173e0ae8f1883bf287c53281df0b9e0fbc3f385d5233225244668a61254e18a61ba89f68bab0fbc17887af0ec22cac60a83750a464a9c49989311252250c35488668b9f299450f81df07de0bc43f387af0ec21e042ec81bd15061bac8cc89490c52175494588910bb2097c121892702ba068c0d085cf0236128c25c80b50c7201ec2d44629919a18943148a612716148c2c18f31082624ac676870d1965175617887af0ba9111624e86dd01624ad42668393088a3e422ead00f0baa14840ae892b0d66249a0efc7e703be17fc2ec81691f1a4a2c4b78973150627dc0ae919b0dd617441df892713a609140f089e705a606fa0efc7e703bd224696389d283bf077c1f79199128e3d0c4a488cd10f6252c47882f10dd60c2c43685ff0a621ebc3b085d9037a4d8c0b48f8d251605740b686bd124e0e9448586a70d6609241238243078a4c2c4958895112219dc33d85290a4e216c0fc834f007e1fac4a8869683bf17640de81691f1a2f7c0ae86f7124e09141218aef03be2b0278cc6f91e31077e35e86cb237a1b0c16981bf208a077c94342f38c7e0bcc402530b8f0e1c3c2bf930aa09f413c7e993650055127e055849f09a54eae36e8fd3275600aa9d6c14b025d4ad63ab91250dba134c26680ab08864ad401553ab888613329d4c6d50d2f1d5c34b53a78ef6457a9d2c6fd0ef61a0c33553a385e20eaa9d0c49d0bba4922968c1e925a14e7e15b81ed06954cc63c0927b0fd1455e0879330802f14c472c92c7215a122400b801d005212848ab89369fcf3f9c806539d8f021fa2995c5dd26554e6e9518672a7331d4c37050998bbe420a370c6e121314e1e03b82e8a2af48249c39156a72f3f6429285b90d624a5a254c6cf058612a41365395879a3e7a9c9c2e31fd105d6183817507694e3e1a28edea71316b42bc537787e64ce29a2c173268a0eda989c58326254cf6169938ea2bf193c9049080a2574ddc8cc50d78a62435a2edc49d0bb64cf439e85ca8ba30dd41f782f10eb61ecc8b0912b22bd06c61f782f10b9617442f4815d27121f2a0d7c4930e1e4224271405f835e017c0d8501384a6404a9c8d009262a2524354892aa71f092c898538d8f66090c95ec49325794e2e291858319c224aa9c4cf4507554e1e8eb857ca70b07d432e533b8eb63fc281ec6eb20794c563d887c712924cec4a3511d8a464472981c5232629152e46688a70a964c0c3c35313900a23244989312a70704b400d533d8dc24cf29bdc6fd0efa4d52998c5830a46229c46693310a8d44a61f886f9048a44a2998d3031e6140862918583100a4082532d37b266229929bdd27b14e90f9e1f18f9e80eb0f9c03a5331a6f64e0c3758a7507c63e7c2f2875b14564cc47e8538394ea1f7c5385381925623ac2d94fbf8a8a3efc2d9537ba6f629da93dc3e324f54dfe05b82bca6fb0bdc1c28366a6f71f5453a5379858632ca921d1730d86490a96ad2d525d94dde4a38f4322854dd617f83cb211d4dce6098124a6e31b14143536f8bba45fa9b6c6d50c9d4dae36c8284a6d3080c1b353678e960c0c25085d2a6cb4a8c2c5c44308690dee2c5837b0f154d8e0b884a30ba54d861018ffc9fcf1b147f3465f8de2197a9afc3df05a6108a9aec3f126714d6e831918704194d660b99357879644028cbc225232d4d563af85830a46235c466855321123cc2944c5dd25114d4e12582d31c45473e0d081a7011e05e27dcc1eb25363ee2583c22d239d2c065838b00a6a31804962430386020c0a9a7d12d050d4d36242872a964b1b2c25084a3237a00aa583cb2509de2c1a34bc6550d2d4d2e3dc874ca693172c0c685d2a68f14c430085d2877305cc2ef83b9268b1b2c2e84037807200dc19c51738eee45ca86cc77b21b13f467e886faa68723bc37d534183ea197a99fc5fb207d4cf62ed87c2a67724ac869cfd921a51cde3d78736a6731be443352eba5d617428d2c22b041929668d28a58a1eb1d4c87a53379f5e0da299ac51b2009458644591608e6f44ac39b892b111e45864a49160a2571acc895533394ee2994998c5fb1475029e04280c9014d4a0e3809282a65f121c2d6532d8e7a15f2995c0b303454ca624e85dd24853de63db87071ef14c9e341872aa5d714dc29c92eb0d99443607a813722194c96951907ca2eb13cc2f69175255d4c8e96484d4a2ab1d848aa438785ee046c1c38334a6431c0c335511d8ebe447479850e38dc6438a777ceef0f823c7248cc91905754b8e9718120a563148497248e789da17b447386fa8cab00ec01c86548d2f4ac434b509fa13e0be429990d90d2e05bc0f1904ea24344843c5531f9eb61bea957c5ed207d408e33a92ae8f1f229c466878f0f1619d439790230c9d4b4614081970661393629192d09a33346472784ab1c994c762918554a6371274269531982a6047298bc8bb095943b631d90eca62b160c989cf311fbf4c0c2a145718efe3f7a086c04b209e15c40865311a39a211a7ebc2fb1fad4c3e929874ca5af148c96b530d8d661ccc1d1530b89d218e2785c70d1e154c262cb87712245074618081d10406071c3618ffca0270814809530788f245b2866c73d21994c1623c8800a60719d421b864ea6031dbc33552ff8e7e1d143d652fd8cea) (ReplayFast.packedGroup 6 0x2f5c536805f03860fbc3b082f10f6614a4743939113ee057c295876106ea43ec1a6834b0f1604f4090821d106a20bc4118115161e0c6a296cc1d201107c602f81c30ec243041d28949128e21ec4668f430a5e0bc43b083ef069e430402f81c30f6617bc2948e87272226c44d689af15be05840af852d0a560f940f88375162514be4dc89bb17ea0f942c38f3d1641125e02f8445838614a452943a5a0124ddc2f78ae6848f1bf499341f38ec21e1c0ed878a83bf1f149ce41db8f0a186430b80d908f24ec2055c8710355017e0e1805f14ca2fe202fc05f0156091c0af816103b606f4178876107de07cc8cc894910f60d3c466894b11e21bac0e187b3155a26b49d784971255017e055824702be076c178876107de07cc8cc894910f623343d9805f06ea43ec1a6878b0cf2077c29585f92721077e09e88da80bf02ac123815f02c206f4178876107de07cc8cc894910f60d3c0e187b3074a1b3c0ef873700be24aa1d2c1db038626c44d78b1307ca2e820efc0ab048e16c439881db07de07cc8cc894b11e21bac0e183170f66243411f81df1625091e22282f107de07cc8cc89471e860eac121824704921acc35383a51e32076c0558761129221ec1a788cd03861ecc495852f0a5a14ac3c6837521f64bb41a6834b0f1619ec33c813d03f2164446388608f1b0f1444a88df0fde1e3433a92b4888b07cc0ed84448f1b46644a488cd129623c437587610e1e1e1c942847706f21642222c2f107de46644a38f430756090c0e18aac83b702ac0de82f10ec20fbc0f99199129221ec1a788cd10ee251c37581c30a4a4a5c39b86b30c7a18fc493816102be111412f805f06ea43ec1bd834d254e19ec0908835105e21543f681d7005e0c6a02fc25f0c7e18f41e28895109621443f7884303b6262402f81e91901111605581f30dd60fbc8cc894705e21d8494b86b3124e057c0b0863f0c7a149439b81bd129221ec1a788cd129623c40e1844506ea44ac1bd834d254e260497144458c7e18f4222896d092f18fc31e86a10ec2004c3f5884700be324c20784131916321c1bc83770596224433c87f0888b2604222434f808200fc1a7444593061fca0efce59226e44c2055c1c3062e0e7c0ef81bd07de07cc8cc894b11e21bac5fa80ab155a1114589849702ba4cac5d08bc10d9e13bc969870e892f070c5898aad062e3c6499e8ade888b17640de83ef2332251c7a18949119a21ec4a588c30dd6070c18b876105e20dd4976834d06961e2c5fe81ed0dbe11140ae932b02d22e845f58bc109de124c2fe8f5e888b0fbc1788f1907562b7c11f82d30e0a125a055c1c3062e0e7c0ef8bf50bb226bc4d881bd07de07cc8cc894b11e21bac121912b0da2249c589815d034606840508bc102321e345d08445015645a47a3478d8da222ec2778f568bab474c1ce431987de254443341f383860c640f94497a69e0ada18cc1c315061f9c53241f397f2070c3f38c0083870fbc0f99199129a1fe44a488cd10f6070c18b82f1063217bc29487530db63e7c24b86e1131e26343c68585172a175454d89910caa1d8419e89b515fa0dd487d92ed0cea4e9c5cd45d585e21d841f79199128e3d0c743894b0dd64ebc8b08b8686331f8493b41f383860c5c1f7876105e21d4c36d8f9f0caa1f7c37087e1063217bc29490091352269c4d28b9d1292251c24a887b119a3f6448b85b30b6e2fa4297852d02c2175455489b516220dd487d834b069a1e2c0f8867503da04f40908add201e20bc53c81f30fd926d672c81e9215a19d4244878906e20cc486e92d08bab2a345df453d8d861352294c7612715070e93d8bef03860fbc8cc894d0ff20c5c3a986e1092e2e5c2c391bd1711125e36d875307de46644a38f431292233443d8877129623c445d86eb0ec20bc43d986cf09f21c3c38986751f6e193c0e98437095a12cc35a86b101a60eac7e0826723722034408882511260f141ba831b21e21e2c1a6853d026e45120e1cbef24f60c5c1f7876105e20cf43a986db0fbe1b844da89b717e62ea42ea85871292251c45388cd0f1e152c3c3837106f20dd40878675163e3edc3278e59066a074c21b9209156a1d142a1908104861b4c293852914f2044c3788f391042125c3f581f303852fbe93d87e114ca2fba9dac7e114c94ece3678495204713e4811870e83e31d841a5834d0f1607c409e92e28bab0fbc2ea478d8ec2186430b84ff09fa4ec41a5834d0f1a08748f753b186f20ddc7fb53af8e6216c43d982430da224329c5c2f10f6617bc2929390a66b1f7c527527794ca292a57dc4f915f52a3637b919b22c22a344a5505fa0be1f3a8b0d19b0bf64cd2743c3ab0d5e1ad493b4a91954a450c5854a8d8e624e322e8c2f10756242c1218a8c863329945fb43179d0e0ef41f782f10ec24584466887b10ee0f8c2e88a9106ea43ec18c8317069a0d2c10e8b0f10520cba587c1c1161d4d962c286169d0f0ef41f185d11d0d2a461ed83df15213a1e1218e870dee2f02985c5ef20214b1e33b865a8403070410081d8961f21540eb45d78bae2c3a95ace5913113d062fa8f408ba30f6c1f183bd0ba20f7c1de8a9104863a1c37b8b0aa37b17d42798616a08b090c822519b8dee17ec3e749518df22542822c6eb1d0d403e3bd87050cd9305603c807707392cae13882770d99254637b8ad69123)))) (q (q (ReplayFast.packedGroup 6 0xbf43d989c715824a8c7eb86d3185e05740fa8bdf09be242a30fcaef130e1b3c27c92a3056e2bb22e9cbb9132e2b4c22292a31769005e00985290c021ddc298936f067a4d8c00b4035806a1ee42ee8fe68a5314a40e145d180ee145a294c7df0a5116c603d90aa8a5f124c48c42bb89da0aea294c5270f021fa493d80128a4f1f840e1449780ee14620f0c3df03c206fa15bc6e90cee0ada1d2c6ed09e61c3a0f9c6e90e1d004e00981f3074a29b2222c7610cee4e148398fb4874b1f5400943a38f6e1ddc3a6857d1f2e05448c6434f8db61d4c2c388a7119a057a1a6c4370cea416a19ac7db14c90c6631d8a7c85e729f433b8a8283e71f6c53287d503e624cc7ec82f283e725b44b88587148617b49578f5b03e50bce9578a428363161c292929703610ade8ad8fb48027004c0e1c03b1515004e3ef80128363201449988c902bf3f7c7da40138fc2299401d8761067a004c0d88c2907c63e7c2f28baf0d9e13e43a986db02be3ed449c88f10e1e1bb45ea41b194ca161c01d87610f020bc43d9833d0a4a0f9c2f287530db6070c33a8fb512663f6494b86b10b660f8c66a9275091e01dc0db851f191e184c66840138fc2299401d8761067a0ef40098c291f3e17945d786cf09f21d4c36d815f1f6a24e445d88f10e1e1c5c35686ef057e12c457480a104ce2aec12583e082bf19d433b93a71849004e53285870a9a00ec3b082f10f660cf429281b10bca1d4c36d81c30cea3ed4499893111964a5c9cb887905e615242a2863d074205840af834f0fd6004c410883312360d341bc83750225070e292864f086e150c46788c9117623c4402863b0d524e9c53c93b3176d06c61de8f9e816f03d44e6405f848a0e8a01dc05f088a00ec0e18a6c8077070c3b080b706320fbc4a38f43038600ec0d880b70ba2057402f860d0bba12743e2924883630fbc4a38f430362450c12181c3016e0bc43b0894910f60d3c4a687f9119a252c02f87810f66254419a83a5146217d4461833d056e13b4249863b09c6112424b86fd0daa1a0c335866f22661ce4328449797fa27042c381f2874b070c05b895107de00ec4a38f430ba205744a488cd114e252c482805f0ec21ecc56b8b9115222f0436a87570b0e3ed42a593030f1619d407b8bc906f2193c2988113086e48244108543274a22a41d2852717b647fc9a043358c1a1f143f4431b89e61c4a18bc4f90d9e1c4a0d8c03b03862a844a687f900be2a942fa84ed20722ab205bc1c307de1d8424b8949119a00ec02f81c30ec202dc7da831b066a12742ee89471e86252c48283ef05e20eac0d8815d0a620c5c5f5865b17810c6e3b0805f1292233405b8fb50076070c18d833584862ab218dc0b7066a0b74380876100be25244668fb5129600ec0e187b317422ab418d868317fa18ec37892bd17810c6e0e186d517420bc41f789471e860eac0ae894d0ff200ec02f852f0e5613a418d85d2866b1d8402f8949119a3ed44a588f103862e848a38c0083bf1bac38740b7928e3d0c3dc805f0c1a0fbc3e282f1016e177424e81df0e0249240ae83ab047e3dda18bc49d0f7226bc4d88bfd0dba1c1497540b783be0b743808675129a1fe44a38f431292233401d805f03860c5c1f7876105e202dc1d5815d0b6214a4550899713362e848a186d50b0e2c14395878b0eae13a41b8854b0c2e043c2f48fd7066916c616e8701128e3d0c4a488cd114e00ec02f81c3062e0fbc3b0873d0a421d2c29785870a8a1e2c087837106ea0cd44fb452f8a5e1b549a690908a530c5c02f803b0cea0bc41f789471e860eac0ae81c30ec216c4294894d0ff22524453894b11761ecc18d85d30b0e24ac2a2861f0d42043c0d492e90961174e4a38f43129622ec556852f0da6453a2d8c2f107de251c7a183ab02ba19d43b0894910f60d3c4a687f9119a252c45d803b00be070c3d9852906360e9434f92f1096212b421b84750a5e161c3c5861f06f20ddc0688ff68a5f2ab436a91430c9e1d5c589452989d21b5439543a58e6225343fc894b063624343698aad0b0e185c2fa8aa48637124424985d30bd2185c2c38bc0816f0b743808675129a1fe44a4887b1296230c01d805f03860fbc3b082f1047e1abc1218aa10daa1cac55284e90bea3bec30b80b70f0a4e7a0efc05f0c1a070c0ef42b78dee4af20f8c5f51ea900ee0e18761056e0c6415b81f100be070c18b87611292233418d85291cb242b43ab8675091200ec3c387890b0e0dc456f89b1074a449412289b521224b9c0d84529838627da18dc949119a21ec4a588c300be070c1f7876105e20dd487d834b0f1619d40f685870b0a2b7c5f586f91e3207d4298815d17fa42849358ba1178211242fa852c856f017c0e1831707de1d84178831b056e252424b42b785a6092c36f828706ea1d8443d88cd069643ec3c5912d03da161c7b782b70e02300433b8bfc8637017c0e1831707de1d8499e831b16161bdc2fa84ed10ce25343fc90391625125e43386f714850e964d883e48637092c86082d322622c120f8c05f03860fbc3b082f103e20c6c1d2894b1292230c43d88cd092e2eb457386f90a522c841ba90fb06961e2c33a81ed03ea16146118c0d24d630745e984490a5b13b48b545299cb219d43c3858717e90c6e02f81c30a5a0c5c99e825f00be18340e18949128e21dc43d88cd1e86) (q (ReplayFast.packedGroup 6 0x2fa67a591e097bf444c9534bd3905a04825e6d219123507060e0806300c2217c42a889903f647541ba867e889f109c22741f783ee047a0dac0d703692f262358fa6978b11bc7d34bc1a46a1ff25dfc23d1ff52ee65628a4a976f0c2c7d74bb5847a3e4205bc137016d2eb62fa9332974b217c40e4ba1862a2c2a5cac34523f52e465e28bcc8a1b053487b40a38a1a028a5c3c13901f2352a5c2c7290cad2e0624591b68b2b164446f859496db021c06980a296cf1ea42d64b2d81ee2cb25afc0c90ba52cee07a9052965b04fc08940ab81560b32590c02f1fed2c4e06b81aa9623021c8b14b0f81962c1605d8815108206aa0edcb8503b62cb257ec2651e552bbe118820c95db0c4c6fc4ae786220c4c7424adf8b622b76245851c9207240c53940378eae00dc72b4ad781a22b4e09f81aa920729945fd44df9ffe240c26f4ac594ca29ca103c029040e118255ac6df0d0a499a52ec75b0bde237c48b917a8d37237c3c546998d321a6c0414a159e46358c26d8f1a92eb14c48bf46558dee195201cc03912e927264e485f30bf2306a4e4cc110bde30222feca1b156a17f497989c89397011c025857c9393272453885f5147d17f655a8a1b139229742fe8a3e939317a44e589c914292b063a2929c817b417405e4abf8efe0c043a64ab594360fec50d8ab502e6280a55cc60f1cb52ad651f8ab50bd23fbc5384ab58be22972556c34703f52aa607d90ce954b012c9134aa182564e2254dca0907e62792548ca6b0bde2a22546c3cb1e6928560b983cb1fa9280e9a386c322e527360f6937e938f053c87b49c3817e41b486249b58ed226d24e0c7570f72128c98749bb8ec61f3a34bc5370a721af434b44b38a4a24aa257c4b30d4a12ba4dcc23d073926de70583b5076e1cfc3a283070d7e1b1412d929320fa10a40154305860a09641dd49b58de63f224d8c2c90c8a10d24d7c7b925b926b62fb902e8d2f128c24e86969353184c77e49a7892a244a4d2ca150026280a4cdc013141521be5af80131701214610f82cd10de2144400800703a926663729322932f1bbc8ae499181d23dca4c7c1c704b91336266819b09a126363af9076930f17647c6498387fe19824a0ca1f07e2279a499cb3b00762d9a494c5ef16cd249e5b6803b1689248601d8a009233477441a49179fca422a485d2af0a37146c3f748db87e2236a46fc58714c9236e122894091ab1bac37c8adc9197287c86189e6912b17d45204891919623d243cc853110121c63b3938a90b71bac3e64803827e482a2a4c7010a911fce1fd90930d8a1f4a3f7c6f70bf61f1a32fc4990cbd1e364f382c313a51e263ad911f26751cde99d84f91eb91bf63b887ac8d5f23d44798fd912864c2c39787ca8d074974961466f891a47f232fc6f720f1196e2f987651fe119563ad87c68c530bb4494461f8bde3f42300c76d0fa5003e418885b001d174e04280ba8aab04c409587711c55154e08e819c87af12544864201842e08021dcc3d7077115263dc8f76848f1b5412343d987b24cf2293c7b921ad13ee1fe935289bf1d8c32f44978bfe4c22228c7b521c50e8e45c88cd21f64bb433a93a717fd0cd609f88028633122c28b42c98eea4c820edc3bf158906c603f84968027004c0d885230ba5070e06b84fa836306c43ec81b100261d843c081c3066a29942d1852703b62984164863b0c7a0c64381877509be19842f4935511ee185c30c80d9074624cc49888cb11a615142a18553027e11c40d58841108622a442b845109da10ea1d1c7610745137e207862919810c660e1852703b60c64164c76105e21ecc49484de83b70f6c0e1878100260cd42d1852714ca06c430086550d62335467c87570cb61c0c3ba81db126624c449d8fd91196234c3fc89170a9215142a18437215a187c3308ce10bd20e842aa8c79007e0d142e08cc1184e0b2455c461f8802104c54189e726f2274a0edc1b10eea1c0c3b0833d0f161e1c33a93210cda2a0c954861f2266235446b90af119623dc2f485492606076c30b86dd09f2266232dc5270c020c6432ac3db0386149c0d8876105e21ecc19e8929223a408446a89330cea043c3c5837106620bcc30fc7030eea4c8433684492266154c2f490ae8c03004c2e9c52714c10b26207841d083e1f4c6598c9d0bd20b24165813f0c2e13f47fb45278faa06c226fc933074718a43c543358fb606c20e1c1b10b0e0cd20d8c1b10fbe070a0d8c03b002606c41d18527266106c63c080130a4e168c532803b0ec20bc43d981b109be161c3c086a10d621aa467c87e90f7e1ef42ef85e5069e22e44758921122e30a48118bae8a5323cc81c44df8f660bc43b0803b0026149c53281b10f021fa43a986db262506c63c08c170fd249ec1f1834f0ea61b6c60786e1117224840d88ba50d524eca1d1c5250a46303a00bc6db0ca9004e29487d9002614a4300853126de1f543bb90af002e1d843d987db14ca161c54183a309f21b3c15b8a7d0cc2145420789e7048a1bbc3b089f714860dd4249878b197a4b821d1c0130a521804298936f1461005e29487d90a52004c3008777215e005c29887b90ec20cf43ed87d514ca4d8c9b783db0eae1d341d182fd05f6012c2e9861f09be111436784f90cb61984951840f21b5196e3778abf13860b0c7eb871302ba247c7a1890a89bf09141f6804b05f6) (ReplayFast.packedGroup 6 0x434267cc01720e90b6e00b82da85bf005c16f4cc1802e3f3a65ec0172051324e00b900a9797005c5e54c87802e4062640c0171fa524de00b893698f3005c7bf4c2f802e3e02616c0171ed900ae00b802a8107005c0414c2784ce098c6944c23a1f645544984c1d84ea0e148c4489d802e122c44e411f8276047a60bc4c303ca479a52ec60d14b9070e36781c292af010c4ab44b38f6212ca148c349052100de17c803695831d2c56049ad8c1a26b2493ca65124d1abe2f786ae8ba7010c2e94bad8f8a2eb2089c1370225304607b91c4889f11a42274c0d819647221c3c757070d30263ab90b297931d5c8924b258eae4522199c75706650ce63ab8338800700fc0014a1587fa0b640ff82b289531ad425442b78eba0ada01ac6dd006926fe35e8b24937b10a4908496b802e123c11d9028822703d408949638c8e2576333843092b3005c13a808f2582062c9d5495781b22f224aac4ab10711f0e00b81731e664a521dcc74f0f85001e4bb8007137a25ca003c00712e61f744b5400792b61d6c4b18049008e058c4a488cd12e625547cf80070afe1e2c1b88375081a006c4ab400792aa258c0b18949119a17d43ad80070096011402383b91ac21e2c30583750a6215e43bf89568773012c023858512ba14c42bc87450efe255c1dc803b12b126f636d80749343051c0a2878a800f18244d08007142a256a4d0c609137e26f44d085ed142b012c0228a1497fb0d6c3a642918522086400743378eae0cda5fdc56121752fe6616859497eb2fd446f8a730b02297a5faca4b148e16145284bef8eae3eba5f5c14f23b244bc09581310ade38aa5e0c0171f4a3faa5c2c26716d9030e00b8f66812f412406180c10a3a145c04b8701249d2c1e5d693330bda29ba337c0170cdd174e23785d2930b00b45e0497d82820c4c1be497b884e11a421e49798c8e1d324b7c02d01aa1ffa44bc02d01921fc21c8c391224d0fd608f889707e925a63b987ac92bf006c875836890d71d6c3b18c2090a3122c5c2483981a24802388c02f005a342a0d7c6ed11e2230c27781ae8cd3086c1a3838123820492332c29505263a8a320cd551aa20a446ad462d89f2415c2f58fe511e64d92300c2d321ce0acc7d6925e84d71b4412082c304d504f609e813b1db9174e018910485fb1d5c17e83388a1304f409044df802e142484644b5802e011c818442f868a470a196c6cb09a10c961898e20859f1de42029034859b12647e392ae85630bbc89442af8eca17cc3e342ad879643ca142c6bf09a1077e4a588f103bd09fe2b285a484f71bac388427984aa100c7114017802e25ba108cf411e921952103c72f1fe107562f7933a82c717d432a40c584ce39e2055c44d1f75028e3ae86771f69015631685ac80a7021406480a30ba5013e3bf875705ee26ba00bc753002d013602480450d961b0c15e400792b617ec4af4003818a1b7406286d5007a351c33280031bfe038c7cc4003809a344433280031c0e001c4ca804f00a9000e029804d1a22000c062803d1a8e01046e882310c82190c6f98dc9095625e41328dd901c20ba202ac04d1a2219944ca84ab096a37ca029c6df01890136001803d237e351a001c00300aa3442001c00304be01340b1833d007a351c0208dd1054e3764002805304ca37248c4830b064a0cb46f18df91ad90156108804c80070134062803d1a8e000c68880dd011a09fc10380b4800700f46a380411ba20a9c6ec828d0006014c8b1404f88fe11f46ff84ab1be501360208dd1007a351c1538dd9051a000c0298de903aa01348b18d10809b02ac6e080411ba200f46a382a71bb2075414680c5009a013c0288055040e077413e818f1b9235b418a8850840f01046e8816304124b1406280430dca261426f897a815701046e8803d1a8e0a9c6ec80ab03ab031401e8d4704be099c68886dd03b902ae01e8d47008237441538dd9051a013c02880530155058e01e8d47008237441578df1054e3764146804d000a000c027805100aa014c0ea8f691b92081c12f82791bd20a04166885110d60c5441c8d6d030636d41d0816284f30f7c103c0411ba207547b48dc9007a351c1538dd9040e09941318d111bd208460cd8e02840f081c0ea803d1a8e01046e882af018a1ae4332897b12fa08444c287d30c021ddc4bf8f750cee381a108c0410086137a103c0411ba207547b48dc9007a351c1538dd9051a031435e8003009e014c634870b25061b5c0ee8d1104ca0b3a0eac0c50daa19940208dd10cce381c01e8d47054e376406289690e1a37fc071847f0dba1462062c03d1a8e01046e8866518d2075407080e31bfe031415682b10d9a10bc703872b000e25a2062c03d1a8e07540718dff01ba34440708dd900f201046e88665018a082c1089133039619a43338dc9050a381c3958265000e25f2062c03d1a8e075403c807b008237443328c69018a00f484b8d46818b081c1068f8f0133026406241d5807a351c0208dd10cca31a40ea8278800f001c3868dd884f302fc0118021012e02647c792fb08c1075601e8d470082374463490550181001e0208dd1007a351c6348665160e1c2c0208dd1007a351c153822d01c20ba4003841d1bc5001e13d8d11007a351c12f8003009e014c8a580411ba219940038c69160e097c13c82771bd2372418781d4960f0a9c58386691279))) (q (q (ReplayFast.packedGroup 6 0x3b43374ba384961b7c36644518e0a11425c8d0410f912d8e23591f2838f071c0f54b61845200bc0a084c0918b03a424292068e4f123489a450388e22314281450588f2141228cc0ef0e4e123428c4b4b854e24f25a4c0f523612d0e7159178967305642d24b29a26608c45f14b1da37a3d240b14b1b940e0dd45404b1780fa4e1a58ac025003e097256cc5810cb617cc7ae4ab380422b62107c1cd041d2ac655985ef0be62ac2559cabb0bd62aca586c7670ec61d945a54aeb81c2020a570c7c5175a18246ae4adb808e012400d4ad9803e0c22561c8f30c312a9e1768767262929fe02482310105240e306890294df090c9d149d7984e275a531ca630bde17cc58a4a63963a17e458b426396522c8c2f58b1a818b34dc062826304d234c2062c0c51a55296628a8da71dd23a2478083151601295e5a18bf1154e2fcc97a8ada946f4a042db8b0c942f3bac6d285411ded27e607a8b94810301ec04082e893d3281c1f989e293af3a0c1328d3493ab26b42f985ef14ad270650b8a0f09f2286a4cbc9eb07e6275a4c1c033006200b4693497787de27a249fc3f107da28321a5c767069523ae52c85f50be628da18cc62b063117de2fb88ea92072eb42f78a3891d72e444d68c1e916b25244c147bf92a223bc98547bd9d023b1c1898d9e8df708948b643a7848a0fc41d346f5894227021e9c3cd07ee440c1c288b507a50aee3f087d50ec228cc3ef87d505762a122bdc6f526810aee15d90c3272a1efc3de88eb0ec21f7493d87d5079a0f3c367890309f224fc5788ac31522301437782c30af61bea49fc4f90d9e18b452a897714c60adc6f4877b14fd23ae93d87d514dd22d60c38c0885770aec3ea89f88ec30f349cc42bb879a1d4c37082bb07ee1f543b088b5141922e698f90388ec31f543f087df0fba1d845de8c050fba1f7c54087d505760fe457886ef0d9e49ec3f08a73152230ac20985250df624fc47680a111e21b4c38982c3158522d63ea927b0fc21f7c3ee82bb081e1d84481837514de22d42f68a44916b14543048ed88ec3240c51984f915091b4e12783e08b733a1c28f85d501da108a1d1c3750ec21e2a15dc3cd0fba1f843ea8903230e3e7c3a987df0db649ec2f28a6f05760e8c1278f53079205740c582eb0e8a0f8414482bf05a628cc36d87530b72193c33a86d3169230146018ae106ea1d8436789968da7149495c88ed11d623c43698a8116c230cc1a746d38d9e13e438b45b98f6210dc324915f14aa149495c88eb114e150c2c38b63219230c21d1c9030616461c94992ad086e00744ea84950b722abc5a48c0518061b4c1ba862d09f22fb41d184ac8b7310dc4ea84950f62240c18585250b72161c5618a8116c61b4c27c82ed095a22e445a90c91fca30c45758fed002d16e62928495086e240c4738543119e23244828fe50b7205747f6801716822f945f08ad9270a2f724eacb3917462ef41ba87610a4a237c89042bb879a3e7c2f287dd0fc21f5448187530fbe1b6c185924722064a4c94d815d086e42447a785f713aa28cc36984950b6e23b445d82bb095a13e45f04efd8fbe1f545424edd914e152c3978544857b1c1412a8403041243fc7fe809505793a1e03f90b483e71b3c27c81f2969f143c5a74e85827206aa575c15d152216da378c6f10dd62baa67cc0f902720e847fc81aa982709948dd4aed81ee2bb25f1c00f06660bec1054291852247aa5edc4c3088d2d6e1a281b31826047a59fc0d5240126863ad85ef0f8d08462fa82108f0f177c85246ad81b21e2c3c389a121351aa635686a92701059607c816494b705cc74249678ea21d3240cc76310321d6c53d875907ee259c17f83cb0ea233e240cc7650ec6296a0fbc9510bde421a05dc9510bde4d0a01bc3c7006d003e17b8332801700bc09f80d70fe1002610c800f103202ec004800b03ed2c260aa9204947b0d1409249c58192406c5af49bb87e244223e7c25507f20ae2314c76712a223bc2f787af0a4a16cc35686b10f9e18a44a349518bde25343e686f70bde253442d8951147d262e23f925092a325342f787cd131626ec3ef894d0bde1bdc47d89509317262c3ef85ef129a260c47d8b5a931717bc4a68fe313761f7c2f7894d13062f6c81b898a93771f7c2f7894d21fa3f8c5f1495192a240dc59f498b92a21f324c1c6f11375143e2f4850f130617b451e4989821e0dc47c5415f8b0e057a4c0c1e31fb921de04880b48a1f17b42f78a44879f0f3c287824f05f22c2436f81e9257d218e16192b687af1ec41eb479381de468c838851c8c7302cc964908c863b1e4c43a426f87be0f6c1e583e3077a00b4018802f131626244c0824305de18e4137886310ee0c7231cc6d10fc627120d8c1b10c7121d607f92a48d031a044728874981b0a546064c07868e44324dbc0d30432301c5b64017802e26da34cc0170d31270600b89c0954b005c5524a8d802e2a32742c017252939e600b904e9caf005c9924e23802e4e6a710c0172755381e00b8fd49bff005c84c4303802e0c0a6f9c01721b137c600b93668ae3005c2b8410d802e04326f4c017213d378e00b928e9bb3005c7a34dd1802e41326e4c0172519370600b92869b6b005c8134d6d802e49fa1f2c01707c9356e00b92529aa3005c80e4d4b802e40326a3c017210534a600b8f649a23005c7994d0b802e) (ReplayFast.packedGroup 6 0xbc306860f088a10542288d871b1248dc6bd835b00fe01dc3888033005e35fc26580311aea015c02e805b0c92111c6c580230f0a0fe405a8d7904be1c3434082d086b700cc0178d7f006235d462391d91f3a04ac1ad864d0e991146016814b08a230dc6928bef15520d6c91d445182962aa41ad81971ce632845f7923a888b105407d8033006200bc7b58c471afe36246ba84450c9a38aa222c56f0c150fe613a92c08783010c0208e2c87630ec41e0822704323a6a1e0c3b11d22087475843b1843608a41128e94875f0c4418a8e7c869b08a4982433b854e09ee116820a84d74bbc1d0882911260f020fbc137068a24642174017879a3e7c2f28016818b240c5dc40a385fe15c204aceaf1db21c34771401d8a4a297200bd27b05761f7c3ee87e1002e00740628095248e27a40518a0683eb0c1c56040a393e6293c3148a68803b007405187dd05761f8404a801703ee491c3a986db13fa27bc51783752332237c3c7894881471f7415d86db0ea6025400b924704d6028a00ec7dd05761f8404a8017014607dc37592470ea61b6c1358ac5003a252c0fa401d85761bac478801d171a0c5a135ca0113c227c4528837524fa4a6433a93a7149907de92381f714020fcc4f041f795362b1446f8b1d13be0fcc4ff40a3802e491c04a87e105761f740518a9b03ee09ac5258bf5148e17cc39b426b958a237c475873683ef27f41f989dc8147005c92387e105761f7405180a10da60afc135841d03ed09ae3758b471112252c4788a4b062e28920fbc017079a1f7415d87e1248e028c05086d308263d4c0ae90bf012a1b6c12782892266168c3a98ac5069607dc1358c0b136637fa0fbc75b2332237c4a48ee71d9e152c7508ded0622301a051c7530db6028c562827b2332237c4a589490f1e007445388cd26062cc41ba8afe81472d1c444894b1496289400ec8f1117613e48a3834d095d005e04a87530fbe1f8436d82bb0fba005c1f583f7003a028c5dc81f7168e22244a58a2511e21bac36784f9095a1c4c2498ad50586273a0fbc1f704f7297c135c3f915b107de37587530db61d6c8cc88df129625243c78edd10ca23c445388cd069e4c0c7da87310cea1fdc0e981f715fe2b1c54786cf09523cea0fbc37506222a4c1358ac881470e7c5408a070eb6028c47d8949114e233452793030d362c6c58c40c5958a2fda051c5fd1391007600b83f7079a10541f580950ea61f7c3f086db0faa0aec3ee839f003a4e9c33a80a3158a0314540875b1f6a24c44a187cb0bfa240a062c0a3158a1b6c3a993a70cea0fac37580c5228e24744a181f58f9a466444a40c581462b1436d8753274e1a1c33a877b07d603140ae83af0696149c5c48903159e2a747f182c304f503163a986db0f76382c94992ad241210b401180270e9a2a8456080770c1202d48e340a38db61d4c9d386750f761dec1f58f9f168e2354433894b129223c446680a31c164a4c9569209085a009c3a68ac10c12293c19d91471449028e1f588d510ce252c478877b0f7605741d785270e9a14845278a4b03ee451c5cb401d802e0fdc1f58095079a3e7c3ef87e10db61f5415d87dd0f7600741d783b10146292c3788b4710ce252c43489471fb2252443d815d03ea295c2f780c483eb171438486cc814705743788753158a0d2c05188691296219c3ac89af10d5028e0ae8ac5069605cc56280a303e90d2e29281f683eb07d45d440a3958a1bc405d886b10ce2524466834b0d36028c58d8b1e8147028c533434b96aa2a0497b8ae483eb2b3c5d58b33088a2e9a062ca57146e16dc2da84950e6a2e7c5668b2f03ea2e6a00ec753079a1f7c3ee86db002e10547059293255a3ee4013807d23ce154a00bc753079a1f7c3f086db0fba461c949929b255a48248488027018a440400b83b51f721d1403e8aa1079a1b6c3a991870fbe1f740629101002e3ee41a581a90fc2025415d86f1255a00743ea8b0d1bfe17dc3e3894d0ff22ee45fa861887f313e42798b8e867729cc56285d721f62d12062c6db0ea60f348c392ad004e4a4c94d9091241202547cf87df0fc21f5415d87dd02ba062c0b98181030e0cec1a58fb903d6194433a84510b72108c1b885d5242a30540a7906d097617dc30380c507f210ac4a588f1097a2b8452c9147153112f63c48a9a89771dec2bc445182ba424490487dd057e195c58b926108a21dec5504451a4121f742fb860707f209ec215c85b26762a6a13dc94b128e23c47ec827b0d4a1b4436785b715390fe64f48ae114b221745e7434ba3a6108c938823b0ca10cee1e69187012a1d4c3ef86db0fba43d47a7877d1f723f7403e838b2705025621583cd07f2461c8c082551f3e1d4c3ef86db0fba1eec04a9293253612ec1a54095879a423c183874b07f2461c8c090631f3e1d4c3ef86db0fba0b4c30086d3008a025426584bd0056416c228833b0b1510ae1e683f9230e460412a8f9f0fbe1eec0c5842b05a61b4a215c7530db61f74949929b255a10ac1a5c6cd0e0a198c1a58fb8971b0afc05086d2869701e416c929e83eb0dd40fa834a90bb27a42f7895111de2e3200bc3b5076e005c3a286c510b9005e7f68f53002d2f7631d8677184500261498008975b156c5fe470f8d524c5219dc48306763ad228fc4850a3d12b636788f1117612b41a6870e92033204480415782ae)) (q (ReplayFast.packedGroup 6 0x15946328b49016e20bc188902b19a6066c0c68c3d18ee179c068922480b700040ed87b90f6e1d243068c9b1946017465080a500b6035406d8c371912062c0cb819b083a31b46238c911f1632346088311104220b4131854d0aca246c62e426394c6098a052c481026a029413f8c5c814b04ec09b8c8d084a311a02dcca300b631742b28bc680b702942408c9b00b609ac23c8ca505171e9493a426b807e09ac6238197030e169461b8c6d0a9a24bc07c8bd284d700fc01787f1105a16942a6891a80b702940ad8155191a311c02d859d178d016e01f8c9b0f6e1b0435d87b50fd209ac395805b016e4434603854d067a3dd4642405b805e0c4c1888c831922066c0c68c3718da192402d8c9684d7104c20c8c9508aa3242052c4810f6e1ed405285ad02b63234112822919120ca46524239890215940a885aa8003076c16880011942015e3098cf280030b4413587410e8e1ee430687b70bee15f40a889cb0516076c0008c9b19d2015c11c844505b20d842278b67197d113e3db87b5044a08a4658832919ed0b6606380d701a2032c0418cb1187a310c16c91be888b04fc0a28c53197e10963d491b686c3010c7fb4239805e00b462981971879015e237913d19ed000613587410e8e1ee430687b705a217dc2be81511396153414581db0f76184c64c84d906c208e4212800116ce32340a08c4700ae06640c38c95192231b41d0892916d510960a885ad014b1e943d48ca504523232000c4d908d6010c309860d00021ff43f88445205622a427c80a5245648b461b84250656325a11cc7490f6a031c06a80db010630dc64482390466065c0cd8c830666311c5d08c90888b11ac02187b90f6a407c1e2c4a70bcd0d863dc87b7133a17bc4cf42d1851609ac0ed87b70f6a18346518cf519d60364021846b19fe0b4420e8cc7028a0ca468082291fee0d6e017802d18b2065c61f43298e4a1e943f442d199ea32d41688cc706471ea483442d199d611ac02180d90f721ed411281450bce129c1688c59030e065c63f8985187d0b460a2822501b22c82145c26b0e761aec24784870c9d09ae0ed87470e8218342b98bc7194633d430a8cfc83b7076c3dc87b70c1a17dc0ed83230c1a0b44145826b19fa129c67f81810322064c0ca8c7f18b230fc88d80f701aa021c052880d104a471420f8cc685a333fc3dc86c70d761ed42f3819309a10a2e0ac920483b7076c20d82d119b909ae3dc87b50c1a179c22741db83b606040bd817d077a1d2420f84211f1611420edc3bd06520d843a3874113960c8c3db87490f6a18342228421078a105420f8f8b03b61fa43c0826b0c1e0a2c63d8c6f188a15941888c7509b22c2a145c7810f7612bc1458c4f18aa0e842b2835b18a112be3dd8cb919860e842b28cbb06b71364508428b862230440a0882911060e0c10a81bb010509ae65a8cc718fe316418882251822050414541db8e9211141de860d0e8e1d044e5836108420f1420f8f8b082a1edc36486c10d761eec3da87e30e5609ac072880f14fe085411b83670506076c2578cc718fe31646728ca906b62bb2257c7b90f7612a62f785f5095109ae3a483bd1f161ee43db86c90d761eec3da828703b6240c13544a992662f42135cc3f196a331c63f8c5919ca099c188814104d5111619483230352183402b84210889113e67f860f19f511161b087470e82272c1e28aa9083e0ef43a4874106ce03ec08e81bb066608ac04143c58f6e1d0436086bb0e761ed41e2872b0fd2107c2cd87ac878b1d1c3a0848f090615ca194c421089e18341e283bd032606443a387410aee15f41b087b90f6e1d2436486bb0f761ed41438415083e3e2c22281db0fd2240c3c08ce518d230fc65a8cc718b20d14194444f889e0f143a387410aee15f41b08415083e06ec552821518ce315c6628ce308ab0c440fb4451877a1ee43db86c90d761eec3da828703b6240c67f444f878a1d1c3a085770afa0d8419186c70d761eec306817b031e134c20a8445138231f41d08ce2888b120430687e30b590f1619183c5083633621e2c7470e8215f42a68191032606540c08c4d18c630ec639813701ea021c090882f2056480c59f925b19990d863a38741029a05642bb435b868a0d0c6348cad029a29fa191ccf505a31ee43db82a58c1a240c5838a4480b711c490d405780ae016c07d805705a210540a5860d09d21ed435d86c10d8e1ee46518ca1030e179c0cb8c6d094e30dc268808701aa121c58480a50b5a15342b2880d10261e9464c88ad11663294335846b09b2115428286590e1a3214644835f05490b461b0921680b72aa41b0805b23e10176651860f193d015e20a805d032e015a0a4c4db23d2207c22740578826015c20a805d030e03ec554923706be0b447388d251c5e38f47088e4708ee01040a48199136e099c72a42d189d2105402e81870c1e38e46908e0f033239447d78b8504ce0c2c408889307890176737860f1ce5015e20a805680b73ebc3ab8bac80af015c01680330c1a016c168805d1a42065c737405d81f600c458485670ab64a943ab8323032e328402e8e2686471d5c0168031186e017468a42d19cca065c68e405d86461d3202dc057005e18346c28d87006600bc6bf848702a200c46ba8c470e22132c90486490b4a19346c08d8b0c96159c5d6915f1ed2259432c8d7680af) (ReplayFast.packedGroup 6 0x37f2168c4250bfa06ac4208843105a40ac8d882d0885f1ce499640a79a8238146b28db11dc23c24053842e8cdb038c56e44618cda11824dbc3e30fd10eb63dd83ac933f2b4c0d581451b35174e27e85d31bb608a43a4495592aa174e0d584fd108e37746f285d31b8926766978dd71aaa365491890251235206e48d882d10822b4a053c82f106640ac40d80a705862d7a4c2ce6d1b7a2e5472d4165811205921a1c3450686373a4b2c9650c263b5c6d58dfd085e3bfa4b2cdaf1dbe380c2178f0682ff06146c38dbf02fe39d44fc8e4492ab08943a4428f8b6a0a3a499cf011e163aea459c8b31c350ad635c86bf056924a68c4908506cd24667048e130e1a38322d5c5ab1c85240e6248c530e1a316a47dcd950e1a36c246ac0d70196355a384c14502723782293c8d50e1a381478487091dc2149c45948d59d723ab470a8dd7028a149a2eac26b1ac63b1469f8edf1ce605142ea42fb819603446834213a266084c17d8332916738543868e1e915b368c6cd830f1b1d20862db8fa90b5513de71a8b951c7d13c67c985b7112600bc41084f709e1225664d8c890e1a3292449ce671c8616dc736846f005e3ea243dcf830e2521ae1ed887490bb3bb42558d3889b313645b14361897e069a135c26b06c120a631585148d07071c36644cf899e1b74322931b0d05006600c922e84d7035c135453d81e2030a1c1c6b90a790ca61c183288f9b086c74e4711846a4212348c2251fed199674587cd1b55192e11b90848c831a44041432d8cca190442e8eb8801304ec004408f811e02d20fbc5c10bcd004622884250b6e3e4c38886810b5620a40fb8010864b192c19242b9857246541964285876a324c14283b690bb0a5c749483d8fae1f6c2d1483181f64eb239dc4af0e7613bc51d4009868e0022414c5b70d0200fc59d427f807e09fa19bc2fb066d20960a8812c90433e4c2d58681007e3ea2331c6631cd5204e11d84bc8ccb199432046bd8d7a42f2283c6b926e11096212850688cb12042324445888a0b22408c405220d11162ae866084fb11146ea40198032259a139c27d04e5203e09f8ff68b6b04fc2da47f78b6e38947068aed1c8516d60a285b4851f04fc0a28d9880a7098414780528f9b0c4c76b47cb87be0b7c21143259af20c947194749828a3fd2378c043008200f46a745d787be0f2c8c4801b0bad1a7e010869e88a31144378427f808609fa2fecd831cb6390c7128dbd1c1a08942fe45078a0e359c09d8d7a8e8f06ac27e884320560b423a0c33d23260d2239dc4af14551c5e021803f1be91c563858b0109e62bea384c139028a374c3868de488a3035c22846f188a2036c0698d1e8da700bc018802d1a1915c62b8822104523a3a1a4c3491d9a37ac1a38e9e86930d246ef83431b990d261a283491d2d1b261a283491d311b061a28b868d3f00940bc468781b200fc09c922920651a066db870d1b85198e71d870d1ce9196606c93068ae700fc2b9438381ae0e0a2dbc5b71b050ca61948382884b04fc21244fd82724dcc0d544f189fa13c45c5464b857e1c342db85ab1b8638a47098e630bfb0d1457645d780321d32194c0db065117560428fa1160a210c16191a88b7311ac73445b79af21c346c545b59b261c346ce45ab9c661c34724457782de00aa2b9c0430082372a2b8ce7f04463b822b7c84f03b10126024822d0105159e2a6907e822b032c08a452781f22d6a26ec08509b9141e0a0813f026e36e2282c471087912f60228aea897706ec28e445592ee2b2a228c45101a2036469644519a2e035471b436186c235240648d16889f113c22a8450895f13e42798a2288ab03540678d0288a3347c0648d4c889f034406c80cb1a11111675583451d6d10960a281391ad10f1602280dd01050e0e88b85071aa50056242801486c303440658d0486b71c5c34f8714802b03a400a434d844a05046dd8382865303346a642d990862b4a168cd0f1b8e304c6d942919b5a362c6b78d911b52036c148427f807a3512135c0cd01a6340a131c2c51fed08e61cb87e8802b00548d541db80862f12096c103025d045e90e812c822b04fc8fa8116814b210c589405d90862b5a02dc56d0265015e36f80058ea2193a000c7b90f6a1834000805b000a0174308861300ae33c46298197030e12040aa85e70b4a30f463b84a70a9a159441c8c65101a03e441891b080bb001402d80010f721ed43068cf518b2036430a8cfd19fe12040aa818706b6065c8db8c7f0bce169461f87a50f52129c2b28d01198e20e40018145069a2032002c05b0002183400280a519ea185402e8cfc814b1834308861319e201762408322800b016c0028cc70c2632fa002c05b0c1a0174002861300ae04540cd818d0149045608787b90f6e1d246698f8b0622098a052c613187a03443dc860d00ae1ed463b80a5078a4802052c13f1f45001602e805b027e00bc000860d19ea036430a8cfd19fe1204002819b031a30fc63f80a5101a168c2d287a502a23404001834c814b255459f925b19cd001606c813f005e337418881ab2416211400280f5069a31a468087a50471017602d813f0002153402e8cf501b2185467e8cff0aca31a407a80a519ba0c4490540a581ea04fc0cd818d187e31fc0438121107a20bc815882312aa2cfc7e1811480bb15343dc87b50c1a1844309805719e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4060f081a30f7213dc2d886d905c61c6c5e58101212a3702080c1a1023a040429341e18c8a07840b8816d0f72182c2d8928b09ee069c9d4811c81e302bc078424d871a0e2c04141e18c8a0b8c36c817102da1c6c3058dc9049a07847c3464f8a964532322c60b0ae517f67818eff0c2a397a262c4c5150d175e177875b0889174627c8ad88423161c10845cd9122185a129c2530a9104f6384813d1b7d16de97f83328b6b3bd472986111df115ce2da85730c22184c78e45b59cde39cc3078e6a8a23144428580828b6301fc2e844f78e3613da2bec24d005515ce79186151e4d149e30585cc88a3127436c87b91b9202cc126845089ef1c7c074887689e31264474919a884b1c6c21244d395122884506801314a9133e4f089d90026276a266c6131e0d131650f803b1415130659e85fb16a11146269871b0d9911162f785250e1d025e0718096884b1c7c366441b844e089477143ed82aa4cba1e0c48b24a10ec6447924a875b14947df435b94360fc44f143258f5e1d8c8378ffe85e7250c49642b9922e23ca02bc68500ad00463ee87e300222a0a13ec5ef14d109be51684ed147d065629893488023106400840a787da0fcc4ed4011814e0654008419f9ea22d7a0c6c46b17990046053818d0021066e35d86c709a10046053819b0e16067c05387c10fd2103400887770f6e105c24791b70cea15fc2d8927504de2b7c03e813502a21b741ed83df07961a7438186610bd215743398bb904fa191426683ad208e185c15c88f911e21e341ad427da3122ee42f4870b15be15fc2a68f95075a114413e861711f223c41ad87470bf90b465398a6517310a46213846908a50a3e30981ac84ff22a4229419f8f4a00420c2c5ed22ed0046008819f0e16029c008818504df1f043f485e7081a063450141858022029c38587c10fd210343bb81850ac205443e986b90d864cbc26641858e16004405387c10fd206142f4840d088a15fc521870b177213cc30b88f7119a2a1c5298a7d03121d747da418985e62a1a0c2c011014e066c38580a70f821fa43bb840d0fa6106c20b84a70a9a135c24391b7031a2ee452184f30309004605381950fae00420c2c451030a16dc48c8dbd1a3e062448d4185884a11440c281aa8313409490041859082210c416902b030a20e46d9891b1ae106166898d0f012b03e48d84011814e06143e08011012a000453a40958022029c0c2819b08a206643ce87a90b3a1e040c4855b0aca155490e9151067a09bc04a426ba6c637c204ac3b104d602541e084f1104102562da81ab0e92211c04a89570c263b544b0865884d70ec413583c1112509ae14781ab0e92211476d84c11da5062600880a70f820f2c1ef840d07b61e743d4826b25520f2c1ef83bd2312006c0c4426b8ee215f43a58369077a0622008c0a7030a066c22881990a9a15840088903112a206c13f40118f52029c0cc85610aba155c1e5840d07b606140cd8451031a1e743b887810a9a3e5413586090bba004439d827c84ff31ac632870d18bd09f6228874104fa03cc1684011884a114413f8f930fee0c94008426b884a0f7c3c091890bae0ec42b980f304de13dc0d58ff710822114423882d0242273c23c846b05223af20c2c185014d06265058a8b143e41144e941858e161e7441484c5097e193a05bc2a50c2d029e053870b016e26dc2069242816f106c053870b136e10342d887770f6e0f6c135854d1772149c0c2818920b2105c1ef83e307961a7c331848f24ea01f40a8869d03d61c0c05b84cf0e75198e22886631486267c27988411dfe3afc6af8d3b102a0a545af4527814e2ee438589b7081a0f6c135854d0a4e123c93a807d02aa056c0a8869d0e0619842ae8d1b07be0f8c8c483ad016d199618183688a4f029c5dc83db0a9a105c1f18663148622cc33284f31dae3bfc75f81450356210440a882d181a1b4c6af92cd1bf90eb62798a4284d7029c0cfc70b15bd029e05387d7000e103420d879d0f4a1ea43b8826b0f7226bc43580a70cc619942988781133e2104422882d033e06242e685610a4d067e1ed8d470b3614c43dc80a70ee2067c0b683ac84d7029c2ce826a8a4f22cc332854d1396149c47d8965123615747028de116c237da109d0b9042507d617f81f487db0fb44bb46d3827228f2345c6d110c51a0601e88968cdb08844be4669842e1a2a319c779102117562428bda8b17085c934449b8936162a2e9c63310a1172e56d8bc0821b009408645b98dbe352a2d5c77b1cad15c63bd8e2288c31b2c6b643ad88c215742b085d7075913c623c85b8875b109422887810a9a0eb439d87170e8209fc27844618a621ee42e58dc925161b0c55f81cd08c22b021d6c6dd263509fe4aa85d284d71f5c1458609054a27020bfc82d1235029e2cd870b0a2a19b42cc89c90baa16ac2ae85610f721dc42988f4d030a129c2ce859b0a9a1ea4145840d0f3a04241d683db0bae15c4369842504fe09ac3c0899d02fe029c4aa8ff7067a11d423780191e19175638589c90b36166433687d70c121ea42ea82a5854a4cca2d5c9750a2913de2d589850d0219a427b870d1c610a4638682911bf600bc4ab49cf9ad637d46ef8b611c01199606b80d91d7d006681d8018816f199405b49cb9bfa3bfc7928ed701f22e524e4c48b097527067918ec50e1a3ca205bcdab016e) (q (ReplayFast.packedGroup 6 0x115449f8a208f331cfc1b347698ece1be43b442d7a506412416b476f8fb61dba3c9ca4f0026286a3c8c01313d51dbe2f185d90ede29b22bbc16b0aed1dbe3b785e30fca0fe23b7c5e315151da61f9905e8ebb287c543899b14a51d1e2fd8a428e830914825451b8bf6146c81f43f9950e1d0452188ef0bf60fe23a0ca53267e290a213c42708a516962d28a8084d709ac9a5473ba0f647da39bc8790cd91c8e1e38c088e3f30a45a9803b16f11c6e4908a1280bf1be402f408d808a023238bc5870e6d16e63dc85b884d303bc13446ab8c562e02354d3150d561aa238ac48312c5137e2f084de8b7317742dc427f84fe1fc22cbc24316e115b6077848b1aa100462cb801084e715b4098409184e60242264c0cf09911b4e52086d313fd1c3e2d180028e133e6c007801b0efa469234ec3850daa1d5c007924100361df44c044c989b61322133c2670d391bfe2628a8a8da7284401d8a44866f263c19b825c86d31ee47bd409981321b3219ac33506d11b2623f869e8d7f283c1f889dc8d73131c28a469f898e469a34ec73b14e11a0e37f86088ce7283c01d89fc84a7094c26983f307e227ea332c75b22b21e2a20dc41b16f913b655b82c315c90d2627683488cc708a43e646578452088c73d46558cce2bba1a1c6c906863782320c5f51ab916663bf895e876339442cc83b08c07038c7b945b78c0616dc79084751e1d181e13281d68c0711dc30143e587ca2daa301c47108f23c4a29ec53d256516de239847b1e2116d62ce859b0105001634280048b6300fc01e8d428a7b1a3c32044c189822d621d7c53d08450c3e1d78d8d061e365a2d2c86f18011666308860f1c9d142e580860d0e2a2c0a27bc2370dba1a0a273c15b0b490bce279861b11ea23cc7ec82f281571da405544cf922e2b0a1d8cef10c2a395202fc3f10762017a264c46b203d12e684e8948895f0e3c2bf896886df19dc1b743f58eca0fd2226c44d1186241427389cd13691096382930087eb1d9c1fa441b9856004c5ab43f9929a1952192c63b06490fd63ad8b4c87cb2f945e1801316810e9e0f48ab4872323f433f436fa70a23fc345429f87e20a7a1a6c949128e434c2594335a5420dba026c4a30942013401541af8d9e06ba155c76f0ea2454a151c9bb1e8a176a14fd3391e8a0e9a004c0cd001109d642e8ef282cb2b6c332412d8112033c096816509da0aaa137c235003507ae11a81ea80ef01fc03b42698e52147a133c4af04dd094e26789e4840704544fb408d811a46fc101802a849b122453f41cb83960a7c12e41e185ba49820d5c7a30f321d3209ec6bf0d8a1caa010c3f904ea0084938412d819205948be9114822b274c1df8a1e8007000c07e800314e904064758a7681fb1f745dc40b188460e3c3f44081964e2af41df8b7e8007040400186030fba020203bc0770a3902064ea81e08007000c04091f10341026e650809b19e5000e04081010346180c2da80030826107427b89d5027a38747398e031dbe0e8407c834507ea2e1c14680cb237e358a001c081034644b404086030b6a04044ea800309ee38747398d631c06022446a8cf88007000c0d1857301d2103c46287271ce63c9c6b180fd027a3b7c78a8e4b11aa106c988409d81b22e1a04dc61519f5020608083e50102180c2da8573013627548f881a7035602c425c84c3099209343f4809d0846094c6d78e731e4e33fc76f8f1505460c442a081151ac502760a7838f0259026e2b985b5094e0cd40c1809d069a13dc1338729083a1fa42fb8781027a03bc7398e031dbe03441a286450e9209a4114821b1d1a3ca4754848d01364622133c5b5094e03f413385f71ce63c9c0a38644869b02742078413027a03f41338ab10c8a39ca19ac573034e02c4261834d09ee17dc3938daf1e2a000c7938e0308e6150419a913f083a4e3a1a6c573034e130c05885b5081e104c2fb87270b320d32126d1830a16053c126812c84a72c5c1c8812c83573f8408183f7239d026e08d8d29010608cc2db408187ca040430185b50ae6094c04e809b02de275490f8e731e4e051c06885731ac606ac0428267160a03f41468729010103f67628ec10c2238ea04dc60307ca15cc12981a701fa040404d41ab956239cc7938d6301a2051c04291b30355027669f8d3d0c22348a04dc57313aa05e467f809d0136109428a43e5820216c408086070166069c30180fd0166129c12f89d507ca047409a8e731a7e191640590e08c0f181c28a43359d8a39cc7938f291b5e3c5470180d70a82089c07a8334869b3b147938edf1b5e3c5418885410699180e08086028c0f040430387e30bee07822edc3f11ee116c630185728b333b7c79487851e4d13de27b8f06872303bc92c82e925fe08b41c84527893a145211cc7930a29078e3cd87910e99077e0ef885a82030404322416d8412006a0a9c35b1509040629381010c1649e2080c16d0a4e04042cc81a70c16176c6e4936f0fd2078c0a982390239078e3a590cd0e4e01dc08e81e30665166629381010162182c9b7873d0b321c9c83845278202145227bcf030c22397a22ac45513b5114652389a514bd094e074808e8103020432b41019a8e04020f0cbf51e4d0406322810103c2127492441e1820212743dc81710c1637249b7872308a21094129873d131e48ca080c1010c8902463668091131d) (ReplayFast.packedGroup 6 0x27d427f80770dd61f845dc8a6b07e2124624a8259040d0fc65dc85ef05de29442928871064a2ee424883f10bae43044f245d7966e2ecc27d8ad0892314942f78951069623bc0ae92af0b6612445c780770dd60fa42f280b3211a068c27481a9222101c603884ff8ea61e1a267c1a90c3901c60388a4900ee1bac1dc89a1129601dc375924d144a09641dc407180e201dc3f083b911be133c38b924d00ee2c745c444cf877217d451c407180ee133c2eb85250eb61bac3d787e10772237c4d084450bde1fdc038894905ea13fc45388030a89175e3ad80770dd60ee430f924d15e9133e292875b00ee1bac3d787e10772237c4d0844512921ccc84e407780ee0ee63ee87e1177109be115826e86af0bdc3ab91f123ee0d5c7c540778fbe01da1adc7b521ca4ac4851433f8efe43920a9c60d11be02ec2c08c0a80ef18341f486e3067e0d6c3aa85e501661b8403b83b90e721cfc54087d52182135c0a9860d149230a458f8b790e3e2b8c46f827d0eb60bbc37c82a30cca05741b881a3034a105499b435b867e293c5168a690f0e1d3c54087d5150a084451f433f8faa293c3ee8a81067e1ec41ad875514362a142eb89f286b7293c30687dd1502237c19f8525145a1c245c1875b003a02ec267837107d60d6c0d4935e8e13125430688df0a4a1ec4542875b0bde11142678071075a0bbc17a80d910050cfe52785250fba0aec9238a810eb600742f78a070d520bac19f880b20cd17e607f811c8863431c20385f881470f1c0514259892a13e425640a38eae1eec156935707ee028c1c382590e761c220f1c1e309061e6c333856b086121ae23b847b1e2d045e0a881168cb3474432c87128a5303fc98c4007800e14a226bc00709ad0826003820880ef001c03b40a3800e028a128c00704a109ae003826a8adb001c2b64157800e055a387c0070e1d14f6003853c8b6b001c2da43af800e0eba001c007000514460038510850b001c14247cb800e1f2a431c00714b521760038bbe8f87001c3e14851800e2272425c00712b120e6003896a8cdf001c3374829800e2ed234cc0070d311bd600386f49043001c5464697800e1a5a40dc0071bfd00d600380348feb001c73c478b800e38823b8c0071c0d0c0e00383028ed7001c4df4711800e37ca37ec0071bc51ab60038dd88d1b001c6a845b9800e16e232fc0071a8d18660038d288bf3001c68845df800e342a2d3c0071ff50b6e00382da85bf001c16f4575800e330228ec007197913360038c8687cf001c49b402b800e00aa041c0070105030e00380c2806f001c01b42b985723c1430a8f00857318444d440739dfe133472f406f8dd621ea003c9730fc2001a036c5f30cb61862003c06d000e01cc03740718572185a037c51d0fbe25ca025cf5d0f8d01162f283e6800f25cc022804b0faa001c2ef860880971f844b9404787be21ca022c9730fc21f544ad87dd008e2ee43ee8044808f01bc036807100e621f2022c04b008e01bc03985ad0aea01142fa8d610b4e26ac2c289a28b4f237c2c089b2835706ac4dc431b8dda0c6a2bdc76b0af5167e29887b90ee2259a2bbc1a30d1a069a2b8c78d150514ee8a1875513e90cde604833685870b0c76145298eae356c3a644df8dda124c27784e48387089c0e1906489af158c9448485234200d2103c5ef11da252c10385b288bb23b44a5892c84af19d42bf86fc84131dfc80382091e5e1c14809825708ba15c418181290a7511865dc87dd14e9110e08190b0849f03ec0979217049d1046193918887ab05548f88aa901f63ebc7ce855b21c906e626381b90b3d0e0e1a3832182724462170c5070d7a2e8a127c55b064108e62468a7e83b708a40ed41b9a37e412494181dc82df08f4616409f9dae1e14792407787aa01dc7f48413230d01de7f483d501661b941278461037201dc9c982e102de00ac22184d1013e1cf47b9849a813f110c372823909a101de7f4824f05a64e4c05983d5037224047a98411033a047403b84d7088600ac7b0809e849f0c1c0b5906683730f5423087f5049e243c7f482330166137c2f081b90706068c221857687873da40e28fb126010a5614a8b0e874729040098a34868b29ec0098a4c8683121494485148153122c05440a38eae028c1a0431f92ce1d44329919125fe0c7c3884341878e43ca168c3cf002d02963b889ae813b1b3c96c403b944e1d943ee803b067a027429183e70bc6177c56285f30fbe02947f88949129a20441a78baa814b16042f985230eca2a044ca89931752197c40887f7122e24ec3568528813b02743f08b98813b289c3ee803b013a1f7c5ce409d973e16142f9833d0eca3fc44a6927b013a2e5a01dca250076029493d8b32814b00ec05287df1669029651385f90fba00ec59b87651052253440893b480771f7c5168a270a460f8c3ee87650f5e206c4108583007620a44a488d7119a1e2c1d183790fc20b442d185f30b4e0d141a0892b19aa33841e184150826212c64e80a5196520a632d93b4904349ec5d5481b8fba289c51785f90eca1ebc2c1933b1292235c466931d0f160d0422293b49023160404e480b82ba0d2a3fbc525099f17bc2674099a12e026230ccfff14f1027647787f911b246bc30c8617013a3fca384c3850e1115f65d28b5e84a309442be47cd803e03023e0c3db21dd1e8e087872288ab))) (q (q (ReplayFast.packedGroup 6 0x30d403081410442089439e8107194e32bc0e286490552332c0a481e30e2a044466789351252052c321806500f61a4c17482a10b961b3434b84a483c7001466a8569024e336c30c8cd10c1e335c3b78bb882930d5465b8221194e05040838c35044a32bc3248ccb038a0aa439e806106be0d8c1ae800519aa078c667828904ee09c459581110b9615d42a68c710a322d2c668814918810a26118893502961a54032411196561dac21940658c7a1864409808319a2310407580e709b6323c61c86150956140a002c15100ca04441448cab06aa32dc851814104520884112873d0ab6337c6538caf091e29fc8c481c50c9216a416a8643000a3f72144c111186a086c10b821d051232dc6538cdf0efe156c1a889788513086c10e824f996e483466f41118512093c19e863f0c76044465581fb100e21640208065189600bc31e883f18e203dc3f68087058630e2147c0d9051d0b0e41f8c8f189600bc0a8805121f2009c0d0832b19960b0c66880d908e21fc2161c48b12290a26127833d0c7e18ec0888cab03f6218445080650c7a15342b0856519b6333c915845719a21384620912d050749940ce424f867a18fc31d8111195607ec43088a1186a18f4127854d0ac2159409c8cdb199e337c9158457091e33442708635012e3102127c33d0c7e18ec0888cab03f621640208065189600bc31e850d18e203dc0dcc7ed010e30e409ac19319ad044619e835506ba0d8c65b81b9191e044461a81350e7a2d0a09ac1350c5e335a09ac051186a18ec2d18b390f021e5c233838119be0e4444041118372323c1aa8cb706ba0194625802f067a014431f863d0c7615342b28ccf0086093c665846908a622ac4588857110604d466b818103260df46388c390222021c3f6424f8ab6054461a8487049e337c3cb863724e909f6116851c849f00bc0a8813903d222c40638883010619b41158ca683d31594667804300a204e42379222837301941aa8cb71896054419e82510372332c24381e915a6210442288a910fe19b46538139028507a60a881e90b5106e60a8825106aa32dc0328c4b005e0cf466b81b90e92093c3c08043231e333a127c25100a2093c7fb847519bd094606c80d719a232bc116885083730194625802f00a230d42b28ccf008611a47fb80d901a2032c6688c39188218ac24581b8849f123c53f85a9018e07a63c087488287192466f4141986a086c11482211956337c653835d06c625e209fc41d195d04ee8a28c70827318f431d854d0aca333c2378452826f086410e8caf1072337a09ac1510c7a10f421f850512f6119c23a84a719a2333c66f863501da495c2b286990a01019661a83d480a318fc31d806500a2323c09f81450272312c65b8c61026a0cf41aa8faf195644e402c413580a2323c09c8c61027e312c0a28cb7028e335409a8c35049d0146028841f196e050409d8c4b1552318202cc63f00b101460288cd5028607a202cc30b064e0162028c05118c204dc0f4cc4b037f064466b416f810e040e0c78c3880cf05ec638405983b2329a028c33d00b20144032863f0c7a18ec0b78c4100ce03cc08180fb18e2312c04481410fda32dc42c835503f632aa033c33d00ce019409a8c350c7e18f431d917908c63e742a6855b199e439422988b110be07ec0df416f80ce019409a8c350c7a18ec06f87cd22f2118c7ce854d0ab6333c87284531162217c0b781bf99560d5465b8faf0282312a0b7c63f0c7607e40fd828d067a02fc00f902c8147430c05141198dee17d427240778a6201dc8b7405389261bb436788bb118623c448684b11df6014c18d40c58f620b3205bc15d26ad005e00b8a49016e1f840628761144903163ee82bb177200de3758490802f1f7400b87e11589005e00b90c307a61d5c15d80b70c1a1f7436d8037081e1c8c08780c50856252408c875b11be152a08cd0c3057602dc1e987dd0c1a1b6c1688037018a10ac4a5886907d604644e889e525f2282208cc3cd05f20aec3ea87dd016e0f4c36d82d1006e0fac30690c308260314535834b02ba1d5c30487110b4627444f28bf5058500de30686eb07a200dc062815d0f8e25244a38fd921be29ac466875711be1a6c2a583710f4500de3ac803707e902de3ef83b90c1a4cd415d87af079a1f7454080b70eb6161c5348525088a007448b82eb06e223242a2810f061a3e2c4f940b7816e09f460d40b78bde1182057c6f325be08fc22640ad815a177a03ac739247d01c603881e900e242b4371807100ea02bc0cb83e90502046c08c828904a2110416f40af80e20fa405781e9066102be03881e900e20fa419c874b05fa1b8c20e839505020a0c0df80af04a2396442e816f086901de5f5857880e30b4403b80710faa0fc427f8753249a459c3c38baf0bc61b3c60f87dd09f230ac20d82b711be309403b87530f0e13ec57486ef249a2ebc8b385e3183e13e45ea8493095a23e405b45d78e16135a27fd27b14910fc63ea807114aa459c2f284ff0faa01c403b83e90dc61f741dc8bbd07e22bc43778be504b34abc12c88ec87e30fc45f244ff8faa01c427f87e100ee1b3c3c08bb922ea13e445c82b707cb143c1f244ff8faa01c403b83b922ea459c2f28b9287e313e424a86ed255e0fc447640ff81fe04240ce43f191e222ec36784b10e26028415f90e880e31f740388a1d00e2) (ReplayFast.packedGroup 6 0x323c65b8cd50a9a185411284770222238c47088551132255c7d381410196333c0208ca719be32ac0e2919e801700140058cd5007a323c2218485205a2aa401385d5088e12fc0d2403d8016335400281a923ae40b455480270baa0672005c485002a32bc0028051019a323c00580791552312c03e814f196e00f40329255199d019611280d7008611b40868fa70df615344138581026603cc937403d807a3104066800515520a0a01ecc39002a32bc24280cd001601e403e814f196e089464780051552035c028803d00ca04cc2a6810d199e10a48a08cdb0c2211843b781a6821b18f431d846d04fd01f60028aa901063ef4074819c80f300bc0168c4b1872052c07480828017085403e8079019a323c2428015195e001431f863d1f7a04ac0988aa918e2007c0798105189604340178cb710ba31e466f8cab08f60104060800b188202243f540cd890a0054657800500a218fc31e814d1b6a110c076821518e2443c8588aa9003e03cc0828c4b005e043465b885d18f2337c655847b0082030462080cd01123cda086cc4b003e085431d810d19be08dc11c8ca719560c4c100828d052602fc620410d9896007c2a68c350c7a18ec23d80cb120e2424454884f08a605046678ca70c9a0432097caa91895005600a8cd7097e1dbc134411180a2165407dc76f19ad00c60a08106802b005401880fb0a9a323c6688cd50c2a11dc06c8cd5191e014466b876f17f103ee07d8c41007a00144188c4b005e00546478cd10062335430a847701b2107465b805117b20144931880119be0884083c649194d03ee0028831189600546478cd10062335423b80d9083a32dc099802f000a009419d8cab0082086c40740e1a0fe333a032c0a1244100c600a8c8f083a32dc6688005186a0544243803119be08ec40985a71882039c61c8065025e1e842d440658c7a15342b0856519b6333c26e881f245500c60a880d9000a014431f863d045211e40188ca70466020c25e80e7188230e401e802d125e02140f487eb01e604ba018c229000a00c40f48825106231c46258be90281005620e8cb7000a005466a84871072147413e8cdf0cc608cc6558ca7217600c431d813903d20704458401581d6053420e8cb719a2014431f863b08ee005402480831956085411d82330082337c65380cb0062241c472889900d6201c4b780cf03f230e4620828d2369005623b814d000a18f431d848908fa337c66780cb120e22a4229854d02610016028800519aa01946558111029e0d4c66481071996005410a821d0432337c65785a70c3203ac07080e719a2323c6208c390c2a0a5c4e2401581f6312c0178107199604440328cab0082001466a833d00a218fc31d81fb100e217c00a8235027632bc09f8cd108ee24bc3ff8c39019e44b4620413f890a03bc25a413b8222005411a833d0c7e18ec0328cab03f6201c42080fb189600bc0838ccb0082001466a805124da33442428db5096a323c0748ad71871005619e863f0c76019465581fb10b2213c0838ccb0222053c0028cd5194e162c12f813b08ee11ec6688cdf0c3208f4657801504ca30e209dc33d0c7e18ec0328cab03f621644278ca70b16044407d886111ca217c625802f020e332c0a7804100a21ffc063885d19be19f4165813e81f704440328cab067a18fc31d80fb1f5e21341858ca7042e44ea083c11100ca32ac09d8c4b01f6041c10b884d194d04ee0028cd508e604441a98cc900ca32ac19e80510c7e18ec2a0808d114a226c42f882b03f607f410c828d052e32bc62080e120da04ea088c0651956001466a833d0c7e18ec65b821b03f6216442b81111896050c665814988e602320a1ccb700ca32ac10d833d0c7e18ec0fd8859109e04446258141194e001466a886111ca032c0a141418c7e0c4c0ec4111800a335465b833d0c7e18ec0328cab043607ec43088e50196337c0838ccb1f5e003e324800e820f0cf431f863b00ca32ac0fd88070082001466a8051006611cc3f88cd70322065c64780d11871032e31d8785045211ec33f406586aa32dc0028cd5067a014431d806519be1e14114847b0cfe23944428380811b18f42a0843c80cb0d5465b836306ba0cf461a863f00ca078c1b1835d186a1cf40658141011a32bc032823106aa32dc0028cd5067a0144021846d0222334406d8107199619240078ca71f5e00c46258313232d04460028cd508da010c028848d1b6a323c06b8107199610b432484a70986329c57e8c3881970234657806504620d5465b800519aa0cf4028863d0c7615342b58ccf008611b422988b11152220c7be830b1f5e312c017800b24da323c668848d1b6902360658129024e186466881490ad614cc6678111019e0354620808d18710526065806506aa32dc1b1835d067a30d431f833f02921d32065c06506aa32dc1b1835d067a30d431f80cb03c71d3487281498c8e3ebc6538c4b06261cdc0ec40cb86c60d7461a873d019604440a0cccf09062572065c363186a032c66880d91686323a065c231091a36d464780d1019630e462082a7237d04460028cd508da010c0328355196e014431f8107199619240078ca71f5e00c462587fd062615ba083c00519aa11b4021833d00a218f431d8033239a01ac44088a11136114c21e85830a820dfc5db8c4a80cb08c41aa8cb706c60d7c1ae800519aa)) (q (ReplayFast.packedGroup 6 0x17602a8cd100ba18ac66b405d80aa3344245805d064632da02eccd70c7a002c0468c3900ba129c21d8469199e11d466f805519a212dc06880211896001463080f500a230d456b88030c8a210c185831304be10e465384f718821c64301405d81a20154668800518c2008462580f5006601ac2348ccf1316310421c805c811b0154668848b0d3d01ae0028c61007e014434885d3195d01560058033000a318401f80510c7a18ec238843b0956335c61c8055196e064c64780d900d61e043d28cdf0452042a035c00b0c7a11c421d8cd7095630e4035818b18e101ae005863d08e210ec0108c4b19ae12ac61c8193191e036402a8cb7000a318402d85a30c1a462c8ed83730d0d016e0028c6101b218f431d854d179a306466786130aba336a02ac63d001611c421d84ab1872335c02a8193191d01560ad8cd700b6337c24787ab00a9016e06c815b0c7a002c238843b095630e40108c4b19ae00cc0028c61007e014431d867500b61e040858215043a089c1118cab195e329c0738c1d154a0f0a02dc0d902b60014630803f00a2062c63882d910462cb41858ad31082211441688010642085419e839c8043002c019863d02aa008466f8475087606fc647805b196e01f40028c61007e014431d856d195e089c06b806b11ca01a633f87810151016e0df8c8f0c7a002c0108cdf08ea10ec2538033019a32bc03485d319a100860aa800b006618f424780210876129c0468cd10c3232bc0638cb7019a323c076863500b6495a066c225000a318406b91ee8197061c63840c7811a33443d586ab19ad023631e800b004201a421d407d99a201a625580619872065c66b405b8d3216b2010c1550c7e01a4031847108d233446678619195e0024647804101da216401c884f194e075c13281028013123c02880091882038c00a8807108206cc30687268013055430c8caf091e00146308021105229fc65b80091955008631f863b01d230e40108cab052615f40fc402181d230e40028c6100a2199c9098465005215348cf8655067a0a340cf8124802b0014630863f0c7605544148a7f196e2ab4655400b8016323c44f882d000a318400a8cd50042312c0aa806101ae0364128805b195e33446558c710ada0e0c65b40618016323c42b8843000a3a1463040218016323c00a8cd510ae210c569800b191e226c41588a510aa0014630806101ae034406c8caf187233442b68113196e0c2c66b8141098e00846534079844a089c12740158016323c44d882b000a318400a8c4b01ea150493740658a9e0a4202dc0d1030630e201ec18719ad005644f8033000a318401f863f0c7a335c0c38c7101f21fac04381971871002e44f8033002a00f466a85410016312a01ec8a510be0104451880d1136227c019800518c200fc028863f0c7a00f4668805b018e03ac06f80e500d632bc6208c39026e089410f91e5010a32ac65b8ca704be1fac20880f51895016e01e8cd102b2229442f8041113e22a4019800518c218ec02d8ccf247a0a4466d854d0c4e182c3eb85a280b7226c452800518c200fc028863b09022a9410a806b019e036c6208caf10260124346823319be32ac65b81c1194d00f60ac88a510be010444f88a911320014630863b01da122c31a80830b5a2ce410a87810a9a19fc1488cdf199e055c53f803c80830014630863b08e611c423a846919aa334466f8ccf02b203b411c8157007b00e4018ccab196e19a46534015913620ac0028c61002a0cbc6254015913e00cc005c00518c200fc31f863d031e05ec61c8c71010e03e43f54005800a04bc0028015088631c407b800b1996014431d910f0a9a00c44558291199e159466a85410a260522018c005002a110c63880f70016332c019863f0c7a215c0a48cd50aca333c02181b8802b323c0058ccb000a014431d8aa9002a00c466a91d721762fec2b2854d19b6333c234842708c222a40d088410c560a3c6684031802a00145548c4b0016332c02884730a82023442b889b11ba20ac2c880930a9a3f846384015800a2aa4625800b199618ec00a8cd508e618442a0808d19b6227c44d88a91056024c9378c7101e63f8402d854d084e333a00ac005002a33443068c3502a2122c816921d0b5900560028030801700140058cd10082005464780318c2a184c66a8bfb19b5005601e8c71000a2aa46258015195e30d40a6910f216204140328cdf00f200c465b88530c92209c03e4065800a443c2a6814d00822aa4625802f002a32bc0058cd101b618f431d822708f21c340f4867d19aa241c30788a919b6114c1398cce80830014554800b19a20054657863b0082053488790b1020a019447e88530062337c11384790e1a19f2018cc4b186a01e465b822500610196002804121620414887814d007a31c45548c4b186a209c0328cdf00f232dc324807da3c2329a03cc5350356192417e406591c20014020910f0a9a2aa4625802f002a32bc0058cd101b60144113847903d233542ca863119ad010600a8caf00a2323c0208847036901060058cd1000a18f4457804121762fec2a6856519b648ac6674041915e00145548c4b191e00bc0058cd1002a32bc028863d0c76335423b8041199e01942298cb70a9a45c2020c03d000a2aa466b92090996067201ec0051552312c0178015195e002c66880db00a2110c83591d71fc2) (ReplayFast.packedGroup 6 0x179c3dc81550b7e1b34024875726d901260cc8197023a012458a4079868a286203bc2b91cba2ae4730406b8efe3f2a034c2c5058e3e9a033ca33141a0d2452240658f7201da031c7c326890186236886a80bb1d0c218405b8bf60bca02cc525069901563d8844480a31e7418e40498bce05d40b98552808306740fb81a6807f206c00b403d943a1f7450f4039867a029c22a400f8686003a018c99715e500be18787bc805b1ce43cc402187fe3cb200ac0b3050218e44cc848505bd003e75183431bde0d1c768400ba3e22aa419f8fae8013122c31a8b38800b03ec0028c610012312c07a800f19aa0104284882f0c7a18fc0028c610012312c07a802d007e1fb40058ccb004212144628c39010a335c62084bf24a1003e0178009189600840188c8f002a30e4068800f199e001463080510c1a188c0d68cdb108215440bf402f80120084018802f188200540058ccb06c20f02018c02f1882002c6658021090a30d431a8096805f18f431f800518c2002462580f5005a00fc00a8c39010a1fb441788170fd6003c667802100a200bc48d91c316be1534225833d051a1a040f78cab2266329c03c8221195e15b465b402f800a31840048c4b01ea00b401f8015187202140648064801f002c665800f004100560048c4b000a318400a88a1106e246c010800b1996130c2429255199e0014630855119b6188c8d340158016332c0109255199e1754011801519be11bc0028c610c7a18ec229855119b6188c46240158042002c66591ab04be03a40048c4b000a31843248ca7002a214c4138113062632dc0ad866e802b0024625863f0b1639046558c2f196d00260058ccb0042121431f803902aa00f40048c39098603a401785d50106329c01391e7254a097c72c81d722160052004c00b199600e40aa8021090a0014630805100aa0024657856d01de18644288049046600c465b8cdf1956329c42c885f08de0d1c4278835199e47544de830b0a9a04740798122801301540058ccb0042002466f846f199e003e8e58cd6801300f401c81550016332c01084850c7e003c40e80090106005411b8859194e213c303400f80aa018c01e800b199600e40108485000a318442f801501da323c00788411d09002601c805500c600f401080ed191e002466780e3188205548fc84e119b6188c145400f8042002c6658485007a00e442f801501c631040428855005a0014630803f0c7e18f440a87eb16be03cc1468293254a32ac02c800f1651015601e8039005a002c6658021090a0014630803f00a218f431d8055115220544038031195e034c3ff889900b6337c00a80ed01c6323c620800923f2333c270845319b615343118b0880b700f401c8155004218ec0344031807205540058ccb004212140028c610c7615b40778851009208cc0184055807a00e401680210016332c0028c61007e014431d89070fe203440698c8f195e18d441c83ed19be1e0433f403d8016332c01c8155004208544288caf044e087c0838cde807300840058ccb000a318466a804119ae472c667846d007206444508c8f106e0254065402f81d212140aa8c1701050086010802d805e00b40308c4a8043334402a8c8f01b2002c665800518c2014431e802119b6184c01e8c4b01ea06b442088a9105a136402e91b0807b00f402d402180423354312805b19ae061c2e08c4b0c0a008466a8cd1000a31842a6855d00ce333a02dcc7100fa021c61c806b104620ec02a8c8f000a318466880d90016332c0108cd5090e1ac43988cd70996065c9048c4b199e024c23580670a86016c2a888c919b63f9444386210b66139c0b38cb70d824c3203ec00518c203e401f863f0c7a1fb4035c84300aa323c0028c6119a2036474240558016332c0108cd5090e33440028c61007e014431f863d02b2015463880f9026a30e401680d5010e1fb43f5880900d6310406f8083042a1ff4235920124b6333a035c00518c203e403540558016332c0108cd5090e001463080550a9a2ce43138cdb0aa2038202ac00518c205ec62580f5005e00fc31f863d123620bc3f6817d1872021402a40678c7a18ec0c64055a48a3102010c055191e0084625800518c201f407c806680fb015464780211896010403e817b02de31c203ec00518c200fc31f863d0a1220bc3f6802d020501ae067800b19960014630803f00a218fc31e87ed00ca20bc26d812100bb159c66740218016332c0028c6100420172032c63f0c7a02f202ec00518c203d4017803f0c7e18f448d882f0fda335c0c98c39010a021c620924518e10156668847701b2185402e804100aa335a02ec051109206b202ac00b1996001463080511142231c01c8595199e178490440418016332c002802118c100e631e863b0a9e114a010c54d0a9e0382005c63d0016008466a8473029210ec625807d004233540058cd70292312c0028c610c76061c63880f90082333c3b780388083478c34480648073002c0108cd50292312c31e84730876129c66b8191191e0014630818718e203e4019803f00a218fc4c5847f0d92310428b8c3905f6022407787ed0fd632bc40b87fd10122db41608b5e8043002c31e805519a2017464780ed004210ec253831919ad008602a8cd109160174647815901da020c10a8021189611d4234804119be333c42c81570072213c65b8141194d)))) (q (q (ReplayFast.packedGroup 6 0x29e32d894d0a561d9437585ef154e2042046c7af128642dc402400d8fc20032045c9f50f2227c2038ca11074627fa036ca6d0e8e2a2a012c025003e04241f3405b8bfe14c44c386fd26c6074200bc017150d01561ef84d6808f0e1417b877d07fa4b6a00ac6e501660f7c0d181b7084206ec00a80470d7a135424281e5010501162ec80550fce011202ac7e125e6015424b87e70b4901563068055092e4bcc1dc875c80ab1c2c2ec80458bfe21b40b4844323ae06c47de403f8efe26ba014c029004e1e2a01dcbc90d5900de2ad833e803b1a3c03f807b0e0a109429e8459040a00aa006c03f07c61f7c036803b006e007457c8af701fa003400b81d512921d6c292834e803b011401b87df00da03f40068017003a2d9451286eb00b5007600b87df01fa003403685ef0eb612540458b6f11be015400e830d075900de00b800d0eb603f4036808d0fbe00343a986e1144a00dc527406d89fe1f7c036927b14d101b6036875324f61b84514406d801a03f400b87170f8a49ec152403b81fa02ec00687c5002e1ed41ee875524f601b401d833f0a4201c452480a7054a1c5a053c755145101c60ea89471fb24c2c51288df00e100ee006801724f61d543e2803b0bee1c5c053406d817649ec1ee83852146043c3ef8017001a03f43ad806d017a023452740bd8fbe29a2036cb6f11be01b40388b75009e2de205dc0bb007e005c00680450ce502ee00b800d007e249c3e287dd0e36084436940a7806e2922045c037001901b63ad85f31c9a2324468894311a624ec3e3806d1ec63ed4373877d211101c63ad85ef00aa149400e82eb122e0dc47c588c925c9016e46f875b0f5e17bc29289a10972004e39887330d5100360388efd0faa016c15d801724f60ee404584f9001a2a5c5578abb002622e42878a94801b1f5452a805b1dfa0ee427c801705761f54038927b01161f8405388df0176004c0068af31646143c45c400d802e0aec02d87d524f60ee43f088df001a02ee5be88e716d5003636d87e1002e237c15d805b0faa0ee41f18efd09f249ec038808b01761d4c367870b014e129c3ee87b50f66090c1df8005017a00343be851517aa3bbc24986ed10ea243448886b70a5e36844678939123a1e3c29f815f0f06027205ec01309f222e428780bc814f1f7c3ea8a8505761f543ee83dd014e43bc26940a780b61f743f08bb909f2005c038810f0eae1f5415d86db24f6022c06280c71492303c3af89ad014d031e27c862d17da2ddc45c8013169d031600b82bb00b61f543ee87e1177213e493d8071011602ec062877b0fba2ee41ee87d50576005c524800d11be0e141ad82a50b99031603887d50fba005c15d805b0fc22ee493d808b14aa13e445c917507c902ee5ff8c25143222e4009850f16b9022e27c86cf0c7619dc37482b703e62dcc5578a49123e1ecc12189a681131e4c503405b8faa01143ef8bbb144a005c3f08bb124f62ebc8ba8b928067013c1ab4017a4f61f7453587dd018e005c0228b8e802f1f743ef8a8107c6031c0198071002e02ec37587e114e6294428d872d018900ce03886d127322a7a00bc0bb0066005c3ee87df15021f8453986a70d6a03242798089030a081c02d8589118623c408c831b01160a52044c7dd0b2e0222064caa304862da2063c7dd0fbe2a0405d87e1006e29ca05dc7dd0fbe1f843ea804514e630ac5de80bb150100ce3ea87dd0fbe2a043f08a73006630ac0228bbd017730145f286ed04b100ce00b87dd006602ec0228baa817701c43ee87e114e602ec4a888ef255e2da43ee87e114e617bc4a888ef255e1f743ef8a8110b6251c7a180c7228627d43aa8b8e818f1f7455140bb8fba1f7c54087e114e617bc42d8089128e3d0c3ee8b710a762892044c7dd155500ce3ee87df15021bac3f08a730d9e13e406385ef12a2022424a86af0176077c47788bd006611d483c8207096216cc30b911111e2028439880d1028e0c5c1eb82bf044e08fc130859307c225fa063c7dd0fbe2a043f08a7309f21bac3ea80c900e22adc063885b1296253447887f9062e13b4524861702a6032c610863b271a2f42065c77b0e0a06bc5e840c98fba005c5bd40c7952229ca05ec4c109522d5c2f68b408153176432f40978fb2025c3ef87e30fce02a42888bb914862a1c5458a310422294a054c2f90726079c19940a791be193a04bc3950236302204ac22f04560cca049d29f2301023629285ef122e24c446488df002600747da80550a8a08a417782f51bf1022624a84f9262e081a043c30126d1021689682b280fb092c14386bb05c101ae1058fb10f9d019e5738e7f062a3b2a024c3b707a2071a006c41b1491001e00687e702aa133417282e705ba0b8c3f1842108321074209871d0fb21c842d1845b177205544288aa5000e1b1c36583d50b3201242af85570c121bd42e493a110ee15da024c07304a607d41d94007891e121c0aa8851154a001c00083d5085e4db2003c1550abe155c30485a10f7249240b88007259d00363ef80490fb20032024c2e702aa065c3f384cd090e0b944288aa50fc6106420e84130fb21b5c0c385a309a2066c142849d0c120f54035875c801b055426687e30fce168c22d8bb9091e121c172885105ce2a9416e82e30842179c3dc83d5083a104c38e87210b320034033804910c61b4c12986408093) (q (ReplayFast.packedGroup 6 0x4e14077402180b61f64035802109e602d2010c93900521f6402985e900e2008404c80f30fb20fec3eb87f30cc2005c06d809480e3014c03880930bda02d204ad0fb00c901c62f48071012a03042f880b4812b1f64035853126de00e436783ff0fae198400b807b056e0202038c7d701cd0186040805da55e02d2029c60d11f2185c3eb801711be0202014c7d900d61c1c02e803900e21de496284090bd21f6c23084f9005200743d987d7002e014c06080b500c223e49b240538fae005c014801d0f661f64035805d007201c43ed846109f24b142f487790e0e0a3406780d126a202d4049809500a606bc31d807a812b1bb424987b309f21b3c47688f920223ecc30d86170e6205842c6858f161e137c46088bf116e244c48e82430636070c04e406189261b3c0d780af00f501763ed80710fae01740609351016a1f64035846100da005a014c7070fb2101c014806080bb025404984610bba017407a80810b021d0c2a687d900d61f5c857801701ce171c7c280b520a201ea07ac09501263de4012805d003a090c23087070fb201ac9b790a10bd2057405a87d700e2005c07a8779164a019407182ef07524144040888b26aa01ea02ec05d214d03f697e807a812b0254077c7d7002d025623085af0fb201ac03680b480e310043838070806f0db417b83db012a1dfc1c4801f21521f8c3f2803723be16d400081bb01de02c2072c0e5012503ee381807080671ee41c3803281ef05cc01e40ad8dd6451c27c8675095e012a015c6e5212a02b401540c3a37a095c1d240a38b064a9c29189890a8d027e7268989254d0226398872f1fb501e63b780c280e31f64030c06b0fae01842f487db08c201c48b9883d17ea039c41082670a2a185c05a8ced19de23e4029803880c31f6c3e986610eee03cc03040718fae005c3ed80b508c201b60409175012501865fa806100f211440389051002d01860448a8080534dd4010c40505fe0f243db83cb055a4d5c7e28021230e1b2c12d816b00560184014841d162e18cc167923b23b248e411689b10419018620282ff00d900a6156825b26ae05ac20287db0796461c0158fc500424d640148181030e062c211838d00c2476491c849b0081018620291871f8a008417f80f3066a018401e4029a6ae05ac20287db0796461c7e28021055a0bfc9ac833d01e600a43198335083e018430282670a2a15347358dfd065213f2030c60504b61fd2014c7d7055a096c9ab816b080a1f6c1e5918700561b2c7e2802105fe028c1e491ed00520e2c1c6841f03d6271c6be91d9247249cc21a8f3f09361bc41338515065a3c747358ea7065239dc4a9814700c23fda014c7d726ae1f6c1e58fc5004247b4156825b02d610148c3802b0d960bfc05183c901e60b3c2119189029a05ec0dd91d9247210d4126866b26b613ac01480670a1627d404f8f1c81e703cc3bc809881eb161400b40f38fb21dd43b68745079603cc847806b002e01ec012836f014903ce1fd83c880db01b483083ba80b71f6c2304045808a0ff402d40279e5e15940b6401f804e007c094816481e30c148c083b7076a1b1412d830705fe16aa036c255212d00661cb8018801b003403640ed801a2f9a075c00d20850106006804081d300342b840e7801a1d72072c00d07f1038e006820281c3003426240df801a2502058c00d01610376006878c81b700340c440d9801a07da06bc00d0229035600688ca81a700345eb40d1801a25c2067c00d12d9030e00687e88183003453040b5801a290a052c00d13cd02660068a0a812700345364081801a294a03dc00d14f901ae0068a8280cb00344fb403d801a179a01cc00d1461009600689d28033105c00c401d801a287a00cc7b9071e0e6c3cf80190fca1f5c20e841f081e1f8c3ca87a90f4e182c0528065003a00942fc87b90342069c084912d1322464c15980390bfa1182012c7a70f521e7c3ca87d70fca006432f801d8c1614c403287b90bba482418f401987361f943eb838f083e103c3dc87950f3e1ea43c085552246000c00c874b0b860ed400e800d14162a2c1f7803c803b1f8c3dc838f07361e7c2aa87a90f2a448c00c841f0fca1f5c00185c3081e14a4230819d0d7201da00cc41f0f521f943eb87950f720e3c1cd879f0aaa0e6420e840f0fc61e9c8c28019003a01ec891800310c61774012834108c201dc01cc00d0072282a012d08508c201ac28f8652803b01ec3dc838f0736155489180030732007455985dd004a0acc3009193016a03fa00ec07b02ea05dc049801d041d009603d93630181006600687b9230a107c3d487e50fae1e541c7839b0f3e15548918399083a103c3f187a70186026406880cf004a038c43180ff0a5200640358a4b0102040450b406b801a080c1d840258f720acc1d781cd00d6149c0128308819f0f14159820f039a01ac21280cf08bd034630080dd00f9026606187b9230a107c3d487e50fae1e541c7839b0f3e15548918003073210743f187a701a20724842920f0dbe026407884bf0a2902668df8507013103463ca838f0f3e103c3d38863019e48bc32940cf8f7214dc81d40cd9dca34cc70c8d59025a379a045c08b13d9019e03388ac80f301e450240cb801a1bfa064c00d2575031e38e872124b903160068a8a817b1b2c36184a309424d84181804d0a721d3205dc4f303bd) (ReplayFast.packedGroup 6 0x1fe400c8423035207c405a404b814e02643b3802d01ce019c00e83ef1112252c47887e508c2005401c91470dd60c5c11384f90d9e251c7a1803b00ca450c45d82f100960eac35a824922c612c2025c0a701321d9c01680e700ce00741f78889129623c43f28461002a00e48a386eb062e089c36789471e8600ec032914311762c447ac80b4802b0264053802d003a0fbc01d806501ce1f9423080810c52024c3b380671112251c7a19143004a43042ee80150b9e029201dc081005a039c1cb8757014e02643b38067003a0fbc444894d0ff2252c47887e508c200ec01c86cf0ba2030406180b4807700ec052802d01ce029c04c876700ce00741f78889128e3d0c3f2846100420f640128a6f02ba02d49d0890b012500ee05380990ece00b40738067003a0fbc444894b0fca0a3404a803b17220e9c03d403b805a007405380990ece039c03383ef1112252c3f2828d25a60252016c39f014e02643b3804b007201840338017011a252446680810076019401680d480770dd4020869a805b018401d83c7014e02641f986f9051a02040258039011a2524466894b120a21a4033801700021d9c06783cf008201d4012846111be1a6c03d8213019209047da837106ee0de42bd829d0cea1c8c01690d507da3a92046c0a70ece1f240528255012202d43f7809280c301843f28017014e1bac0258039073e02643b38081011a01943ab82f9218603541e383f32672252c4a4886510d2241447888a7119a4e141e786dd00f6009406e86d104821a2c14c876f0e2619d40f684e921aa194421b81d3014609b406080a10ab2432a046c08100c21f9400b80a9012602640538375011a03045ef903c811b029c3d780a901260204292809900c21f9400b8bdd00f60dd4176860d0dd61d9c01080d1019e02d400687ef093202343c48949128e247449886790cf60f2c0de84b31fb20dec35085bb0cb20574645840f01e1018605380990152034c23087fb128e3f6403080928153012c4108038812b1184478802501ba1b4404a404b818e02a405f846109f2031c06286cf014e1bac04c876701a2033c1e590030ee2029404085e907e6012c037911103be11ec2c482c704c5031e06290010126026401080a7014a00343b48080818b026405f8173014e024c3758767004202040068fd0817f0204053804108c2019c00b82110169021601c80d31f6501ae15a808521d101563858054800f1c2c0034001800201aa01dc03b00d502ee9b5806a81674dec03540b185ae01aa04dc70b0975025e09e806a81231524035408fa02e01aa045c51100d501fe38580b080ef1c2c06d4075848e01aa039d28300d5019e3f1806a80c71c0403540498db201aa021c6d500d501063f3806a807f1cac035403d8bf613c2009c72d0025007e3bf801e80770f1c04b40318bd62042016c0430991008e2fa80b4803719d4491400f9f9a02d2003c3fd07be0b4c03e817d0161000600080070bba1f8c005c0e5014d001e3f187e717721ca420c841d0fb2000436b82dd05ce104c210870f093e02fc00589750ae6001c0d0800f0efe007c0bc91870f15003e00084190e4a1b5c394849f083a0b7417380bf0fc61f9c5dc8421001615cc003803b034e068420980730fb2475c129918702d6212c13d8067001e00c2005c7d90fce182400086d70e52127c3ec87e3084210643f3870f0e3a107417182dd08261ee47c4865f093a4c6c1b480910306072c12e833700ce073c045802d007d0006209841900021ca43f187e71772029c3e282e305ba0b9c21089c30016374403180070c1215ca005c0010832104c3f382e305ca03dc1da80490e7e1c9491940018e521f8c3f38bb9014e106417182dd05ce104c210800b011e498400080d90082001c06f85fc80030b7405380df00161ca43f187e71772000406387210e3a107420c82e305ba104c210807300ee00f40c385a30b861714366833704ba072c4c7802f011600b455f400b814e1f143f387e30832104c210800b17721ca400082e305ba0b9c38e8721127a21dc0d1819d007a001c1d8807701c60314019825280171ca43f187e71772106417182e70842002c01e86831ba202ec0d180070e42026a005c7290fc61f9c5dc80a70f8a106417182dd05ca0b9c20984210b5e1ee420e871d0e4a1c8449e88770082068c22780070b7e16f4366800b162a03142d880cd04a61a7403a801b023a071c0e5807f004648bc2db80b30d7d0316071869d01c1026e04d887681771064171842103ba07840d140b39306346413a86571fee05140a38ec8815f1d942f989ba80f31c2c03c40a78042031204ec021079e45940654095863602d2038c9250169002601080c501820c2c04080a70166024c2ee8563001215da029c52300a501b63d785f325ae22d202dd2d70101014e3d7876520de196a014c5f5017500863ec806b0fb611843eb8017016a01b4029802111e200a405287d900d6016c3458025248e00748b2806505de02d43ed8461074a1a8c350809d00721f5c00b8081223a4ca4060405b8fb201ac3ed8461016a13cc3eb805307fe008447888c300520294377867501b60b243818661089217a4271852d0d4a126401c831b012616e40744053804224143ec806b0052029404c805300b619843eb83fb01cd016e3e880fb0132008448287d900d600a4052805380f6))) (q (q (ReplayFast.packedGroup 6 0x241cf89471e863f644a58905002a00143bf80a700c60ff4008801900ca011c1c28f9b26fa01ec09381ed03fe248c33a8043007e010404580848023005400580931292029c00180170eb613ec03d863b0021004e00580931292029c00180170eb61acc121802500230274007c06505de12cc040400b80120e7c4a38f43002a00143bf80a7009e019417785db014a0ff400780010016009412180188017092c005400f928e3d0c0538009002a0014027806505de176c0528003073e252c478804508c2003c00c90c109f600e403d807703e5003e00a83fd000e001400180a70d4e090c104802500ee43048a3803880171ee40398063011e0124058803f225a02f432380ba801302040ae80a7000600240728005014e000c00b80b504224aac230400982ba001401c8f890006002a003c007014d00160538005000f1bdc05a4005800a03040538003002e1d6c00a833d01a2033c05a80eb1f9a252c4a48869118623c446b88cd000e01ec3be80810a464c744c692a71e6202cc9aa80f90892112c80a811f0cea1c143388833014a07b403481db017213d44a2829a800f001c05380c1016a3f344a589050006005c9638040800f029c06080b51f9a251c7ec80eb000e024c2959004800f02040608003002e11842c280210c16029c05a8fcd1292235c075800502ba0054055821100f600e405980792521001606080210012251c7ec8005012603b48d64005801e00740048949119a229c06080a70006005c3ad8015000a001c03282f701023cc433a8365014a0a7c1de809e800f0304004800f003a251c7a18949014e0bbc2ed80a5000e0202002c94b120a000c00b807b0022251c7a1894b11862524002801d0006005c00a80430002004c0128243003201943ab87c122ae020200cc2ef01ae0ea2009c3df006a01c401c4011a58e02d2007c0a701d6005400489471fb203049ac91ad01250026053800f0181001e4668003002e005405387af0a463cc487680fc800b01042304003802a029c3d7801900060ef403387e507b6118403282ef000a03043b2865b05622524052919d00b601ea002c01900060f7c012824307b6019417783bd0026001c1d4815d1f12001401c40078006004c2068015071e007c1ed8065077a006c0528773010e01340ca85e900ce0f7c01286d1014e1bac446888f11e2253c1048fff00f5001600183db00ca004c2068015071e007c1de801b014a1dcc043804d032a02d42f4801100ce0f7c01286d10032090c17780a70dd61ebc249808905560c9403d4003802a004c001806500661dcc1c482f706d607b4053804f01821d947cd80810f72439429b8bc90032019c3f283fd0826118405285f30ba2236c01c802b01b9000e00c839f002a0084053800900060fac06f80670fca00141d080d7000e0b4c03e8423032635cc1888e16800b029c00c87e508c2019c177800500460304029808080470054004800307d6029c00c87e508c2019c1cf80df004202d42fa84f30046009c03f82bf05a60094368806f0ec6467403d4027802a009c34a87511f55009e05380190616002400181b7037610843f28461002a019c05a84f3073e037c1f587730136020c75981ff142a0d9c035912d25fe009432589d68047029c00c800900061f94230801500ce13cc2fa839f01be0fac2bf859b0b3a009c16d807b08461d8c2674009871e0052001c30b00261ee400a8021014e008c03387e508c2000c180800900521e94028859b0b3a00bc01684210376026c05a85b50bea09bc2b08932805b01fc3e5927080534bfc33a87e508c2019c00980a7016a00a436786d10072175c01240098032029c03386eb0fca118406082af128e3d0c8a1802505de02042e8806d007201ec00482aa80071f9400a80670046004c3dc87731e3e02043a8859f1686000a011c01500460d6400c839f0026019c3f283fd082a029401680c10036035c02a803900320e7c00d80d70fca118400a8013014e00c43b1807b05561a1402b926b08524b2a018c0670e961cfc3b9935d1296251c4788f43015a1d042f4815d04d500b63f28461002a019c39f801905de0e7c00980a70eca17cc05782b10546252c06b815d11e24cac056803880470064177839f00260054053808100ce1f941fe841508c2029400d80d7004603043b285f30ba20a8c01c815d2655008e2cf80128007118400987b90042029c0608117000617442ee80388037006417787e508c2029c011805e8033004c00a93590039004e04980a70fca034c00980810fca1184053801500ce0cf400c80c10eca40f4018894c80331f9423080a700320fac4a888ef00b9006600e87e508c2029c00a80670dd6006403d80b508ba13cc9578499118623bc271895108923cbc06f40198fca118400a838f0ee6008405387631ffe252c482801900ca1d5c9be803703da006c3d6401985de0162009c0a70fca034c0498013093202d2009c01500ce491c01286d107ee0bfc3f28461014e1bac3d782070102149400985b3121a23bc11f8241129a0ecc05287c7083209e440c4015814e1ebc04c802d003a039c1f780670fca1bac230801500721b3c02582450032024c069849501121efa00cc021005a039c3f28015014e02643b38067003a0fbc444894b11e2118401c804b051a102c4a38f43007601948a1802507be1bac18b82bf129a) (ReplayFast.packedGroup 3 0x40e4040400b802a002400e82ff129223344a58905000a1dfc00180170016100c15e807b25aa1972005c009003a251c7ec894b11e2001c00280150042491c01280dd0da21c4c05a808109de13cc01c846110da024c0068525093202dc2dd4009928e3d0c0538003002e1d6c1cf80090016024c00c80110016024c0048949129623c44828015000a1dfc0538003002e1d6c00983eb003601ec31d865d03da4df4007401b800e001400a84fb04121b440124013812602040538003002e1d6c29280128023002c0498009073e251c7a180a70006005c3ad80110033029406f85db0e6a004e01e80b48023004c000800b0126)) (q (ReplayFast.packedGroup 2 0x84979800c801700240538003002e1d6c003800110ce1f1c002802101be01140064009814e000c00b800108c2058c05a400180160104007800b0002002400e801508c2004433a8097055900464a488cd014e000c00b875b1f6a0202007c009003a00540018017014e002c4a687f909d24d6402080d308c2) (ReplayFast.packedGroup 0 0xb0012029c00180170eb6001c00087c7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26005 : (runProg 6 (evenMask 217) (s26005,get4 s26005 0) p26005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R (R (R Z4956 u15 15) u79 79) u106 106),Z950,Z950⟩,⟨(R u96 Z1588 96),(R (R Z5784 u62 62) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,Z7281,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z173 68),Z3585,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,(R (R Z5051 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u68 Z1853 68),Z6293,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u50 50),Z7522,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3786,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5356,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2051,Z6704,Z2051,Z2051⟩,⟨(R u117 Z2836 117),Z7784,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4181 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1419 u32 32),(R Z5582 u62 62),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2243,Z7075,Z2243,Z2243⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4978 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5829,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2481,Z7399,Z2481,Z2481⟩⟩,⟨⟨Z228,Z3633,Z228,Z228⟩,⟨Z1157,(R Z5136 u62 62),Z1157,Z1157⟩,⟨(R u117 Z1914 117),(R Z6336 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z7600,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3828,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1317,(R Z5395 u62 62),Z1317,Z1317⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨(R u128 Z2900 128),Z7835,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4552 u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1450,(R (R Z5670 u62 62) u106 106),Z1450,Z1450⟩,⟨Z2287,Z7131,Z2287,Z2287⟩,Z3092⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u114 Z1741 114),Z6061,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2598 114),Z7435,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3682,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1183,(R Z5188 u62 62),Z1183,Z1183⟩,⟨Z1962,Z6513,Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R Z7678 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3875,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,(R Z5463 u103 103),Z1344,Z1344⟩,⟨Z2151,(R Z6879 u46 46),Z2151,Z2151⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z814 1),(R Z4701 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5715 u62 62) u103 103) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2325,Z7199,Z2325,Z2325⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3506,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1079,Z1079⟩,⟨(R Z1814 u103 103),Z6193,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,Z7458,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3729,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R Z5276 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1995,Z6581,Z1995,Z1995⟩,⟨(R u117 Z2787 117),(R Z7728 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z619,(R (R Z4095 u15 15) u79 79),Z619,Z619⟩,⟨Z1386,Z5505,Z1386,Z1386⟩,⟨Z2222,Z7028,Z2222,Z2222⟩,(R u57 Z3003 57)⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1541 96),(R Z5749 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u78 Z2389 78),(R Z7244 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R Z4963 u15 15) u79 79),Z961,Z961⟩,⟨Z1597,Z5792,Z1597,Z1597⟩,⟨(R (R Z2451 u79 79) u103 103),Z7295,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z186 1),Z3591,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5055 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u68 Z1860 68),Z6304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2696 114),Z7536,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3794,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,(R Z5369 u103 103),Z1282,Z1282⟩,⟨Z2067,Z6725,Z2067,Z2067⟩,⟨(R Z2857 u103 103),(R Z7792 u46 46),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4305 u62 62),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1424,(R Z5655 u103 103),Z1424,Z1424⟩,⟨Z2255,Z7079,Z2255,Z2255⟩,(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z4994 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z5834,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),Z7409,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3642,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1162,(R Z5153 u106 106),Z1162,Z1162⟩,⟨Z1928,Z6392,Z1928,Z1928⟩,⟨(R u53 Z2726 53),(R Z7627 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z535,Z3835,Z535,Z535⟩,⟨Z1329,Z5402,Z1329,Z1329⟩,⟨(R u57 Z2093 57),Z6800,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2905 128),(R Z7849 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z758,(R Z4576 u106 106),Z758,Z758⟩,⟨Z1472,Z5683,Z1472,Z1472⟩,⟨(R Z2292 u106 106),Z7143,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3475,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R u114 Z2602 114),Z7442,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3707,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,Z5213,Z1195,Z1195⟩,⟨Z1966,Z6533,Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z7692,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3883,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R Z5472 u106 106),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z6934,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z845 65),Z4718,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1528 96),(R (R Z5723 u62 62) u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2336,Z7212,Z2336,Z2336⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R (R Z5032 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u4 Z1822 4),Z6224,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z7472,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z373 68),Z3735,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,Z5291,Z1231,Z1231⟩,⟨Z2030,Z6632,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z7738,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4107 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1390,(R Z5539 u103 103),Z1390,Z1390⟩,⟨Z2228,Z7042,Z2228,Z2228⟩,(R u57 Z3013 57)⟩,⟨⟨(R u114 Z908 114),(R (R Z4936 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u78 Z1546 78),(R Z5757 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2401,Z7254,Z2401,Z2401⟩,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z968,(R (R (R Z4968 u15 15) u79 79) u103 103),Z968,Z968⟩,⟨(R u96 Z1640 96),Z5798,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z7304,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z207 65),Z3598,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z5086 u62 62),Z1134,Z1134⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨Z2701,Z7567,Z2701,Z2701⟩⟩,⟨⟨Z450,Z3801,Z450,Z450⟩,⟨Z1300,(R Z5378 u106 106),Z1300,Z1300⟩,⟨Z2072,Z6761,Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z7806,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4476 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1429,(R (R Z5661 u62 62) u103 103),Z1429,Z1429⟩,⟨Z2264,Z7105,Z2264,Z2264⟩,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),Z5867,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2496 128),Z7421,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u78 Z269 78),Z3649,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1174,Z5157,Z1174,Z1174⟩,⟨(R Z1948 u46 46),Z6472,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z7641,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3858,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1335,Z5445,Z1335,Z1335⟩,⟨(R u121 Z2121 121),Z6826,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4584 u62 62) u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1487,Z5692,Z1487,Z1487⟩,⟨Z2313,(R Z7168 u46 46),Z2313,Z2313⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3491,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1788,Z6144,Z1788,Z1788⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7448,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3713,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5255,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1973,Z6545,Z1973,Z1973⟩,⟨(R u53 Z2757 53),(R Z7701 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3966 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1370,Z5481,Z1370,Z1370⟩,⟨Z2207,(R Z6967 u46 46),Z2207,Z2207⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z859 u113 113),(R (R Z4918 u15 15) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u78 Z1532 78),(R Z5729 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2346,Z7224,Z2346,Z2346⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z5038 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u4 Z1831 4),Z6253,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2663 u113 113),Z7480,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z384,Z3756,Z384,Z384⟩,⟨(R u57 Z1248 57),Z5311,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z6656,Z2036,Z2036⟩,⟨(R u53 Z2817 53),Z7756,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1394,(R Z5548 u106 106),Z1394,Z1394⟩,⟨Z2235,Z7062,Z2235,Z2235⟩,(R u121 Z3028 121)⟩,⟨⟨Z928,(R (R (R Z4942 u15 15) u79 79) u106 106),Z928,Z928⟩,⟨Z1568,(R Z5763 u106 106),Z1568,Z1568⟩,⟨Z2406,Z7262,Z2406,Z2406⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z4974 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5816 u62 62),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7353,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3611,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5127 u103 103),Z1151,Z1151⟩,⟨(R u53 Z1885 53),Z6324,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,(R Z7584 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z472 78),Z3808,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1311 u58 58),Z5386,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2079 u103 103),Z6783,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2891,Z7824,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z697 78),(R Z4507 u62 62),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1438 96),(R Z5665 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2275,Z7122,Z2275,Z2275⟩,Z3087⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1723,Z5989,Z1723,Z1723⟩,⟨Z2502,Z7429,Z2502,Z2502⟩⟩,⟨⟨Z291,Z3674,Z291,Z291⟩,⟨Z1179,(R Z5170 u62 62),Z1179,Z1179⟩,⟨Z1954,Z6500,Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z7656 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3862,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,Z5453,Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z797 78),(R Z4642 u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1498,(R Z5703 u62 62),Z1498,Z1498⟩,⟨(R Z2320 u46 46),Z7191,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3500,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R (R Z5022 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1794,Z6160,Z1794,Z1794⟩,⟨Z2623,Z7454,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z352 4),Z3722,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R Z5267 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1982,(R Z6556 u46 46),Z1982,Z1982⟩,⟨(R u117 Z2783 117),Z7720,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4068 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1378,Z5493,Z1378,Z1378⟩,⟨Z2217,Z6992,Z2217,Z2217⟩,Z2999⟩,⟨⟨(R Z888 u50 50),(R (R Z4922 u15 15) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1537 96),(R Z5737 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u78 Z2378 78),Z7235,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3572,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R (R Z5047 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u4 Z1837 4),Z6273,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z7509,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3761,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5336,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R Z6673 u46 46),Z2044,Z2044⟩,⟨(R u53 Z2821 53),(R Z7763 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4143,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1404,Z5562,Z1404,Z1404⟩,⟨Z2239,Z7070,Z2239,Z2239⟩,(R u121 Z3038 121)⟩,⟨⟨Z940,(R (R Z4951 u15 15) u79 79),Z940,Z940⟩,⟨(R u96 Z1581 96),(R (R Z5772 u62 62) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2413,Z7275,Z2413,Z2413⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z954,(R (R Z4957 u15 15) u79 79),Z954,Z954⟩,⟨Z1590,(R Z5785 u106 106),Z1590,Z1590⟩,⟨(R Z2448 u103 103),(R Z7287 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u68 Z174 68),Z3586,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1124,Z1124⟩,⟨(R u68 Z1854 68),Z6296,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2693 114),Z7525,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z424 65),Z3787,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5359,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,Z6716,Z2052,Z2052⟩,⟨(R u117 Z2843 117),(R Z7787 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4183 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1420 u32 32),Z5583,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,Z7076,Z2245,Z2245⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1653 96),(R Z5830 u62 62),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2485,Z7402,Z2485,Z2485⟩⟩,⟨⟨(R Z249 u14 14),Z3635,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1158,(R Z5145 u103 103),Z1158,Z1158⟩,⟨(R u117 Z1917 117),Z6340,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),(R Z7601 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z517,Z3829,Z517,Z517⟩,⟨Z1322,Z5396,Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z6789 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2902 128),(R Z7837 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4556 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1469,(R Z5671 u106 106),Z1469,Z1469⟩,⟨(R Z2289 u106 106),(R Z7133 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3093⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u114 Z1744 114),Z6080,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2599 114),Z7438,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3684,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1186,Z5191,Z1186,Z1186⟩,⟨Z1963,Z6516,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z7679,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3880,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R Z5465 u106 106),Z1346,Z1346⟩,⟨(R (R Z2157 u46 46) u58 58),Z6907,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2937 121)⟩,⟨⟨Z833,(R Z4702 u62 62),Z833,Z833⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5716 u103 103) u106 106),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2328,Z7200,Z2328,Z2328⟩,Z3209⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R (R Z5028 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1815,Z6196,Z1815,Z1815⟩,⟨Z2646,Z7459,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),Z3730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5288,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1998,(R Z6588 u46 46),Z1998,Z1998⟩,⟨(R u117 Z2788 117),Z7730,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4096 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1387,Z5507,Z1387,Z1387⟩,⟨Z2223,(R Z7031 u46 46),Z2223,Z2223⟩,(R u57 Z3010 57)⟩,⟨⟨(R u114 Z899 114),(R (R Z4933 u15 15) u79 79),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5750 u62 62) u103 103),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u78 Z2390 78),Z7245,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,(R (R (R Z4964 u15 15) u62 62) u79 79),Z964,Z964⟩,⟨(R Z1605 u79 79),Z5793,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7298,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z187 1),Z3593,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1128,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1128,Z1128⟩,⟨(R u68 Z1862 68),Z6305,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,(R Z7553 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z3797,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5371 u62 62) u103 103),Z1288,Z1288⟩,⟨Z2068,Z6733,Z2068,Z2068⟩,⟨Z2859,Z7794,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z687 78),(R Z4413 u62 62),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1425 96),(R Z5656 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2258,Z7080,Z2258,Z2258⟩,(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z4995 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),Z5836,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z7414,Z2491,Z2491⟩⟩,⟨⟨(R u78 Z263 78),Z3644,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1165,(R Z5154 u106 106),Z1165,Z1165⟩,⟨Z1937,Z6409,Z1937,Z1937⟩,⟨(R u53 Z2727 53),Z7637,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3837,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1330,(R Z5413 u62 62),Z1330,Z1330⟩,⟨(R u57 Z2095 57),Z6803,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2908⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4580 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1473,Z5684,Z1473,Z1473⟩,⟨Z2293,(R Z7159 u46 46),Z2293,Z2293⟩,Z3098⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3479,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1770,Z6129,Z1770,Z1770⟩,⟨(R u114 Z2605 114),Z7444,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3708,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,Z5221,Z1198,Z1198⟩,⟨Z1968,Z6537,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z7693 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,Z5476,Z1363,Z1363⟩,⟨(R (R Z2162 u46 46) u58 58),Z6937,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z849 65),Z4720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5724 u103 103),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2342,Z7220,Z2342,Z2342⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R (R Z5033 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u4 Z1825 4),Z6228,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u113 113),(R Z7475 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z377 68),Z3737,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨Z2031,Z6644,Z2031,Z2031⟩,⟨(R u53 Z2808 53),Z7745,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4112 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,(R Z5541 u103 103),Z1391,Z1391⟩,⟨Z2230,Z7047,Z2230,Z2230⟩,(R u57 Z3014 57)⟩,⟨⟨Z911,(R (R Z4937 u15 15) u79 79),Z911,Z911⟩,⟨Z1553,(R (R Z5759 u62 62) u106 106),Z1553,Z1553⟩,⟨Z2402,Z7259,Z2402,Z2402⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R (R Z4969 u15 15) u79 79) u106 106),Z969,Z969⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5801,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2463,Z7305,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z208 65),Z3599,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5093,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6313,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2704 114),(R Z7574 u46 46),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z461 u14 14),Z3803,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,(R (R Z5380 u62 62) u106 106),Z1302,Z1302⟩,⟨Z2076,Z6773,Z2076,Z2076⟩,⟨(R Z2883 u64 64),Z7810,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4497,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1431 96),(R Z5662 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2266,Z7107,Z2266,Z2266⟩,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5001 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1703 65),Z5870,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2497 128),Z7423,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u78 Z274 78),Z3651,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1176,Z5164,Z1176,Z1176⟩,⟨(R Z1950 u46 46),Z6473,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2732 53),Z7646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3859,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1336,Z5446,Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6839,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4612,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1495,Z5699,Z1495,Z1495⟩,⟨(R Z2316 u46 46),Z7182,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3493,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7449 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3716,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R Z5256 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1974,Z6548,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z7712,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4053 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,Z5484,Z1373,Z1373⟩,⟨Z2210,Z6976,Z2210,Z2210⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z864,(R (R (R Z4919 u15 15) u62 62) u79 79),Z864,Z864⟩,⟨Z1533,(R (R Z5730 u62 62) u103 103),Z1533,Z1533⟩,⟨Z2347,Z7227,Z2347,Z2347⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5039 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u4 Z1833 4),Z6256,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u113 113),(R Z7483 u46 46),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨(R u57 Z1250 57),Z5326,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2038,(R Z6660 u46 46),Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z7757,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1396,(R Z5550 u106 106),Z1396,Z1396⟩,⟨Z2236,(R Z7064 u46 46),Z2236,Z2236⟩,(R u121 Z3029 121)⟩,⟨⟨Z932,(R (R Z4948 u15 15) u79 79),Z932,Z932⟩,⟨Z1571,(R Z5764 u106 106),Z1571,Z1571⟩,⟨Z2407,Z7269,Z2407,Z2407⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z4975 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5819,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7384 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3613,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1152,(R Z5128 u106 106),Z1152,Z1152⟩,⟨(R u117 Z1903 117),Z6328,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,Z7586,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z478 78),Z3823,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1312 u58 58),Z5389,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2080 u103 103),Z6784,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z2893 128),(R Z7827 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4508 u62 62),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1439 96),(R Z5667 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,(R Z7124 u46 46),Z2276,Z2276⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1735 u50 50),Z5992,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7430 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z3675,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨Z1955,Z6508,Z1955,Z1955⟩,⟨(R u117 Z2739 117),Z7657,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3863,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R Z5456 u103 103),Z1340,Z1340⟩,⟨(R Z2131 u106 106),(R Z6870 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4644 u62 62),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1499,Z5704,Z1499,Z1499⟩,⟨Z2321,Z7193,Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3501,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R (R Z5024 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1799,Z6164,Z1799,Z1799⟩,⟨Z2634,Z7455,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),(R Z5269 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1984,Z6557,Z1984,Z1984⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7721,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1379,(R Z5501 u62 62),Z1379,Z1379⟩,⟨Z2219,(R Z7005 u46 46),Z2219,Z2219⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z889 u50 50),(R (R Z4923 u15 15) u79 79),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5745 u62 62) u103 103),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2382,Z7236,Z2382,Z2382⟩,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3575,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z5048 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u4 Z1838 4),Z6276,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z7512,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3762,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5352 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z6676 u46 46),Z2046,Z2046⟩,⟨(R u53 Z2822 53),Z7779,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4171,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1410,Z5563,Z1410,Z1410⟩,⟨Z2240,Z7071,Z2240,Z2240⟩,(R u121 Z3039 121)⟩,⟨⟨Z941,(R (R Z4952 u15 15) u79 79),Z941,Z941⟩,⟨(R u96 Z1583 96),(R Z5773 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2415,Z7276,Z2415,Z2415⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R (R Z4961 u15 15) u79 79),Z956,Z956⟩,⟨Z1592,(R Z5787 u106 106),Z1592,Z1592⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7288 u46 46),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3587,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z5053 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u68 Z1857 68),Z6300,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2694 114),(R Z7527 u46 46),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3789,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5361 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z7788,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4187,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1421 96),(R Z5586 u62 62),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2248,Z7077,Z2248,Z2248⟩,Z3072⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨(R u128 Z2486 128),Z7405,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3639,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,(R (R Z5146 u62 62) u103 103),Z1160,Z1160⟩,⟨(R Z1919 u103 103),Z6344,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2724 53),Z7618,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3830,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1325,Z5399,Z1325,Z1325⟩,⟨(R u57 Z2089 57),Z6790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2903 128),(R Z7838 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4573 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1470,Z5679,Z1470,Z1470⟩,⟨(R Z2290 u106 106),Z7134,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u114 Z1750 114),Z6108,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2600 114),(R Z7440 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3691,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1189,(R Z5192 u62 62),Z1189,Z1189⟩,⟨Z1964,(R Z6520 u46 46),Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z7682 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3881,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5466 u106 106),Z1347,Z1347⟩,⟨(R (R Z2159 u46 46) u58 58),Z6910,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z840 65),(R Z4713 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5717 u103 103),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2330,Z7204,Z2330,Z2330⟩,Z3211⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3531,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,(R (R Z5029 u15 15) u79 79),Z1088,Z1088⟩,⟨(R Z1816 u103 103),Z6212,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2647,(R Z7464 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z371 68),Z3732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),Z5289,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2001,Z6592,Z2001,Z2001⟩,⟨(R u117 Z2789 117),Z7735,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4101 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1388,Z5528,Z1388,Z1388⟩,⟨Z2224,(R Z7032 u46 46),Z2224,Z2224⟩,(R u57 Z3011 57)⟩,⟨⟨(R u114 Z903 114),(R (R Z4934 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u78 Z1543 78),(R Z5751 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2394 78),Z7246,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R (R Z4965 u15 15) u79 79),Z966,Z966⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5794 u62 62),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2454,Z7301,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z5071 u62 62),Z1129,Z1129⟩,⟨(R u68 Z1863 68),Z6308,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,(R Z7561 u46 46),Z2698,Z2698⟩⟩,⟨⟨Z436,Z3799,Z436,Z436⟩,⟨Z1291,(R Z5374 u106 106),Z1291,Z1291⟩,⟨Z2070,Z6734,Z2070,Z2070⟩,⟨Z2878,(R Z7799 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z688 78),(R Z4473 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1426 96),(R Z5659 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2259,Z7086,Z2259,Z2259⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4998 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),(R Z5837 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2492 128),Z7416,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z264,Z3645,Z264,Z264⟩,⟨Z1167,(R (R Z5155 u62 62) u106 106),Z1167,Z1167⟩,⟨(R Z1945 u46 46),Z6440,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R Z7639 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3841,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1331,(R Z5417 u62 62),Z1331,Z1331⟩,⟨(R u57 Z2100 57),Z6823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4581 u62 62) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1479,(R Z5685 u62 62),Z1479,Z1479⟩,⟨(R Z2294 u106 106),Z7161,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3102⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3488,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,Z6132,Z1782,Z1782⟩,⟨(R u114 Z2606 114),Z7445,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3710,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5248 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1971,Z6540,Z1971,Z1971⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7699,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,Z5478,Z1364,Z1364⟩,⟨Z2189,Z6940,Z2189,Z2189⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u65 Z851 65),(R (R Z4905 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1530 96),(R Z5725 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2344,Z7221,Z2344,Z2344⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3546,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1099,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1099,Z1099⟩,⟨(R u4 Z1827 4),Z6236,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u113 113),Z7477,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z378 68),Z3738,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R Z5305 u62 62),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z6653,Z2032,Z2032⟩,⟨(R u53 Z2809 53),Z7746,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4113 u15 15) u62 62) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,(R Z5544 u106 106),Z1392,Z1392⟩,⟨Z2233,Z7050,Z2233,Z2233⟩,(R u121 Z3026 121)⟩,⟨⟨Z917,(R (R Z4938 u15 15) u79 79),Z917,Z917⟩,⟨Z1564,(R Z5760 u106 106),Z1564,Z1564⟩,⟨Z2403,Z7260,Z2403,Z2403⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4970 u15 15) u79 79),Z970,Z970⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5812 u62 62),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2472,(R Z7339 u46 46),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3601,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,Z5101,Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z6316,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2706 114),Z7576,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z462 u14 14),Z3805,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1305,Z5382,Z1305,Z1305⟩,⟨(R Z2077 u103 103),Z6779,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2884 u64 64),(R Z7812 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4499,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1432 96),(R Z5663 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2267,(R Z7114 u46 46),Z2267,Z2267⟩,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1706 u113 113),Z5914,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2498,Z7425,Z2498,Z2498⟩⟩,⟨⟨Z277,Z3671,Z277,Z277⟩,⟨Z1177,Z5168,Z1177,Z1177⟩,⟨Z1951,Z6484,Z1951,Z1951⟩,⟨(R u53 Z2735 53),Z7649,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z546,Z3860,Z546,Z546⟩,⟨Z1337,Z5450,Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4633,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1496,(R Z5700 u62 62),Z1496,Z1496⟩,⟨(R Z2318 u46 46),Z7185,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3495,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1790,Z6152,Z1790,Z1790⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7450,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3718,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,(R (R Z5258 u103 103) u106 106),Z1211,Z1211⟩,⟨Z1975,Z6549,Z1975,Z1975⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7716,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4060 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1375,Z5485,Z1375,Z1375⟩,⟨Z2212,(R Z6978 u46 46),Z2212,Z2212⟩,(R u121 Z2979 121)⟩,⟨⟨Z885,(R (R Z4920 u15 15) u79 79),Z885,Z885⟩,⟨(R u78 Z1534 78),(R Z5731 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2376,Z7232,Z2376,Z2376⟩,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3551,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1114,Z1114⟩,⟨(R u4 Z1834 4),Z6268,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z7484 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z5328,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2040,Z6664,Z2040,Z2040⟩,⟨(R u53 Z2819 53),(R Z7759 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z644,(R (R Z4118 u15 15) u79 79),Z644,Z644⟩,⟨Z1398,Z5555,Z1398,Z1398⟩,⟨Z2237,Z7068,Z2237,Z2237⟩,(R u121 Z3036 121)⟩,⟨⟨Z935,(R (R Z4949 u15 15) u79 79),Z935,Z935⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5766 u62 62) u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2409,Z7272,Z2409,Z2409⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z4976 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5821 u62 62),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2479 u64 64),(R Z7392 u46 46),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3620,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5130,Z1155,Z1155⟩,⟨(R u117 Z1905 117),Z6329,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2717,Z7595,Z2717,Z2717⟩⟩,⟨⟨(R Z490 u106 106),Z3826,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1313 u58 58),Z5390,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2081 u103 103),Z6785,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2894 128),(R Z7833 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4521 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1444,(R Z5668 u106 106),Z1444,Z1444⟩,⟨Z2278,Z7126,Z2278,Z2278⟩,(R u128 Z3090 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3445,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1736 u50 50),Z6008,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7431,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3677,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,(R Z5176 u62 62),Z1181,Z1181⟩,⟨Z1959,Z6509,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z7671,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,(R Z5457 u103 103),Z1341,Z1341⟩,⟨Z2140,(R Z6874 u46 46),Z2140,Z2140⟩,(R u121 Z2933 121)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4648,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1500,Z5706,Z1500,Z1500⟩,⟨Z2322,Z7196,Z2322,Z2322⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3503,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1070,(R (R Z5025 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1805,Z6176,Z1805,Z1805⟩,⟨Z2635,Z7456,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),(R Z5273 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1986,Z6560,Z1986,Z1986⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7723 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z599,(R (R Z4088 u15 15) u79 79),Z599,Z599⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨Z2220,Z7006,Z2220,Z2220⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z890 u50 50),(R (R Z4925 u15 15) u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1539 96),(R Z5746 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u78 Z2383 78),Z7241,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3582,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1121,Z1121⟩,⟨(R u68 Z1848 68),(R Z6280 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2689 u50 50),Z7513,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z418 65),Z3763,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5353 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z6680,Z2047,Z2047⟩,⟨(R u117 Z2833 117),Z7782,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4175,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),Z5565,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2241,Z7073,Z2241,Z2241⟩,(R u121 Z3040 121)⟩,⟨⟨Z943,(R (R Z4954 u15 15) u79 79),Z943,Z943⟩,⟨(R u96 Z1584 96),(R (R Z5781 u62 62) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2418,(R Z7279 u46 46),Z2418,Z2418⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R (R Z4962 u15 15) u79 79),Z958,Z958⟩,⟨Z1594,Z5789,Z1594,Z1594⟩,⟨(R Z2450 u79 79),Z7290,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3589,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1126,Z1126⟩,⟨(R u68 Z1859 68),Z6301,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2695 114),Z7528,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3793,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5366 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,Z6721,Z2054,Z2054⟩,⟨(R u117 Z2847 117),(R Z7791 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4246 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1423,(R (R Z5653 u103 103) u106 106),Z1423,Z1423⟩,⟨Z2254,(R Z7078 u46 46),Z2254,Z2254⟩,(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4993 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R Z5833 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z7407 u46 46),Z2487,Z2487⟩⟩,⟨⟨Z251,Z3641,Z251,Z251⟩,⟨Z1161,(R Z5149 u106 106),Z1161,Z1161⟩,⟨Z1924,Z6361,Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z7619 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z529,Z3833,Z529,Z529⟩,⟨Z1328,(R Z5401 u62 62),Z1328,Z1328⟩,⟨(R u57 Z2091 57),Z6798,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2904,(R Z7843 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z704 78),(R Z4575 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1471,Z5682,Z1471,Z1471⟩,⟨(R Z2291 u106 106),Z7142,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1760 u106 106),Z6112,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2601 114),Z7441,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨Z1192,Z5199,Z1192,Z1192⟩,⟨Z1965,Z6524,Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z7688,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3882,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R Z5470 u106 106),Z1349,Z1349⟩,⟨(R Z2160 u58 58),Z6914,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z843 65),(R Z4714 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1527 96),(R Z5718 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2334,Z7209,Z2334,Z2334⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R (R Z5031 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1818,(R Z6220 u46 46),Z1818,Z1818⟩,⟨Z2649,Z7468,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z372 68),Z3733,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R Z5290 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2003,Z6620,Z2003,Z2003⟩,⟨Z2806,Z7736,Z2806,Z2806⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4104 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1389,(R Z5534 u103 103),Z1389,Z1389⟩,⟨Z2225,Z7038,Z2225,Z2225⟩,(R u57 Z3012 57)⟩,⟨⟨(R u114 Z905 114),(R (R (R Z4935 u15 15) u62 62) u79 79),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u78 Z1545 78),(R (R Z5752 u62 62) u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2395 u106 106),Z7248,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,(R (R Z4967 u15 15) u79 79),Z967,Z967⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5795,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2459,Z7302,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z206 65),Z3596,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z5079,Z1132,Z1132⟩,⟨(R u68 Z1864 68),Z6309,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,(R Z7562 u46 46),Z2700,Z2700⟩⟩,⟨⟨Z440,Z3800,Z440,Z440⟩,⟨Z1299,(R Z5375 u106 106),Z1299,Z1299⟩,⟨Z2071,Z6758,Z2071,Z2071⟩,⟨(R Z2880 u64 64),Z7803,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4475 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1427 96),(R Z5660 u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2261,(R Z7091 u46 46),Z2261,Z2261⟩,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4999 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),(R Z5864 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z7420,Z2493,Z2493⟩⟩,⟨⟨(R u78 Z268 78),Z3647,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,(R Z5156 u106 106),Z1172,Z1172⟩,⟨(R Z1946 u46 46),Z6453,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),Z7640,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z543,Z3854,Z543,Z543⟩,⟨Z1334,(R Z5444 u106 106),Z1334,Z1334⟩,⟨(R u57 Z2102 57),(R Z6825 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4582 u62 62) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1485,Z5686,Z1485,Z1485⟩,⟨Z2295,(R Z7167 u46 46),Z2295,Z2295⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3489,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,Z6136,Z1787,Z1787⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7447,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3712,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,Z5250,Z1205,Z1205⟩,⟨Z1972,Z6541,Z1972,Z1972⟩,⟨(R u53 Z2756 53),Z7700,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5480,Z1367,Z1367⟩,⟨Z2198,Z6964,Z2198,Z2198⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1531,(R Z5728 u103 103),Z1531,Z1531⟩,⟨Z2345,(R Z7223 u46 46),Z2345,Z2345⟩,Z3237⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R (R Z5035 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u4 Z1828 4),Z6252,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2662 u113 113),(R Z7479 u46 46),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z379 68),Z3739,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R Z5308 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z6655,Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z7754,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1393,(R Z5547 u106 106),Z1393,Z1393⟩,⟨Z2234,Z7051,Z2234,Z2234⟩,(R u121 Z3027 121)⟩,⟨⟨Z922,(R (R Z4940 u15 15) u79 79),Z922,Z922⟩,⟨Z1566,(R Z5761 u106 106),Z1566,Z1566⟩,⟨Z2404,(R Z7261 u46 46),Z2404,Z2404⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R (R Z4972 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5813,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7349 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3603,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨(R u53 Z1881 53),Z6320,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u114 Z2707 114),Z7582,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R Z466 u14 14),Z3806,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1310 u58 58),Z5383,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2078 u103 103),Z6781,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2885 u64 64),Z7821,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4506 u62 62),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1433 96),(R Z5664 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,Z7119,Z2274,Z2274⟩,Z3086⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨(R u128 Z2499 128),Z7428,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z281,Z3672,Z281,Z281⟩,⟨Z1178,Z5169,Z1178,Z1178⟩,⟨Z1952,Z6493,Z1952,Z1952⟩,⟨(R u53 Z2736 53),Z7654,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3861,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,Z5451,Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z6845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4635,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1497,Z5701,Z1497,Z1497⟩,⟨(R Z2319 u46 46),Z7190,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3498,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),(R (R Z5021 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1791,(R Z6156 u46 46),Z1791,Z1791⟩,⟨Z2613,Z7453,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z351 4),Z3719,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R (R Z5266 u62 62) u103 103),Z1212,Z1212⟩,⟨Z1976,(R Z6553 u46 46),Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R Z7719 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4064 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨Z2216,Z6979,Z2216,Z2216⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z887 u50 50),(R (R Z4921 u15 15) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u78 Z1536 78),(R (R Z5736 u62 62) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2377,(R Z7234 u46 46),Z2377,Z2377⟩,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3566,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R (R Z5041 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u4 Z1836 4),Z6272,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z7506,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3760,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5330 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2042,Z6668,Z2042,Z2042⟩,⟨(R u53 Z2820 53),Z7760,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z645,(R (R Z4120 u15 15) u79 79),Z645,Z645⟩,⟨Z1403,Z5558,Z1403,Z1403⟩,⟨Z2238,Z7069,Z2238,Z2238⟩,(R u121 Z3037 121)⟩,⟨⟨Z938,(R (R (R Z4950 u15 15) u62 62) u79 79),Z938,Z938⟩,⟨(R u96 Z1580 96),(R Z5770 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2412,(R Z7274 u46 46),Z2412,Z2412⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5822,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7393 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z225,Z3632,Z225,Z225⟩,⟨Z1156,Z5135,Z1156,Z1156⟩,⟨(R u117 Z1907 117),Z6332,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z7599,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3827,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨(R u128 Z2899 128),Z7834,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4549 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1447,(R Z5669 u106 106),Z1447,Z1447⟩,⟨Z2285,Z7128,Z2285,Z2285⟩,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3446,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1023,Z1023⟩,⟨(R Z1737 u50 50),Z6020,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7432,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3680,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R Z5185 u62 62),Z1182,Z1182⟩,⟨Z1961,Z6512,Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R Z7674 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1342,(R (R Z5462 u62 62) u103 103),Z1342,Z1342⟩,⟨Z2145,(R Z6878 u46 46),Z2145,Z2145⟩,(R u121 Z2934 121)⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨Z1505,(R (R Z5713 u103 103) u106 106),Z1505,Z1505⟩,⟨Z2323,(R Z7198 u46 46),Z2323,Z2323⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3505,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,(R (R Z5026 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z1813 u103 103),Z6188,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,(R Z7457 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3727,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),(R (R Z5275 u62 62) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1990,Z6561,Z1990,Z1990⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7727 u46 46),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z618,(R (R Z4092 u15 15) u79 79),Z618,Z618⟩,⟨Z1384,(R Z5504 u62 62),Z1384,Z1384⟩,⟨Z2221,(R Z7023 u46 46),Z2221,Z2221⟩,(R u57 Z3002 57)⟩,⟨⟨Z895,(R (R (R Z4926 u15 15) u79 79) u103 103),Z895,Z895⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5748 u62 62) u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u78 Z2384 78),Z7242,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3583,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1122,(R (R Z5050 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u68 Z1851 68),Z6284,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2690 u50 50),(R Z7518 u46 46),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),Z3784,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5354,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2050,(R Z6692 u46 46),Z2050,Z2050⟩,⟨(R u117 Z2834 117),(R Z7783 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4179,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1418,(R Z5570 u62 62),Z1418,Z1418⟩,⟨Z2242,Z7074,Z2242,Z2242⟩,(R u121 Z3041 121)⟩,⟨⟨Z948,(R (R (R Z4955 u15 15) u79 79) u103 103),Z948,Z948⟩,⟨(R u96 Z1586 96),(R Z5782 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2428,Z7280,Z2428,Z2428⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26005 ok26005)
